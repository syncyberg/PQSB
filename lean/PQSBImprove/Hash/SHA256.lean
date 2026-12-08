/- Executable SHA-256 reference semantics for byte-aligned messages.
Equations/constants follow FIPS 180-4 sections 4.1.2, 4.2.2, 5 and 6.2.2:
https://csrc.nist.gov/files/pubs/fips/180-4/final/docs/fips180-4.pdf
No external cryptographic implementation is invoked by these definitions. -/
module
public import PQSBImprove.Hash.Common

@[expose] public section
namespace PQSBImprove.Hash.SHA256
open Selection

structure State where
  a : UInt32
  b : UInt32
  c : UInt32
  d : UInt32
  e : UInt32
  f : UInt32
  g : UInt32
  h : UInt32
  deriving DecidableEq, Repr

def initial : State :=
  ⟨0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
   0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19⟩

def constants : List UInt32 :=
  [0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
   0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
   0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
   0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
   0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
   0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
   0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
   0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2]

def choose (x y z : UInt32) : UInt32 := (x &&& y) ^^^ ((~~~x) &&& z)
def majority (x y z : UInt32) : UInt32 := (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)
def big0 (x : UInt32) : UInt32 := rotr x 2 ^^^ rotr x 13 ^^^ rotr x 22
def big1 (x : UInt32) : UInt32 := rotr x 6 ^^^ rotr x 11 ^^^ rotr x 25
def small0 (x : UInt32) : UInt32 := rotr x 7 ^^^ rotr x 18 ^^^ (x >>> 3)
def small1 (x : UInt32) : UInt32 := rotr x 17 ^^^ rotr x 19 ^^^ (x >>> 10)

def inputWords (block : Bytes) : List UInt32 :=
  (List.range 16).map fun i => readWord false ((block.drop (4 * i)).take 4)

def nextWord (words : List UInt32) : UInt32 :=
  small1 (words[words.length - 2]?.getD 0) + words[words.length - 7]?.getD 0 +
    small0 (words[words.length - 15]?.getD 0) + words[words.length - 16]?.getD 0

def extend : Nat → List UInt32 → List UInt32
  | 0, words => words
  | count + 1, words =>
      let prior := extend count words
      prior ++ [nextWord prior]

def schedule (block : Bytes) : List UInt32 := extend 48 (inputWords block)

def round (state : State) (input : UInt32 × UInt32) : State :=
  let t1 := state.h + big1 state.e + choose state.e state.f state.g + input.1 + input.2
  let t2 := big0 state.a + majority state.a state.b state.c
  ⟨t1 + t2, state.a, state.b, state.c, state.d + t1, state.e, state.f, state.g⟩

def State.add (left right : State) : State :=
  ⟨left.a + right.a, left.b + right.b, left.c + right.c, left.d + right.d,
   left.e + right.e, left.f + right.f, left.g + right.g, left.h + right.h⟩

def compress (state : State) (block : Bytes) : State :=
  state.add ((constants.zip (schedule block)).foldl round state)

def State.words (state : State) : List UInt32 :=
  [state.a,state.b,state.c,state.d,state.e,state.f,state.g,state.h]

def State.bytes (state : State) : Bytes := state.words.flatMap (wordBytes false)

def digestState (bytes : Bytes) : State := (blocks (pad false bytes)).foldl compress initial
def digestBytes (bytes : Bytes) : Bytes := (digestState bytes).bytes

@[simp] theorem inputWords_length (block : Bytes) : (inputWords block).length = 16 := by simp [inputWords]

theorem extend_length (count : Nat) (words : List UInt32) :
    (extend count words).length = words.length + count := by
  induction count with
  | zero => simp [extend]
  | succ count ih => simp [extend, ih, Nat.add_assoc]

theorem extend_take (count : Nat) (words : List UInt32) :
    (extend count words).take words.length = words := by
  induction count with
  | zero => simp [extend]
  | succ count ih =>
    rw [extend, List.take_append_of_le_length (by rw [extend_length]; omega), ih]

/-- Each extension appends exactly the recurrence word and preserves all prior
words. The 16 decoded words therefore remain unchanged in the 64-word schedule. -/
theorem extend_next (count : Nat) (words : List UInt32) :
    (extend (count + 1) words)[words.length + count]? = some (nextWord (extend count words)) := by
  rw [extend, ← extend_length count words]
  simp

theorem extend_get {count total index : Nat} (words : List UInt32)
    (countBound : count ≤ total) (indexBound : index < words.length + count) :
    (extend total words)[index]? = (extend count words)[index]? := by
  induction total with
  | zero =>
    have zero : count = 0 := by omega
    subst count
    rfl
  | succ total ih =>
    by_cases last : count = total + 1
    · rw [last]
    · have earlier : count ≤ total := by omega
      rw [extend, List.getElem?_append_left (by rw [extend_length]; omega)]
      exact ih earlier

@[simp] theorem schedule_length (block : Bytes) : (schedule block).length = 64 := by
  simp [schedule, extend_length]

theorem schedule_first_words (block : Bytes) : (schedule block).take 16 = inputWords block := by
  simpa only [schedule, inputWords_length] using extend_take 48 (inputWords block)

attribute [local irreducible] extend

/-- The complete schedule satisfies the standard recurrence, referring only to
earlier entries of the same final schedule. In particular, no zero default is
used by any of the four recurrence reads in the actual 64-word schedule. -/
theorem schedule_recurrence (block : Bytes) (index : Nat) (lower : 16 ≤ index) (upper : index < 64) :
    (schedule block)[index]? = some (
      small1 ((schedule block)[index - 2]?.getD 0) + (schedule block)[index - 7]?.getD 0 +
      small0 ((schedule block)[index - 15]?.getD 0) + (schedule block)[index - 16]?.getD 0) := by
  let count := index - 16
  have countBound : count + 1 ≤ 48 := by dsimp [count]; omega
  have position : (inputWords block).length + count = index := by rw [inputWords_length]; dsimp [count]; omega
  have indexBound : index < (inputWords block).length + (count + 1) := by
    rw [inputWords_length]
    dsimp [count]
    omega
  have atIndex := extend_get (inputWords block) countBound indexBound
  change (extend 48 (inputWords block))[index]? = _
  rw [atIndex, ← position, extend_next]
  congr 1
  unfold nextWord
  rw [extend_length, position]
  have earlier (offset : Nat) (positive : 0 < offset) :
      (extend count (inputWords block))[index - offset]? = (schedule block)[index - offset]? := by
    symm
    apply extend_get (inputWords block) (by omega)
    rw [position]
    omega
  rw [earlier 2 (by decide), earlier 7 (by decide), earlier 15 (by decide), earlier 16 (by decide)]

theorem schedule_read_present (block : Bytes) (index : Nat) (bound : index < 64) :
    (schedule block)[index]? = some ((schedule block)[index]'(by simpa using bound)) :=
  List.getElem?_eq_getElem _

theorem compression_round_count (block : Bytes) : (constants.zip (schedule block)).length = 64 := by
  simp [constants]

@[simp] theorem State.bytes_length (state : State) : state.bytes.length = 32 := by
  simp [State.bytes, State.words]

@[simp] theorem digestBytes_length (bytes : Bytes) : (digestBytes bytes).length = 32 := State.bytes_length _

theorem compress_round_trace (state : State) (block : Bytes) :
    ∃ working, Trace round state (constants.zip (schedule block)) working ∧ compress state block = state.add working :=
  ⟨_, trace_foldl _ _ _, rfl⟩

/-- The digest has a sequential compression trace over all padded bytes, with
no missing, duplicated, or partial block. This is an algorithmic specification,
not a collision-resistance or native-implementation equivalence theorem. -/
theorem digest_trace (bytes : Bytes) :
    (blocks (pad false bytes)).flatten = pad false bytes ∧
    (∀ block ∈ blocks (pad false bytes), block.length = 64) ∧
    Trace compress initial (blocks (pad false bytes)) (digestState bytes) :=
  ⟨blocks_flatten _ (pad_length_mod _ _), blocks_all_length _ (pad_length_mod _ _), trace_foldl _ _ _⟩

end PQSBImprove.Hash.SHA256
