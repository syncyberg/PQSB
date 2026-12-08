/- Executable RIPEMD-160 reference semantics for byte-aligned messages.
Round equations, permutations and rotations follow the designers' specification:
https://homes.esat.kuleuven.be/~bosselae/ripemd/rmd160.txt
This is a mathematical reference implementation, not a native C refinement. -/
module
public import PQSBImprove.Hash.Common

@[expose] public section
namespace PQSBImprove.Hash.RIPEMD160
open Selection

structure State where
  a : UInt32
  b : UInt32
  c : UInt32
  d : UInt32
  e : UInt32
  deriving DecidableEq, Repr

def initial : State := ⟨0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0⟩

def leftIndex : List Nat :=
  [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,
   7,4,13,1,10,6,15,3,12,0,9,5,2,14,11,8,
   3,10,14,4,9,15,8,1,2,7,0,6,13,11,5,12,
   1,9,11,10,0,8,12,4,13,3,7,15,14,5,6,2,
   4,0,5,9,7,12,2,10,14,1,3,8,11,6,15,13]

def rightIndex : List Nat :=
  [5,14,7,0,9,2,11,4,13,6,15,8,1,10,3,12,
   6,11,3,7,0,13,5,10,14,15,8,12,4,9,1,2,
   15,5,1,3,7,14,6,9,11,8,12,2,10,0,4,13,
   8,6,4,1,3,11,15,0,5,12,2,13,9,7,10,14,
   12,15,10,4,1,5,8,7,6,2,13,14,0,3,9,11]

def leftRotation : List UInt32 :=
  [11,14,15,12,5,8,7,9,11,13,14,15,6,7,9,8,
   7,6,8,13,11,9,7,15,7,12,15,9,11,7,13,12,
   11,13,6,7,14,9,13,15,14,8,13,6,5,12,7,5,
   11,12,14,15,14,15,9,8,9,14,5,6,8,6,5,12,
   9,15,5,11,6,8,13,12,5,12,13,14,11,8,5,6]

def rightRotation : List UInt32 :=
  [8,9,9,11,13,15,15,5,7,7,8,11,14,14,12,6,
   9,13,15,7,12,8,9,11,7,7,12,7,6,15,13,11,
   9,7,15,11,8,6,6,14,12,13,5,14,13,13,7,5,
   15,5,8,11,14,14,6,14,6,9,12,9,12,5,15,8,
   8,5,12,9,12,5,14,6,8,13,6,5,15,13,11,11]

def nonlinear (index : Nat) (x y z : UInt32) : UInt32 :=
  if index < 16 then x ^^^ y ^^^ z
  else if index < 32 then (x &&& y) ||| ((~~~x) &&& z)
  else if index < 48 then (x ||| (~~~y)) ^^^ z
  else if index < 64 then (x &&& z) ||| (y &&& (~~~z))
  else x ^^^ (y ||| (~~~z))

def constant (right : Bool) (index : Nat) : UInt32 :=
  if right then
    if index < 16 then 0x50a28be6 else if index < 32 then 0x5c4dd124
    else if index < 48 then 0x6d703ef3 else if index < 64 then 0x7a6d76e9 else 0
  else
    if index < 16 then 0 else if index < 32 then 0x5a827999
    else if index < 48 then 0x6ed9eba1 else if index < 64 then 0x8f1bbcdc else 0xa953fd4e

def wordIndex (right : Bool) (index : Nat) : Nat :=
  ((if right then rightIndex else leftIndex)[index]?).getD 0

def rotation (right : Bool) (index : Nat) : UInt32 :=
  ((if right then rightRotation else leftRotation)[index]?).getD 0

def step (block : Bytes) (right : Bool) (state : State) (index : Nat) : State :=
  let word := readWord true ((block.drop (4 * wordIndex right index)).take 4)
  let mixed := state.a + nonlinear (if right then 79 - index else index) state.b state.c state.d +
    word + constant right index
  ⟨state.e, rotl mixed (rotation right index) + state.e, state.b, rotl state.c 10, state.d⟩

/-- Both independent lines use the same message block and their own schedules. -/
def round (block : Bytes) (state : State × State) (index : Nat) : State × State :=
  (step block false state.1 index, step block true state.2 index)

def combine (original left right : State) : State :=
  ⟨original.b + left.c + right.d, original.c + left.d + right.e,
   original.d + left.e + right.a, original.e + left.a + right.b,
   original.a + left.b + right.c⟩

def compress (state : State) (block : Bytes) : State :=
  let result := (List.range 80).foldl (round block) (state, state)
  combine state result.1 result.2

def State.bytes (state : State) : Bytes :=
  [state.a,state.b,state.c,state.d,state.e].flatMap (wordBytes true)

def digestState (bytes : Bytes) : State := (blocks (pad true bytes)).foldl compress initial
def digestBytes (bytes : Bytes) : Bytes := (digestState bytes).bytes

theorem index_tables_length : leftIndex.length = 80 ∧ rightIndex.length = 80 := by decide +kernel
theorem rotation_tables_length : leftRotation.length = 80 ∧ rightRotation.length = 80 := by decide +kernel

theorem wordIndex_bound (right : Bool) (index : Fin 80) : wordIndex right index.val < 16 := by
  revert right index
  decide +kernel

theorem rotation_bound (right : Bool) (index : Fin 80) :
    0 < (rotation right index.val).toNat ∧ (rotation right index.val).toNat < 32 := by
  revert right index
  decide +kernel

@[simp] theorem State.bytes_length (state : State) : state.bytes.length = 20 := by simp [State.bytes]
@[simp] theorem digestBytes_length (bytes : Bytes) : (digestBytes bytes).length = 20 := State.bytes_length _

theorem compress_round_trace (state : State) (block : Bytes) :
    ∃ left right, Trace (round block) (state, state) (List.range 80) (left, right) ∧
      compress state block = combine state left right :=
  ⟨_, _, trace_foldl _ _ _, rfl⟩

theorem digest_trace (bytes : Bytes) :
    (blocks (pad true bytes)).flatten = pad true bytes ∧
    (∀ block ∈ blocks (pad true bytes), block.length = 64) ∧
    Trace compress initial (blocks (pad true bytes)) (digestState bytes) :=
  ⟨blocks_flatten _ (pad_length_mod _ _), blocks_all_length _ (pad_length_mod _ _), trace_foldl _ _ _⟩

end PQSBImprove.Hash.RIPEMD160
