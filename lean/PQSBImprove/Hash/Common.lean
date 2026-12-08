/- Byte-aligned Merkle-Damgard preprocessing and explicit word serialization.
The hash reference algorithms use these executable operations, not host crypto. -/
module
public import PQSBImprove.Sighash.Serialization
public import Mathlib.Data.List.SplitLengths

@[expose] public section
namespace PQSBImprove.Hash
open Selection Sighash

def zeros (length : Nat) : Nat := (119 - length % 64) % 64

def lengthBytes (little : Bool) (length : Nat) : Bytes :=
  let encoded := littleEndian 8 (length * 8)
  if little then encoded else encoded.reverse

/-- Byte-aligned SHA256/RIPEMD160 padding. The 64-bit length field is exact
when the message has fewer than 2^61 bytes; outside that domain it wraps. -/
def pad (little : Bool) (bytes : Bytes) : Bytes :=
  bytes ++ [128] ++ List.replicate (zeros bytes.length) 0 ++ lengthBytes little bytes.length

@[simp] theorem lengthBytes_length (little : Bool) (length : Nat) :
    (lengthBytes little length).length = 8 := by
  cases little <;> simp [lengthBytes]

theorem zeros_lt (length : Nat) : zeros length < 64 := Nat.mod_lt _ (by decide)

@[simp] theorem pad_length (little : Bool) (bytes : Bytes) :
    (pad little bytes).length = bytes.length + 9 + zeros bytes.length := by
  simp [pad]
  omega

theorem pad_length_mod (little : Bool) (bytes : Bytes) : (pad little bytes).length % 64 = 0 := by
  rw [pad_length]
  unfold zeros
  omega

theorem pad_length_positive (little : Bool) (bytes : Bytes) : 0 < (pad little bytes).length := by
  rw [pad_length]
  omega

theorem pad_take (little : Bool) (bytes : Bytes) : (pad little bytes).take bytes.length = bytes := by
  simp [pad, List.append_assoc]

theorem pad_drop (little : Bool) (bytes : Bytes) :
    (pad little bytes).drop bytes.length =
      [128] ++ List.replicate (zeros bytes.length) 0 ++ lengthBytes little bytes.length := by
  simp [pad, List.append_assoc]

theorem pad_length_field (little : Bool) (bytes : Bytes) :
    (pad little bytes).drop (bytes.length + 1 + zeros bytes.length) = lengthBytes little bytes.length := by
  have prefixLength : (bytes ++ [128] ++ List.replicate (zeros bytes.length) (0 : UInt8)).length =
      bytes.length + 1 + zeros bytes.length := by simp; omega
  rw [← prefixLength]
  change ((bytes ++ [128] ++ List.replicate (zeros bytes.length) (0 : UInt8)) ++
    lengthBytes little bytes.length).drop _ = _
  simp

theorem lengthBytes_recover (little : Bool) (length : Nat) (bounded : length < 2 ^ 61) :
    readLittleEndian (if little then lengthBytes little length else (lengthBytes little length).reverse) =
      length * 8 := by
  have fits : length * 8 < 256 ^ 8 := by norm_num at *; omega
  cases little <;> simp [lengthBytes, readLittleEndian_encode 8 _ fits]

theorem pad_reverse_take_length (little : Bool) (bytes : Bytes) :
    (pad little bytes).reverse.take 8 = (lengthBytes little bytes.length).reverse := by
  simp [pad, List.reverse_append, List.append_assoc]

/-- Correct padding is injective on the standard byte-length domain. This
preprocessing fact does not assert that the compression-based digest is injective. -/
theorem pad_injective {little : Bool} {left right : Bytes}
    (leftBound : left.length < 2 ^ 61) (rightBound : right.length < 2 ^ 61)
    (same : pad little left = pad little right) : left = right := by
  have tail := congrArg (fun bytes : Bytes => bytes.reverse.take 8) same
  rw [pad_reverse_take_length, pad_reverse_take_length] at tail
  have encoded : lengthBytes little left.length = lengthBytes little right.length :=
    List.reverse_injective tail
  have lengths := congrArg (fun bytes => readLittleEndian (if little then bytes else bytes.reverse)) encoded
  rw [lengthBytes_recover little _ leftBound, lengthBytes_recover little _ rightBound] at lengths
  have sameLength : left.length = right.length := by omega
  have head := congrArg (List.take left.length) same
  rw [pad_take, sameLength, pad_take] at head
  exact head

/-- Disjoint consecutive 64-byte chunks. The padding theorem guarantees that
no bytes are discarded and no short block is passed to compression. -/
def blocks (bytes : Bytes) : List Bytes :=
  (List.replicate (bytes.length / 64) 64).splitLengths bytes

@[simp] theorem blocks_length (bytes : Bytes) : (blocks bytes).length = bytes.length / 64 := by
  simp [blocks]

theorem blocks_flatten (bytes : Bytes) (whole : bytes.length % 64 = 0) :
    (blocks bytes).flatten = bytes := by
  apply List.flatten_splitLengths
  simp only [List.sum_replicate, smul_eq_mul]
  omega

theorem blocks_all_length (bytes : Bytes) (whole : bytes.length % 64 = 0) :
    ∀ block ∈ blocks bytes, block.length = 64 := by
  have sizes : (blocks bytes).map List.length = List.replicate (bytes.length / 64) 64 := by
    apply List.map_splitLengths_length
    simp only [List.sum_replicate, smul_eq_mul]
    omega
  intro block mem
  have present : block.length ∈ (blocks bytes).map List.length := List.mem_map.mpr ⟨block, mem, rfl⟩
  rw [sizes] at present
  exact (List.mem_replicate.mp present).2

def readWord (little : Bool) (bytes : Bytes) : UInt32 :=
  UInt32.ofNat (readLittleEndian (if little then bytes else bytes.reverse))

def wordBytes (little : Bool) (word : UInt32) : Bytes :=
  if little then littleEndian 4 word.toNat else (littleEndian 4 word.toNat).reverse

theorem readLittleEndian_bound (bytes : Bytes) : readLittleEndian bytes < 256 ^ bytes.length := by
  induction bytes with
  | nil => simp [readLittleEndian]
  | cons byte bytes ih =>
    have bound := byte.toNat_lt
    simp only [readLittleEndian, List.length_cons, pow_succ]
    omega

/-- Four-byte input decoding preserves the exact unsigned integer; the UInt32
constructor does not reduce a larger integer in an actual compression word. -/
theorem readWord_toNat (little : Bool) (bytes : Bytes) (width : bytes.length = 4) :
    (readWord little bytes).toNat = readLittleEndian (if little then bytes else bytes.reverse) := by
  have size : (if little then bytes else bytes.reverse).length = 4 := by cases little <;> simp [width]
  have bounded := readLittleEndian_bound (if little then bytes else bytes.reverse)
  rw [size] at bounded
  have fits : readLittleEndian (if little then bytes else bytes.reverse) < 2 ^ 32 := by
    norm_num at bounded ⊢
    exact bounded
  simp only [readWord, UInt32.toNat_ofNat', Nat.mod_eq_of_lt fits]

theorem word_slice_length (bytes : Bytes) (whole : bytes.length = 64) (index : Nat)
    (bounded : index < 16) : ((bytes.drop (4 * index)).take 4).length = 4 := by
  simp only [List.length_take, List.length_drop, whole]
  omega

@[simp] theorem wordBytes_length (little : Bool) (word : UInt32) :
    (wordBytes little word).length = 4 := by cases little <;> simp [wordBytes]

theorem readWord_wordBytes (little : Bool) (word : UInt32) :
    readWord little (wordBytes little word) = word := by
  have fits : word.toNat < 256 ^ 4 := by have bound := word.toNat_lt; norm_num at *; exact bound
  cases little <;> simp [readWord, wordBytes, readLittleEndian_encode 4 _ fits]

def rotr (word : UInt32) (bits : UInt32) : UInt32 := (word >>> bits) ||| (word <<< (32 - bits))
def rotl (word : UInt32) (bits : UInt32) : UInt32 := (word <<< bits) ||| (word >>> (32 - bits))

/-- A declarative sequential transition relation, with no reference to folds. -/
inductive Trace {State Input : Type*} (step : State → Input → State) : State → List Input → State → Prop
  | nil (state) : Trace step state [] state
  | cons {before middle after input inputs} (head : step before input = middle)
      (tail : Trace step middle inputs after) : Trace step before (input :: inputs) after

theorem trace_foldl {State Input : Type*} (step : State → Input → State) (state : State) (inputs : List Input) :
    Trace step state inputs (inputs.foldl step state) := by
  induction inputs generalizing state with
  | nil => exact .nil _
  | cons input inputs ih => exact .cons rfl (ih _)

theorem Trace.result {State Input : Type*} {step : State → Input → State} {state result : State} {inputs : List Input}
    (trace : Trace step state inputs result) : result = inputs.foldl step state := by
  induction trace with
  | nil => rfl
  | cons head _ ih => simpa only [List.foldl_cons, head] using ih

end PQSBImprove.Hash
