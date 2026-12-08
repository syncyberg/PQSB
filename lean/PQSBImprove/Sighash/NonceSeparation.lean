/- Deterministic nonce separation for the pinned Python search schedule.
Recovering the selected input's sequence and the transaction locktime needs
no component-hash injectivity. The bounded schedule has no repeated query
inputs; this is not a randomness or first-success distribution theorem. -/
module
public import PQSBImprove.Sighash.Separation

@[expose] public section
namespace PQSBImprove.Sighash
open Selection Segwit

/-- The current input sequence remains explicit for every hash type, even
when the aggregate sequence hash is disabled. Its field is 40 bytes from
the end of the preimage. -/
theorem preimage_sequence (hash : Hash256) (context : Context) (script : Bytes) (hashType : UInt8) :
    readLittleEndian ((((preimage hash context script hashType).reverse.drop 40).take 4).reverse) =
      context.input.sequence.toNat := by
  have fits : context.input.sequence.toNat < 256 ^ 4 := by
    have bound := context.input.sequence.toNat_lt
    norm_num at *
    exact bound
  have recover := readLittleEndian_encode 4 context.input.sequence.toNat fits
  have locktimeDropped : (littleEndian 4 context.tx.locktime.toNat).reverse.drop 36 = [] :=
    List.drop_eq_nil_of_le (by simp)
  have hashTypeDropped : (littleEndian 4 hashType.toNat).reverse.drop 40 = [] :=
    List.drop_eq_nil_of_le (by simp)
  simpa [preimage, preimageFields, List.reverse_append, List.drop_append,
    List.take_append, List.append_assoc, locktimeDropped, hashTypeDropped] using recover

/-- The locktime precedes the final four-byte hash-type field. -/
theorem preimage_locktime (hash : Hash256) (context : Context) (script : Bytes) (hashType : UInt8) :
    readLittleEndian ((((preimage hash context script hashType).reverse.drop 4).take 4).reverse) =
      context.tx.locktime.toNat := by
  have fits : context.tx.locktime.toNat < 256 ^ 4 := by
    have bound := context.tx.locktime.toNat_lt
    norm_num at *
    exact bound
  have recover := readLittleEndian_encode 4 context.tx.locktime.toNat fits
  simpa [preimage, preimageFields, List.reverse_append, List.drop_append,
    List.take_append, List.append_assoc] using recover

theorem nonce_of_preimage_eq {hash hash' : Hash256} {context context' : Context}
    {script script' : Bytes} {hashType hashType' : UInt8}
    (same : preimage hash context script hashType = preimage hash' context' script' hashType') :
    context.input.sequence = context'.input.sequence ∧ context.tx.locktime = context'.tx.locktime := by
  constructor
  · have values := congrArg (fun bytes : Bytes =>
      readLittleEndian (((bytes.reverse.drop 40).take 4).reverse)) same
    rw [preimage_sequence, preimage_sequence] at values
    exact UInt32.toNat_inj.mp values
  · have values := congrArg (fun bytes : Bytes =>
      readLittleEndian (((bytes.reverse.drop 4).take 4).reverse)) same
    rw [preimage_locktime, preimage_locktime] at values
    exact UInt32.toNat_inj.mp values

theorem preimage_ne_of_nonce_ne {hash hash' : Hash256} {context context' : Context}
    {script script' : Bytes} {hashType hashType' : UInt8}
    (different : (context.input.sequence, context.tx.locktime) ≠
      (context'.input.sequence, context'.tx.locktime)) :
    preimage hash context script hashType ≠ preimage hash' context' script' hashType' := by
  intro same
  obtain ⟨sequence, locktime⟩ := nonce_of_preimage_eq same
  exact different (Prod.ext sequence locktime)

private def preimagePrefix (hash : Hash256) (context : Context) (hashType : UInt8) : Bytes :=
  littleEndian 4 context.tx.version.toNat ++ List.ofFn (prevoutsHash hash context.tx hashType) ++
    List.ofFn (sequenceHash hash context.tx hashType) ++ context.input.previous.bytes

private def preimageSuffix (hash : Hash256) (context : Context) (hashType : UInt8) : Bytes :=
  littleEndian 8 context.amount.toNat ++ littleEndian 4 context.input.sequence.toNat ++
    List.ofFn (outputsHash hash context hashType) ++ littleEndian 4 context.tx.locktime.toNat ++
    littleEndian 4 hashType.toNat

private theorem preimagePrefix_length (hash : Hash256) (context : Context) (hashType : UInt8) :
    (preimagePrefix hash context hashType).length = 104 := by simp [preimagePrefix]

private theorem preimage_decompose (hash : Hash256) (context : Context) (script : Bytes) (hashType : UInt8) :
    preimage hash context script hashType = preimagePrefix hash context hashType ++
      serializedScript script ++ preimageSuffix hash context hashType := by
  simp [preimage, preimageFields, preimagePrefix, preimageSuffix, List.append_assoc]

private theorem preimage_take_prefix (hash : Hash256) (context : Context) (script : Bytes) (hashType : UInt8) :
    (preimage hash context script hashType).take 104 = preimagePrefix hash context hashType := by
  rw [preimage_decompose, List.append_assoc, ← preimagePrefix_length hash context hashType, List.take_left]

/-- Once a known common scriptCode yields equal preimages, replacing it with
another common scriptCode preserves equality. This only recovers equality of
serialized component hashes and fields, not the transactions that produced them. -/
theorem preimage_replace_script {hash hash' : Hash256} {context context' : Context}
    {original : Bytes} {hashType hashType' : UInt8}
    (same : preimage hash context original hashType = preimage hash' context' original hashType')
    (replacement : Bytes) :
    preimage hash context replacement hashType = preimage hash' context' replacement hashType' := by
  have prefixes := congrArg (List.take 104) same
  rw [preimage_take_prefix, preimage_take_prefix] at prefixes
  rw [preimage_decompose, preimage_decompose, prefixes] at same
  have suffixes := List.append_cancel_left same
  rw [preimage_decompose, preimage_decompose, prefixes, suffixes]

/-- An overlap of two canonical ALL blocks identifies its index and then the
entire nine-preimage block. Alternative hash types and raw transactions are
not identified by this conclusion. -/
theorem canonical_block_eq_of_overlap {hash hash' : Hash256} {context context' : Context}
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) {left right : Fin 9}
    (same : canonicalGatePreimages hash context pool first pub left =
      canonicalGatePreimages hash' context' pool first pub right) :
    canonicalGatePreimages hash context pool first pub =
      canonicalGatePreimages hash' context' pool first pub := by
  have indices := (actualGatePreimage_eq_indices same).1
  subst right
  funext index
  exact preimage_replace_script same (actualGateContext pool first pub index)

theorem canonical_blocks_eq_or_disjoint (hash hash' : Hash256) (context context' : Context)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) :
    canonicalGatePreimages hash context pool first pub = canonicalGatePreimages hash' context' pool first pub ∨
      ∀ left right, canonicalGatePreimages hash context pool first pub left ≠
        canonicalGatePreimages hash' context' pool first pub right := by
  classical
  by_cases same : canonicalGatePreimages hash context pool first pub =
      canonicalGatePreimages hash' context' pool first pub
  · exact Or.inl same
  · exact Or.inr (fun _ _ overlap => same (canonical_block_eq_of_overlap pool first pub overlap))

/-- Set the selected input's sequence and the locktime, preserving the other
transaction fields, selected input index, and UTXO amount. -/
def Context.withNonce (context : Context) (sequence locktime : UInt32) : Context where
  tx := {context.tx with
    inputs := context.tx.inputs.modify context.inputIndex.val (fun input => {input with sequence})
    locktime := locktime}
  inputIndex := ⟨context.inputIndex.val, by simp⟩
  amount := context.amount

@[simp] theorem Context.withNonce_sequence (context : Context) (sequence locktime : UInt32) :
    (context.withNonce sequence locktime).input.sequence = sequence := by
  simp [Context.input, Context.withNonce]

@[simp] theorem Context.withNonce_locktime (context : Context) (sequence locktime : UInt32) :
    (context.withNonce sequence locktime).tx.locktime = locktime := rfl

@[simp] theorem Context.withNonce_index (context : Context) (sequence locktime : UInt32) :
    (context.withNonce sequence locktime).inputIndex.val = context.inputIndex.val := rfl

@[simp] theorem Context.withNonce_amount (context : Context) (sequence locktime : UInt32) :
    (context.withNonce sequence locktime).amount = context.amount := rfl

@[simp] theorem Context.withNonce_outpoint (context : Context) (sequence locktime : UInt32) :
    (context.withNonce sequence locktime).input.previous = context.input.previous := by
  simp [Context.input, Context.withNonce]

namespace NonceSchedule

/-- `p2wsh.py:126-140`: sequence counters 1 through 2^31-1, with
2^29 successive locktimes starting at 500000000 for each counter. -/
def locktimeCount : Nat := 2 ^ 29
def locktimeStart : Nat := 500000000
def sequenceCount : Nat := 2 ^ 31 - 1
def count : Nat := sequenceCount * locktimeCount
abbrev Attempt := Fin count

def counter (attempt : Attempt) : Nat := 1 + attempt.val / locktimeCount
def sequenceNat (counter : Nat) : Nat := (2 ^ 31) ||| counter
def sequence (attempt : Attempt) : UInt32 := UInt32.ofNat (sequenceNat (counter attempt))
def locktime (attempt : Attempt) : UInt32 :=
  UInt32.ofNat (locktimeStart + attempt.val % locktimeCount)

theorem counter_range (attempt : Attempt) : 0 < counter attempt ∧ counter attempt < 2 ^ 31 := by
  have bound := attempt.isLt
  simp only [counter, count, sequenceCount, locktimeCount] at *
  norm_num at *
  omega

theorem sequenceNat_eq_add {counter : Nat} (bounded : counter < 2 ^ 31) :
    sequenceNat counter = 2 ^ 31 + counter := by
  rw [sequenceNat, Nat.or_comm, Nat.or_two_pow_eq_add_of_lt bounded, Nat.add_comm]

theorem sequence_value (attempt : Attempt) :
    (sequence attempt).toNat = 2 ^ 31 + counter attempt := by
  have bounded := (counter_range attempt).2
  have fits : 2 ^ 31 + counter attempt < 2 ^ 32 := by norm_num at *; omega
  simp only [sequence, sequenceNat_eq_add bounded, UInt32.toNat_ofNat', Nat.mod_eq_of_lt fits]

theorem locktime_value (attempt : Attempt) :
    (locktime attempt).toNat = locktimeStart + attempt.val % locktimeCount := by
  have remainder := Nat.mod_lt attempt.val (show 0 < locktimeCount by decide)
  have fits : locktimeStart + attempt.val % locktimeCount < 2 ^ 32 := by
    simp only [locktimeCount, locktimeStart] at *
    norm_num at *
    omega
  simp only [locktime, UInt32.toNat_ofNat', Nat.mod_eq_of_lt fits]

theorem locktime_range (attempt : Attempt) :
    locktimeStart ≤ (locktime attempt).toNat ∧
      (locktime attempt).toNat < locktimeStart + locktimeCount := by
  rw [locktime_value]
  have remainder := Nat.mod_lt attempt.val (show 0 < locktimeCount by decide)
  omega

/-- Exact row-major indexing of the two bounded Python loops: the locktime
offset varies inside the sequence-counter offset. -/
def rowMajor : (Fin sequenceCount × Fin locktimeCount) ≃ Attempt := finProdFinEquiv

theorem rowMajor_value (position : Fin sequenceCount × Fin locktimeCount) :
    (rowMajor position).val = position.2.val + locktimeCount * position.1.val := rfl

theorem rowMajor_fields (position : Fin sequenceCount × Fin locktimeCount) :
    counter (rowMajor position) = 1 + position.1.val ∧
      (locktime (rowMajor position)).toNat = locktimeStart + position.2.val := by
  have original := rowMajor.symm_apply_apply position
  have quotient := congrArg (fun pair : Fin sequenceCount × Fin locktimeCount => pair.1.val) original
  have remainder := congrArg (fun pair : Fin sequenceCount × Fin locktimeCount => pair.2.val) original
  change (rowMajor position).val / locktimeCount = position.1.val at quotient
  change (rowMajor position).val % locktimeCount = position.2.val at remainder
  constructor
  · simp only [counter, quotient]
  · rw [locktime_value, remainder]

theorem nonce_injective : Function.Injective (fun attempt : Attempt => (sequence attempt, locktime attempt)) := by
  intro left right same
  have sequenceEqual := congrArg (fun pair : UInt32 × UInt32 => pair.1.toNat) same
  have locktimeEqual := congrArg (fun pair : UInt32 × UInt32 => pair.2.toNat) same
  simp only [sequence_value, locktime_value, counter] at sequenceEqual locktimeEqual
  apply Fin.ext
  have leftParts := Nat.mod_add_div left.val locktimeCount
  have rightParts := Nat.mod_add_div right.val locktimeCount
  simp only [locktimeCount] at *
  norm_num at *
  omega

def context (base : Context) (attempt : Attempt) : Context :=
  base.withNonce (sequence attempt) (locktime attempt)

/-- Every attempt and every gate/hash-type coordinate has a distinct byte
preimage. Component-hash functions may differ arbitrarily across attempts. -/
def query (hash : Attempt → Hash256) (base : Context) (pool : Bytecode.CommitmentPool)
    (first : Nat) (pub : Bytes) (request : Attempt × (Fin 9 × UInt8)) : Bytes :=
  actualGatePreimage (hash request.1) (context base request.1) pool first pub request.2.1 request.2.2

theorem query_injective (hash : Attempt → Hash256) (base : Context) (pool : Bytecode.CommitmentPool)
    (first : Nat) (pub : Bytes) : Function.Injective (query hash base pool first pub) := by
  intro left right same
  have nonce := nonce_of_preimage_eq same
  simp only [context, Context.withNonce_sequence, Context.withNonce_locktime] at nonce
  have indices := actualGatePreimage_eq_indices same
  apply Prod.ext
  · apply nonce_injective
    exact Prod.ext nonce.1 nonce.2
  · exact Prod.ext indices.1 indices.2

/-- The accelerated wrapper's unbounded counter cannot inherit this theorem
indefinitely: setting bit 31 repeats a valid serialized sequence. -/
theorem sequenceNat_repeats : sequenceNat 1 = sequenceNat (2 ^ 31 + 1) := by decide +kernel

/-- Beyond the 32-bit domain Python's `<I` pack rejects the integer; it does
not perform the UInt32 wrap used by a total fixed-width model. -/
theorem sequenceNat_overflows : 2 ^ 32 ≤ sequenceNat (2 ^ 32) := by decide +kernel

end NonceSchedule
end PQSBImprove.Sighash
