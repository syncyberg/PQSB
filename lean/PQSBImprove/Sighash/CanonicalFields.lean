/- Universal byte labels for the nine canonical ALL preimages. The label
domain is independent of any component hash function or transaction family.
Labels retain opaque component digests, not their source transactions. In
particular, they do not determine alternative sighash messages or input indices.
No realizability, hash injectivity, or distributional assumption is used. -/
module
public import PQSBImprove.Sighash.ContextBinding

@[expose] public section
namespace PQSBImprove.Sighash.CanonicalFields
open Selection Segwit

/-- The fixed-width fields surrounding scriptCode and preceding hashType.
The three aggregate digests are opaque byte vectors. -/
@[ext] structure Fields where
  version : UInt32
  prevouts : Fin 32 → UInt8
  sequences : Fin 32 → UInt8
  previous : Outpoint
  amount : UInt64
  sequence : UInt32
  outputs : Fin 32 → UInt8
  locktime : UInt32

/-- Extract the fields actually selected for a mode. Using a different mode
may change the three aggregate digests. -/
def ofContextAt (hash : Hash256) (context : Context) (hashType : UInt8) : Fields :=
  ⟨context.tx.version, prevoutsHash hash context.tx hashType,
    sequenceHash hash context.tx hashType, context.input.previous,
    context.amount, context.input.sequence, outputsHash hash context hashType,
    context.tx.locktime⟩

def ofContext (hash : Hash256) (context : Context) : Fields :=
  ofContextAt hash context 1

/-- Serialize opaque fields and a caller-supplied script and mode. Changing
the last byte here does not recompute the aggregate fields for that mode. -/
def message (fields : Fields) (script : Bytes) (hashType : UInt8) : Bytes :=
  [littleEndian 4 fields.version.toNat,
   List.ofFn fields.prevouts, List.ofFn fields.sequences, fields.previous.bytes,
   serializedScript script, littleEndian 8 fields.amount.toNat,
   littleEndian 4 fields.sequence.toNat, List.ofFn fields.outputs,
   littleEndian 4 fields.locktime.toNat, littleEndian 4 hashType.toNat].flatten

theorem message_ofContextAt (hash : Hash256) (context : Context)
    (script : Bytes) (hashType : UInt8) :
    message (ofContextAt hash context hashType) script hashType =
      preimage hash context script hashType := rfl

theorem message_ofContext (hash : Hash256) (context : Context) (script : Bytes) :
    message (ofContext hash context) script 1 = preimage hash context script 1 := rfl

theorem message_length (fields : Fields) (script : Bytes) (hashType : UInt8) :
    (message fields script hashType).length =
      156 + compactWidth script.length + script.length := by
  simp [message, serializedScript, Nat.add_assoc]
  omega

theorem message_min_length (fields : Fields) (script : Bytes) (hashType : UInt8) :
    157 ≤ (message fields script hashType).length := by
  rw [message_length]
  have width : 1 ≤ compactWidth script.length := by
    unfold compactWidth
    split_ifs <;> omega
  omega

theorem message_ne_short (fields : Fields) (script : Bytes) (hashType : UInt8)
    {bytes : Bytes} (short : bytes.length < 157) : message fields script hashType ≠ bytes := by
  intro same
  have length := message_min_length fields script hashType
  rw [same] at length
  omega

theorem recover_version (fields : Fields) (script : Bytes) (hashType : UInt8) :
    readLittleEndian ((message fields script hashType).take 4) = fields.version.toNat := by
  have recovered := readLittleEndian_encode 4 fields.version.toNat
    (by simpa using fields.version.toNat_lt)
  simpa [message, List.take_append, List.append_assoc] using recovered

theorem recover_prevouts (fields : Fields) (script : Bytes) (hashType : UInt8) :
    ((message fields script hashType).drop 4).take 32 = List.ofFn fields.prevouts := by
  simp [message]

theorem recover_sequences (fields : Fields) (script : Bytes) (hashType : UInt8) :
    ((message fields script hashType).drop 36).take 32 = List.ofFn fields.sequences := by
  simp [message, List.drop_append, List.take_append, List.drop_eq_nil_of_le]

theorem recover_outpoint (fields : Fields) (script : Bytes) (hashType : UInt8) :
    ((message fields script hashType).drop 68).take 36 = fields.previous.bytes := by
  simp [message, List.drop_append, List.drop_eq_nil_of_le]

theorem recover_amount (fields : Fields) (script : Bytes) (hashType : UInt8) :
    readLittleEndian ((((message fields script hashType).reverse.drop 44).take 8).reverse) =
      fields.amount.toNat := by
  have recovered := readLittleEndian_encode 8 fields.amount.toNat
    (by simpa using fields.amount.toNat_lt)
  simpa [message, List.reverse_append, List.drop_append, List.take_append,
    List.append_assoc, List.drop_eq_nil_of_le] using recovered

theorem recover_sequence (fields : Fields) (script : Bytes) (hashType : UInt8) :
    readLittleEndian ((((message fields script hashType).reverse.drop 40).take 4).reverse) =
      fields.sequence.toNat := by
  have recovered := readLittleEndian_encode 4 fields.sequence.toNat
    (by simpa using fields.sequence.toNat_lt)
  simpa [message, List.reverse_append, List.drop_append, List.take_append,
    List.append_assoc, List.drop_eq_nil_of_le] using recovered

theorem recover_outputs (fields : Fields) (script : Bytes) (hashType : UInt8) :
    (((message fields script hashType).reverse.drop 8).take 32).reverse =
      List.ofFn fields.outputs := by
  simp [message, List.reverse_append, List.drop_append, List.take_append,
    List.append_assoc, List.drop_eq_nil_of_le]

theorem recover_locktime (fields : Fields) (script : Bytes) (hashType : UInt8) :
    readLittleEndian ((((message fields script hashType).reverse.drop 4).take 4).reverse) =
      fields.locktime.toNat := by
  have recovered := readLittleEndian_encode 4 fields.locktime.toNat
    (by simpa using fields.locktime.toNat_lt)
  simpa [message, List.reverse_append, List.drop_append, List.take_append,
    List.append_assoc] using recovered

theorem recover_hashType (fields : Fields) (script : Bytes) (hashType : UInt8) :
    readLittleEndian (((message fields script hashType).reverse.take 4).reverse) =
      hashType.toNat := by
  have fits : hashType.toNat < 256 ^ 4 := by
    have bound := hashType.toNat_lt
    norm_num at *
    omega
  have recovered := readLittleEndian_encode 4 hashType.toNat fits
  simpa [message, List.reverse_append, List.take_append, List.append_assoc] using recovered

theorem recover_script (fields : Fields) (script : Bytes) (hashType : UInt8) :
    ((message fields script hashType).drop (104 + compactWidth script.length)).take
      script.length = script := by
  have dropped : (message fields script hashType).drop 104 =
      serializedScript script ++ littleEndian 8 fields.amount.toNat ++
      littleEndian 4 fields.sequence.toNat ++ List.ofFn fields.outputs ++
      littleEndian 4 fields.locktime.toNat ++ littleEndian 4 hashType.toNat := by
    simp [message, Outpoint.bytes, List.drop_append, List.append_assoc]
  rw [← List.drop_drop, dropped]
  simp [serializedScript, List.append_assoc]

theorem scriptLength_of_message_eq {left right : Fields} {script script' : Bytes}
    {hashType hashType' : UInt8}
    (same : message left script hashType = message right script' hashType') :
    script.length = script'.length := by
  have length := congrArg List.length same
  rw [message_length, message_length] at length
  rcases lt_trichotomy script.length script'.length with shorter | equal | longer
  · have width := compactWidth_mono (Nat.le_of_lt shorter)
    omega
  · exact equal
  · have width := compactWidth_mono (Nat.le_of_lt longer)
    omega

theorem script_of_message_eq {left right : Fields} {script script' : Bytes}
    {hashType hashType' : UInt8}
    (same : message left script hashType = message right script' hashType') :
    script = script' := by
  have size := scriptLength_of_message_eq same
  have bytes := congrArg (fun bytes : Bytes =>
    (bytes.drop (104 + compactWidth script.length)).take script.length) same
  rw [recover_script, size, recover_script] at bytes
  exact bytes

theorem hashType_of_message_eq {left right : Fields} {script script' : Bytes}
    {hashType hashType' : UInt8}
    (same : message left script hashType = message right script' hashType') :
    hashType = hashType' := by
  have bytes := congrArg (fun bytes : Bytes => readLittleEndian ((bytes.reverse.take 4).reverse)) same
  rw [recover_hashType, recover_hashType] at bytes
  exact UInt8.toNat_inj.mp bytes

/-- Every opaque common field is recoverable even when both scriptCode and
hashType differ. This does not recover component serialization preimages. -/
theorem fields_of_message_eq {left right : Fields} {script script' : Bytes}
    {hashType hashType' : UInt8}
    (same : message left script hashType = message right script' hashType') : left = right := by
  apply Fields.ext
  · apply UInt32.toNat_inj.mp
    simpa only [recover_version] using
      congrArg (fun bytes : Bytes => readLittleEndian (bytes.take 4)) same
  · apply List.ofFn_inj.mp
    simpa only [recover_prevouts] using congrArg (fun bytes : Bytes => (bytes.drop 4).take 32) same
  · apply List.ofFn_inj.mp
    simpa only [recover_sequences] using congrArg (fun bytes : Bytes => (bytes.drop 36).take 32) same
  · apply Transaction.outpoint_bytes_injective
    simpa only [recover_outpoint] using congrArg (fun bytes : Bytes => (bytes.drop 68).take 36) same
  · apply UInt64.toNat_inj.mp
    simpa only [recover_amount] using congrArg (fun bytes : Bytes =>
      readLittleEndian (((bytes.reverse.drop 44).take 8).reverse)) same
  · apply UInt32.toNat_inj.mp
    simpa only [recover_sequence] using congrArg (fun bytes : Bytes =>
      readLittleEndian (((bytes.reverse.drop 40).take 4).reverse)) same
  · apply List.ofFn_inj.mp
    simpa only [recover_outputs] using congrArg (fun bytes : Bytes =>
      ((bytes.reverse.drop 8).take 32).reverse) same
  · apply UInt32.toNat_inj.mp
    simpa only [recover_locktime] using congrArg (fun bytes : Bytes =>
      readLittleEndian (((bytes.reverse.drop 4).take 4).reverse)) same

theorem message_eq_iff (left right : Fields) (script script' : Bytes) (hashType hashType' : UInt8) :
    message left script hashType = message right script' hashType' ↔
      left = right ∧ script = script' ∧ hashType = hashType' := by
  constructor
  · intro same
    exact ⟨fields_of_message_eq same, script_of_message_eq same, hashType_of_message_eq same⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

/-- A finite label domain without enumerating transactions, scripts, or hash
functions. The encoding here is only a finiteness witness, not a sampler. -/
private def finiteCode (fields : Fields) : List.Vector (Fin 256) 157 :=
  ⟨(message fields [] 1).map UInt8.toFin, by simp [message_length, compactWidth]⟩

private theorem finiteCode_injective : Function.Injective finiteCode := by
  intro left right same
  apply fields_of_message_eq (script := []) (script' := []) (hashType := 1) (hashType' := 1)
  have bytes := congrArg Subtype.val same
  exact (List.map_inj_right (fun _ _ equal => UInt8.toFin_inj.mp equal)).mp bytes

instance : Finite Fields := Finite.of_injective finiteCode finiteCode_injective

/-- Fixed-script canonical blocks indexed by opaque ALL fields, independent
of the hash function that might have produced those fields. -/
def block (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fields : Fields) (index : Fin 9) : Bytes :=
  message fields (actualGateContext pool first pub index) 1

theorem block_ofContext (hash : Hash256) (context : Context)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) :
    block pool first pub (ofContext hash context) =
      canonicalGatePreimages hash context pool first pub := rfl

theorem block_length (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fields : Fields) (index : Fin 9) :
    (block pool first pub fields index).length =
      156 + compactWidth (actualGateContext pool first pub index).length +
        (actualGateContext pool first pub index).length :=
  message_length fields (actualGateContext pool first pub index) 1

/-- One fixed finite byte bound covers all opaque labels and coordinates for
the named script, independently of component hashes and transaction choices. -/
def blockBound (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) : Nat :=
  156 + compactWidth (fullBytes pool first pub).length + (fullBytes pool first pub).length

theorem block_bounded (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fields : Fields) (index : Fin 9) :
    (block pool first pub fields index).length ≤ blockBound pool first pub := by
  have scripts := (actualGateContext_length_strictAnti pool first pub).antitone
    (show (0 : Fin 9) ≤ index by exact Fin.zero_le _)
  rw [actualGateContext_zero] at scripts
  have widths := compactWidth_mono scripts
  rw [block_length, blockBound]
  omega

theorem block_min_length (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fields : Fields) (index : Fin 9) : 157 ≤ (block pool first pub fields index).length :=
  message_min_length fields (actualGateContext pool first pub index) 1

theorem block_eq_iff (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (left right : Fields) (i j : Fin 9) :
    block pool first pub left i = block pool first pub right j ↔ left = right ∧ i = j := by
  constructor
  · intro same
    exact ⟨fields_of_message_eq same,
      actualGateContext_injective pool first pub (script_of_message_eq same)⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem coordinate_injective (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) :
    Function.Injective (fun request : Fields × Fin 9 => block pool first pub request.1 request.2) := by
  intro left right same
  obtain ⟨fields, index⟩ := (block_eq_iff pool first pub left.1 right.1 left.2 right.2).mp same
  exact Prod.ext fields index

theorem block_injective (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) :
    Function.Injective (block pool first pub) := by
  intro left right same
  exact ((block_eq_iff pool first pub left right 0 0).mp (congrFun same 0)).1

theorem blocks_disjoint {pool : Bytecode.CommitmentPool} {first : Nat} {pub : Bytes}
    {left right : Fields} (different : left ≠ right) (i j : Fin 9) :
    block pool first pub left i ≠ block pool first pub right j := by
  intro same
  exact different ((block_eq_iff pool first pub left right i j).mp same).1

theorem blocks_eq_or_disjoint (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (left right : Fields) :
    block pool first pub left = block pool first pub right ∨
      ∀ i j, block pool first pub left i ≠ block pool first pub right j := by
  classical
  by_cases same : left = right
  · exact Or.inl (congrArg (block pool first pub) same)
  · exact Or.inr (blocks_disjoint same)

theorem block_ne_other (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fields otherFields : Fields) (index : Fin 9) (script : Bytes) {hashType : UInt8}
    (other : hashType ≠ 1) :
    block pool first pub fields index ≠ message otherFields script hashType := by
  intro same
  exact other (hashType_of_message_eq same).symm

/-- Every actual non-ALL BIP143 query is disjoint from every opaque ALL block,
including contexts and hash functions chosen after earlier observations. -/
theorem block_ne_actual_other (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fields : Fields) (index : Fin 9) (hash : Hash256) (context : Context) (script : Bytes)
    {hashType : UInt8} (other : hashType ≠ 1) :
    block pool first pub fields index ≠ preimage hash context script hashType := by
  rw [← message_ofContextAt hash context script hashType]
  exact block_ne_other pool first pub fields _ index script other

end PQSBImprove.Sighash.CanonicalFields
