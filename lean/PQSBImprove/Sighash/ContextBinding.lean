/- What equality of canonical ALL preimages binds, and what it does not.
The component hash is fixed. Distinct component serializations with equal
digests are retained as explicit collision witnesses. Output CompactSize
domains and the selected input index are separate conditions; raw scriptSig,
witness data, and ledger validity are not recovered by BIP143. -/
module
public import PQSBImprove.Sighash.NonceSeparation
public import PQSBImprove.Transaction.Decode
public import PQSBImprove.Transaction.Context

@[expose] public section
namespace PQSBImprove.Sighash.ContextBinding
open Selection

/-- A prefix decoder that rejects empty input makes concatenated valid
encodings uniquely decodable, even without an encoded element count. -/
theorem flatMap_injective_of_reader {α : Type} (reader : Transaction.Reader α)
    (encode : α → Bytes) (valid : α → Prop)
    (empty : reader [] = none)
    (roundtrip : ∀ value, valid value → ∀ rest, reader (encode value ++ rest) = some (value, rest))
    (left right : List α) (leftValid : ∀ value ∈ left, valid value)
    (rightValid : ∀ value ∈ right, valid value)
    (same : left.flatMap encode = right.flatMap encode) : left = right := by
  induction left generalizing right with
  | nil =>
    cases right with
    | nil => rfl
    | cons head tail =>
      have parsed := congrArg reader same
      simp only [List.flatMap_nil, List.flatMap_cons, empty,
        roundtrip head (rightValid head (by simp))] at parsed
      contradiction
  | cons head tail ih =>
    cases right with
    | nil =>
      have parsed := congrArg reader same
      simp only [List.flatMap_nil, List.flatMap_cons, empty,
        roundtrip head (leftValid head (by simp))] at parsed
      contradiction
    | cons other rest =>
      have parsed := congrArg reader same
      simp only [List.flatMap_cons, roundtrip head (leftValid head (by simp)),
        roundtrip other (rightValid other (by simp))] at parsed
      obtain ⟨headEq, tailEq⟩ := Prod.mk.inj (Option.some.inj parsed)
      exact congrArg₂ List.cons headEq (ih rest
        (fun value member => leftValid value (by simp [member]))
        (fun value member => rightValid value (by simp [member])) tailEq)

private def readOutpoint : Transaction.Reader Outpoint := fun raw => do
  let (txid, rest) ← Transaction.readHash raw
  let (index, rest) ← Transaction.read32 rest
  return (⟨txid, index⟩, rest)

private theorem readOutpoint_append (outpoint : Outpoint) (rest : Bytes) :
    readOutpoint (outpoint.bytes ++ rest) = some (outpoint, rest) := by
  simp only [readOutpoint, Outpoint.bytes, List.append_assoc, Transaction.readHash_append,
    Transaction.read32_append, bind, Option.bind, pure]

theorem outpoints_injective : Function.Injective (fun values : List Outpoint => values.flatMap Outpoint.bytes) := by
  intro left right same
  exact flatMap_injective_of_reader readOutpoint Outpoint.bytes (fun _ => True)
    (by rfl) (fun value _ rest => readOutpoint_append value rest) left right
    (fun _ _ => trivial) (fun _ _ => trivial) same

theorem sequences_injective :
    Function.Injective (fun values : List UInt32 => values.flatMap (fun value => littleEndian 4 value.toNat)) := by
  intro left right same
  exact flatMap_injective_of_reader Transaction.read32 (fun value => littleEndian 4 value.toNat)
    (fun _ => True) (by rfl) (fun value _ rest => Transaction.read32_append value rest)
    left right (fun _ _ => trivial) (fun _ _ => trivial) same

theorem outputs_injective (left right : List Output)
    (leftValid : ∀ output ∈ left, output.script.length < 2 ^ 64)
    (rightValid : ∀ output ∈ right, output.script.length < 2 ^ 64)
    (same : left.flatMap Output.bytes = right.flatMap Output.bytes) : left = right :=
  flatMap_injective_of_reader Transaction.readOutput Output.bytes
    (fun output => output.script.length < 2 ^ 64) (by rfl)
    (fun value bounded rest => Transaction.readOutput_append value rest bounded)
    left right leftValid rightValid same

theorem inputs_eq_of_projections (left right : List Input)
    (outpoints : left.map Input.previous = right.map Input.previous)
    (sequences : left.map Input.sequence = right.map Input.sequence) : left = right := by
  induction left generalizing right with
  | nil => cases right <;> simp_all
  | cons head tail ih =>
    cases right with
    | nil => simp at outpoints
    | cons other rest =>
      simp only [List.map_cons, List.cons.injEq] at outpoints sequences
      have same : head = other := by
        cases head
        cases other
        simp_all
      exact congrArg₂ List.cons same (ih rest outpoints.2 sequences.2)

def prevoutBytes (tx : Sighash.Transaction) : Bytes := tx.inputs.flatMap fun input => input.previous.bytes
def sequenceBytes (tx : Sighash.Transaction) : Bytes := tx.inputs.flatMap fun input => littleEndian 4 input.sequence.toNat
def outputBytes (tx : Sighash.Transaction) : Bytes := tx.outputs.flatMap Output.bytes

/-- These collision witnesses name the exact two ALL component inputs. -/
def ComponentCollision (hash : Hash256) (left right : Sighash.Transaction) : Prop :=
  (prevoutBytes left ≠ prevoutBytes right ∧ hash (prevoutBytes left) = hash (prevoutBytes right)) ∨
  (sequenceBytes left ≠ sequenceBytes right ∧ hash (sequenceBytes left) = hash (sequenceBytes right)) ∨
  (outputBytes left ≠ outputBytes right ∧ hash (outputBytes left) = hash (outputBytes right))

theorem preimage_version (hash : Hash256) (context : Context) (script : Bytes) (hashType : UInt8) :
    readLittleEndian ((preimage hash context script hashType).take 4) = context.tx.version.toNat := by
  have recovered := readLittleEndian_encode 4 context.tx.version.toNat (by simpa using context.tx.version.toNat_lt)
  simpa [preimage, preimageFields, List.take_append, List.append_assoc] using recovered

theorem preimage_prevouts (hash : Hash256) (context : Context) (script : Bytes) (hashType : UInt8) :
    ((preimage hash context script hashType).drop 4).take 32 =
      List.ofFn (prevoutsHash hash context.tx hashType) := by
  simp [preimage, preimageFields]

theorem preimage_sequences (hash : Hash256) (context : Context) (script : Bytes) (hashType : UInt8) :
    ((preimage hash context script hashType).drop 36).take 32 =
      List.ofFn (sequenceHash hash context.tx hashType) := by
  simp [preimage, preimageFields, List.drop_append, List.take_append,
    List.drop_eq_nil_of_le]

theorem preimage_outpoint (hash : Hash256) (context : Context) (script : Bytes) (hashType : UInt8) :
    ((preimage hash context script hashType).drop 68).take 36 = context.input.previous.bytes := by
  simp [preimage, preimageFields, List.drop_append,
    List.drop_eq_nil_of_le]

theorem preimage_outputs (hash : Hash256) (context : Context) (script : Bytes) (hashType : UInt8) :
    (((preimage hash context script hashType).reverse.drop 8).take 32).reverse =
      List.ofFn (outputsHash hash context hashType) := by
  simp [preimage, preimageFields, List.reverse_append, List.drop_append, List.take_append,
    List.append_assoc, List.drop_eq_nil_of_le]

/-- Recoverable ALL data. The input index is deliberately absent. -/
structure AllFieldsSame (hash : Hash256) (left right : Context) : Prop where
  version : left.tx.version = right.tx.version
  locktime : left.tx.locktime = right.tx.locktime
  amount : left.amount = right.amount
  outpoint : left.input.previous = right.input.previous
  sequence : left.input.sequence = right.input.sequence
  prevouts : hash (prevoutBytes left.tx) = hash (prevoutBytes right.tx)
  sequences : hash (sequenceBytes left.tx) = hash (sequenceBytes right.tx)
  outputs : hash (outputBytes left.tx) = hash (outputBytes right.tx)

theorem all_fields {hash : Hash256} {left right : Context} {script script' : Bytes}
    (same : preimage hash left script 1 = preimage hash right script' 1) :
    AllFieldsSame hash left right := by
  have version := congrArg (fun bytes : Bytes => readLittleEndian (bytes.take 4)) same
  rw [preimage_version, preimage_version] at version
  have nonce := nonce_of_preimage_eq same
  have size := scriptLength_of_preimage_eq same
  have amount := congrArg (fun bytes : Bytes =>
    readLittleEndian ((bytes.drop (104 + compactWidth script.length + script.length)).take 8)) same
  rw [preimage_amount, size, preimage_amount] at amount
  have previous := congrArg (fun bytes : Bytes => (bytes.drop 68).take 36) same
  rw [preimage_outpoint, preimage_outpoint] at previous
  have prevouts := congrArg (fun bytes : Bytes => (bytes.drop 4).take 32) same
  rw [preimage_prevouts, preimage_prevouts] at prevouts
  have sequences := congrArg (fun bytes : Bytes => (bytes.drop 36).take 32) same
  rw [preimage_sequences, preimage_sequences] at sequences
  have outputs := congrArg (fun bytes : Bytes => ((bytes.reverse.drop 8).take 32).reverse) same
  rw [preimage_outputs, preimage_outputs] at outputs
  exact ⟨UInt32.toNat_inj.mp version, nonce.2, UInt64.toNat_inj.mp amount,
    Transaction.outpoint_bytes_injective previous, nonce.1,
    List.ofFn_inj.mp prevouts, List.ofFn_inj.mp sequences, List.ofFn_inj.mp outputs⟩

theorem AllFieldsSame.serializations_or_collision {hash : Hash256} {left right : Context}
    (fields : AllFieldsSame hash left right) :
    (prevoutBytes left.tx = prevoutBytes right.tx ∧
      sequenceBytes left.tx = sequenceBytes right.tx ∧ outputBytes left.tx = outputBytes right.tx) ∨
      ComponentCollision hash left.tx right.tx := by
  classical
  by_cases previous : prevoutBytes left.tx = prevoutBytes right.tx
  · by_cases sequences : sequenceBytes left.tx = sequenceBytes right.tx
    · by_cases outputs : outputBytes left.tx = outputBytes right.tx
      · exact Or.inl ⟨previous, sequences, outputs⟩
      · exact Or.inr (Or.inr (Or.inr ⟨outputs, fields.outputs⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨sequences, fields.sequences⟩))
  · exact Or.inr (Or.inl ⟨previous, fields.prevouts⟩)

/-- Canonical ALL binds the BIP143 transaction and input amount, unless one
of its three actual component inputs forms a collision. The index is not
part of this recovered transaction projection. -/
theorem AllFieldsSame.transaction_or_collision {hash : Hash256} {left right : Context}
    (fields : AllFieldsSame hash left right) (leftValid : left.tx.Serializable)
    (rightValid : right.tx.Serializable) :
    (left.tx = right.tx ∧ left.amount = right.amount) ∨ ComponentCollision hash left.tx right.tx := by
  rcases fields.serializations_or_collision with ⟨previous, sequences, outputs⟩ | collision
  · have previousList : left.tx.inputs.map Input.previous = right.tx.inputs.map Input.previous :=
      outpoints_injective (by simpa only [prevoutBytes, List.flatMap_map, Function.comp_def] using previous)
    have sequenceList : left.tx.inputs.map Input.sequence = right.tx.inputs.map Input.sequence :=
      sequences_injective (by simpa only [sequenceBytes, List.flatMap_map, Function.comp_def] using sequences)
    have inputs := inputs_eq_of_projections left.tx.inputs right.tx.inputs previousList sequenceList
    have outputList := outputs_injective left.tx.outputs right.tx.outputs leftValid rightValid outputs
    refine Or.inl ⟨?_, fields.amount⟩
    calc left.tx = ⟨left.tx.version, left.tx.inputs, left.tx.outputs, left.tx.locktime⟩ := rfl
      _ = ⟨right.tx.version, right.tx.inputs, right.tx.outputs, right.tx.locktime⟩ := by
        rw [fields.version, inputs, outputList, fields.locktime]
      _ = right.tx := rfl
  · exact Or.inr collision

theorem context_eq_of_fields {left right : Context} (transaction : left.tx = right.tx)
    (index : left.inputIndex.val = right.inputIndex.val) (amount : left.amount = right.amount) :
    left = right := by
  cases left with
  | mk leftTx leftIndex leftAmount =>
    cases right with
    | mk rightTx rightIndex rightAmount =>
      cases transaction
      have indices : leftIndex = rightIndex := Fin.ext index
      cases indices
      cases amount
      rfl

theorem context_eq_or_collision {hash : Hash256} {left right : Context} {script script' : Bytes}
    (same : preimage hash left script 1 = preimage hash right script' 1)
    (leftValid : left.tx.Serializable) (rightValid : right.tx.Serializable)
    (sameIndex : left.inputIndex.val = right.inputIndex.val) :
    left = right ∨ ComponentCollision hash left.tx right.tx := by
  rcases (all_fields same).transaction_or_collision leftValid rightValid with ⟨transaction, amount⟩ | collision
  · exact Or.inl (context_eq_of_fields transaction sameIndex amount)
  · exact Or.inr collision

/-- Equality extends to every original hash-type byte and every common
scriptCode only after the index and serialization conditions are justified. -/
theorem all_preimages_or_collision {hash : Hash256} {left right : Context} {script script' : Bytes}
    (same : preimage hash left script 1 = preimage hash right script' 1)
    (leftValid : left.tx.Serializable) (rightValid : right.tx.Serializable)
    (sameIndex : left.inputIndex.val = right.inputIndex.val) :
    (∀ replacement hashType, preimage hash left replacement hashType =
      preimage hash right replacement hashType) ∨ ComponentCollision hash left.tx right.tx := by
  rcases context_eq_or_collision same leftValid rightValid sameIndex with contexts | collision
  · exact Or.inl (fun replacement hashType => congrArg (fun context => preimage hash context replacement hashType) contexts)
  · exact Or.inr collision

theorem all_gate_queries_or_collision {hash : Hash256} {left right : Context}
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) {leftGate rightGate : Fin 9}
    (same : canonicalGatePreimages hash left pool first pub leftGate =
      canonicalGatePreimages hash right pool first pub rightGate)
    (leftValid : left.tx.Serializable) (rightValid : right.tx.Serializable)
    (sameIndex : left.inputIndex.val = right.inputIndex.val) :
    (∀ gate hashType, actualGatePreimage hash left pool first pub gate hashType =
      actualGatePreimage hash right pool first pub gate hashType) ∨ ComponentCollision hash left.tx right.tx := by
  rcases all_preimages_or_collision same leftValid rightValid sameIndex with all | collision
  · exact Or.inl (fun gate hashType => all (actualGateContext pool first pub gate) hashType)
  · exact Or.inr collision

/-- A concrete ambiguity witness: distinct input positions refer to the same
outpoint. This is not silently excluded by the byte decoder. -/
def DuplicateInputs (tx : Sighash.Transaction) : Prop :=
  ∃ left right : Fin tx.inputs.length, left ≠ right ∧
    tx.inputs[left].previous = tx.inputs[right].previous

theorem index_eq_or_duplicate {left right : Context} (transaction : left.tx = right.tx)
    (previous : left.input.previous = right.input.previous) :
    left.inputIndex.val = right.inputIndex.val ∨ DuplicateInputs left.tx := by
  cases left with
  | mk leftTx leftIndex leftAmount =>
    cases right with
    | mk rightTx rightIndex rightAmount =>
      cases transaction
      change leftTx.inputs[leftIndex].previous = leftTx.inputs[rightIndex].previous at previous
      by_cases same : leftIndex = rightIndex
      · exact Or.inl (congrArg Fin.val same)
      · exact Or.inr ⟨leftIndex, rightIndex, same, previous⟩

/-- Without a supplied index equality, the missing condition is an explicit
duplicate-input branch, not an unproved uniqueness assumption. -/
theorem context_eq_or_collision_or_duplicate {hash : Hash256} {left right : Context} {script script' : Bytes}
    (same : preimage hash left script 1 = preimage hash right script' 1)
    (leftValid : left.tx.Serializable) (rightValid : right.tx.Serializable) :
    left = right ∨ ComponentCollision hash left.tx right.tx ∨ DuplicateInputs left.tx := by
  have fields := all_fields same
  rcases fields.transaction_or_collision leftValid rightValid with ⟨transaction, amount⟩ | collision
  · rcases index_eq_or_duplicate transaction fields.outpoint with index | duplicate
    · exact Or.inl (context_eq_of_fields transaction index amount)
    · exact Or.inr (Or.inr duplicate)
  · exact Or.inr (Or.inl collision)

theorem all_preimages_or_collision_of_no_duplicates {hash : Hash256} {left right : Context}
    {script script' : Bytes} (same : preimage hash left script 1 = preimage hash right script' 1)
    (leftValid : left.tx.Serializable) (rightValid : right.tx.Serializable)
    (unique : ¬ DuplicateInputs left.tx) :
    (∀ replacement hashType, preimage hash left replacement hashType =
      preimage hash right replacement hashType) ∨ ComponentCollision hash left.tx right.tx := by
  rcases context_eq_or_collision_or_duplicate same leftValid rightValid with contexts | collision | duplicate
  · exact Or.inl (fun replacement hashType => congrArg (fun context => preimage hash context replacement hashType) contexts)
  · exact Or.inr collision
  · exact (unique duplicate).elim

private def exampleTx : Sighash.Transaction :=
  ⟨2, [⟨⟨fun _ => 0, 0⟩, 1⟩, ⟨⟨fun _ => 0, 0⟩, 1⟩], [⟨1, []⟩, ⟨2, []⟩], 0⟩
private def exampleLeft : Context := ⟨exampleTx, ⟨0, by decide⟩, 1⟩
private def exampleRight : Context := ⟨exampleTx, ⟨1, by decide⟩, 1⟩
private def exampleHash : Hash256 := fun bytes _ => bytes.headD 0

/-- A fixed abstract hash and the same serializable transaction give equal
ALL bytes but different SINGLE bytes at repeated identical inputs. No compared
ALL component inputs differ, so there is no ComponentCollision to blame. -/
theorem duplicate_index_counterexample :
    ∃ hash : Hash256, ∃ left right : Context,
      left.tx.Serializable ∧ right.tx.Serializable ∧ left.tx = right.tx ∧
      left.inputIndex.val ≠ right.inputIndex.val ∧
      ¬ ComponentCollision hash left.tx right.tx ∧
      preimage hash left [] 1 = preimage hash right [] 1 ∧
      preimage hash left [] 3 ≠ preimage hash right [] 3 := by
  refine ⟨exampleHash, exampleLeft, exampleRight, ?_, ?_, rfl, by decide, ?_, rfl, ?_⟩
  · simp [exampleLeft, exampleTx, Sighash.Transaction.Serializable]
  · simp [exampleRight, exampleTx, Sighash.Transaction.Serializable]
  · simp [ComponentCollision, exampleLeft, exampleRight]
  · decide +kernel

end PQSBImprove.Sighash.ContextBinding
