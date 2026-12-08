/- The hash length-field domain follows from prepared transaction and script
size checks. No independent SHA message-length premise is needed for these inputs. -/
module
public import PQSBImprove.Hash.Algorithms
public import PQSBImprove.Transaction.Spend

@[expose] public section
namespace PQSBImprove.Hash
open Selection Sighash

theorem flatMap_length_mono {α : Type*} (values : List α) (left right : α → Bytes)
    (bounded : ∀ value ∈ values, (left value).length ≤ (right value).length) :
    (values.flatMap left).length ≤ (values.flatMap right).length := by
  induction values with
  | nil => simp
  | cons value values ih =>
    have head := bounded value (by simp)
    have tail := ih (fun next member => bounded next (by simp [member]))
    simp only [List.flatMap_cons, List.length_append]
    omega

theorem member_length_le_flatMap {α : Type*} {values : List α} {value : α}
    (encode : α → Bytes) (member : value ∈ values) :
    (encode value).length ≤ (values.flatMap encode).length := by
  induction values with
  | nil => simp at member
  | cons head tail ih =>
    simp only [List.mem_cons] at member
    simp only [List.flatMap_cons, List.length_append]
    rcases member with rfl | member
    · omega
    · have bound := ih member
      omega

theorem inputBytes_le_wire (tx : Transaction.RawTransaction) :
    (tx.inputs.flatMap Transaction.Input.bytes).length ≤ tx.bytes.length := by
  simp only [Transaction.RawTransaction.bytes, Transaction.RawTransaction.bodyBytes,
    Transaction.vectorBytes, List.length_append]
  omega

theorem outputBytes_le_wire (tx : Transaction.RawTransaction) :
    (tx.outputs.flatMap Sighash.Output.bytes).length ≤ tx.bytes.length := by
  simp only [Transaction.RawTransaction.bytes, Transaction.RawTransaction.bodyBytes,
    Transaction.vectorBytes, List.length_append]
  omega

theorem prevouts_le_wire (tx : Transaction.RawTransaction) :
    (tx.toSighash.inputs.flatMap fun input => input.previous.bytes).length ≤ tx.bytes.length := by
  change ((tx.inputs.map Transaction.Input.toSighash).flatMap _).length ≤ _
  rw [List.flatMap_map]
  apply le_trans (flatMap_length_mono tx.inputs _ Transaction.Input.bytes ?_) (inputBytes_le_wire tx)
  intro input _
  simp [Transaction.Input.toSighash, Transaction.Input.bytes]

theorem sequences_le_wire (tx : Transaction.RawTransaction) :
    (tx.toSighash.inputs.flatMap fun input => littleEndian 4 input.sequence.toNat).length ≤ tx.bytes.length := by
  change ((tx.inputs.map Transaction.Input.toSighash).flatMap _).length ≤ _
  rw [List.flatMap_map]
  apply le_trans (flatMap_length_mono tx.inputs _ Transaction.Input.bytes ?_) (inputBytes_le_wire tx)
  intro input _
  simp [Transaction.Input.toSighash, Transaction.Input.bytes]
  omega

theorem compactWidth_le (length : Nat) : compactWidth length ≤ 9 := by
  unfold compactWidth
  split <;> try omega
  split <;> try omega
  split <;> omega

theorem preimage_hash_domain (hash : Hash256) (context : Sighash.Context)
    (scriptCode : Bytes) (hashType : UInt8) (scriptBound : scriptCode.length ≤ 10000) :
    (preimage hash context scriptCode hashType).length < 2 ^ 61 := by
  rw [preimage_length]
  have width := compactWidth_le scriptCode.length
  norm_num
  omega

theorem script_hash_domain (bytes : Bytes) (bounded : bytes.length ≤ 10000) : bytes.length < 2 ^ 61 := by
  norm_num
  omega

theorem witness_hash_domain (bytes : Bytes) (bounded : bytes.length ≤ 520) : bytes.length < 2 ^ 61 := by
  norm_num
  omega

theorem digest_hash_domain (bytes : Bytes) : (SHA256.digestBytes bytes).length < 2 ^ 61 := by simp

theorem prepared_hash_domains {raw : Bytes} {index : Nat} {coins : Transaction.UtxoSet}
    (prepared : Transaction.Prepared raw index coins) :
    (prepared.context.tx.inputs.flatMap fun input => input.previous.bytes).length < 2 ^ 61 ∧
    (prepared.context.tx.inputs.flatMap fun input => littleEndian 4 input.sequence.toNat).length < 2 ^ 61 ∧
    (prepared.context.tx.outputs.flatMap Sighash.Output.bytes).length < 2 ^ 61 ∧
    (∀ output ∈ prepared.context.tx.outputs, output.bytes.length < 2 ^ 61) := by
  have wireBound : prepared.tx.bytes.length ≤ 4000000 := by
    rw [prepared.reconstructs]
    exact prepared.wireLimit
  have previous := (prevouts_le_wire prepared.tx).trans wireBound
  have sequences := (sequences_le_wire prepared.tx).trans wireBound
  have outputs := (outputBytes_le_wire prepared.tx).trans wireBound
  change _ < _ ∧ _ < _ ∧ (prepared.tx.outputs.flatMap Sighash.Output.bytes).length < _ ∧ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (prepared.tx.toSighash.inputs.flatMap fun input => input.previous.bytes).length < _
    exact previous.trans_lt (by decide)
  · change (prepared.tx.toSighash.inputs.flatMap fun input => littleEndian 4 input.sequence.toNat).length < _
    exact sequences.trans_lt (by decide)
  · exact outputs.trans_lt (by decide)
  · intro output member
    have bound := member_length_le_flatMap Sighash.Output.bytes member
    change output.bytes.length ≤ (prepared.tx.outputs.flatMap Sighash.Output.bytes).length at bound
    exact (bound.trans outputs).trans_lt (by decide)

theorem fixed_preimage_hash_domain (hash : Hash256) (context : Sighash.Context)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (hashType : UInt8)
    (pubBound : pub.length ≤ 75) :
    (preimage hash context (Segwit.fullBytes pool first pub) hashType).length < 2 ^ 61 :=
  preimage_hash_domain _ _ _ _ (Nat.le_of_lt (fullBytes_length_lt pool first pub pubBound))

theorem after_preimage_hash_domain (hash : Hash256) (context : Sighash.Context)
    (remaining : List Nat) (pub : Bytes) (hashType : UInt8)
    (count : remaining.length ≤ 8) (pubBound : pub.length ≤ 75) :
    (preimage hash context (Segwit.afterContext remaining (Segwit.encode (Segwit.finalCode pub))) hashType).length < 2 ^ 61 :=
  preimage_hash_domain _ _ _ _ (Nat.le_of_lt (afterContext_length_lt remaining pub count pubBound))

theorem final_preimage_hash_domain (hash : Hash256) (context : Sighash.Context)
    (first : Nat) (before pub : Bytes) (hashType : UInt8) (pubBound : pub.length ≤ 75) :
    (preimage hash context
      (Segwit.finalContext (Segwit.limits first) before (Segwit.encode (Segwit.finalCode pub))) hashType).length < 2 ^ 61 := by
  rw [Segwit.limits, finalContext_cons_eq]
  exact after_preimage_hash_domain hash context [] pub hashType (by simp) pubBound

end PQSBImprove.Hash
