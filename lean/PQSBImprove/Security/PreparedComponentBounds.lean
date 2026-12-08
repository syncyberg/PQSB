/- The actual decoded wire record bounds every BIP143 component input.
Prevouts and sequences occupy fields of the serialized inputs; all outputs
are a literal wire segment, and a selected SINGLE output is a member of
that segment. The preparation theorem reconstructs the exact supplied bytes,
so the executable four-million-byte cap discharges the finite hash-domain
requirements without a caller-supplied component-size premise. -/
import PQSBImprove.Security.OraclePrimitives

namespace PQSBImprove.Security.PreparedComponentBounds
open Selection Sighash Transaction ContextBinding

theorem flatMap_length_mono {A : Type} (values : List A) (left right : A → Bytes)
    (bounded : ∀ value ∈ values, (left value).length ≤ (right value).length) :
    (values.flatMap left).length ≤ (values.flatMap right).length := by
  induction values with
  | nil => simp
  | cons value rest ih =>
    have head := bounded value (by simp)
    have tail := ih (fun value member => bounded value (by simp [member]))
    simpa only [List.flatMap_cons, List.length_append] using Nat.add_le_add head tail

theorem member_length {A : Type} (values : List A) (encode : A → Bytes) (value : A)
    (member : value ∈ values) : (encode value).length ≤ (values.flatMap encode).length := by
  induction values with
  | nil => simp at member
  | cons head rest ih =>
    rcases List.mem_cons.mp member with rfl | member
    · simp only [List.flatMap_cons, List.length_append]
      omega
    · have tail := ih member
      simp only [List.flatMap_cons, List.length_append]
      omega

theorem input_segment (tx : RawTransaction) :
    (tx.inputs.flatMap Transaction.Input.bytes).length ≤ tx.bytes.length := by
  simp only [RawTransaction.bytes, RawTransaction.bodyBytes, vectorBytes, List.length_append]
  omega

theorem output_segment (tx : RawTransaction) :
    (tx.outputs.flatMap Sighash.Output.bytes).length ≤ tx.bytes.length := by
  simp only [RawTransaction.bytes, RawTransaction.bodyBytes, vectorBytes, List.length_append]
  omega

theorem prevouts_length (tx : RawTransaction) : (prevoutBytes tx.toSighash).length ≤ tx.bytes.length := by
  apply le_trans (b := (tx.inputs.flatMap Transaction.Input.bytes).length) _ (input_segment tx)
  simp only [prevoutBytes, RawTransaction.toSighash, List.flatMap_map]
  apply flatMap_length_mono
  intro input _
  simp only [Transaction.Input.toSighash, Transaction.Input.bytes, List.length_append]
  omega

theorem sequences_length (tx : RawTransaction) : (sequenceBytes tx.toSighash).length ≤ tx.bytes.length := by
  apply le_trans (b := (tx.inputs.flatMap Transaction.Input.bytes).length) _ (input_segment tx)
  simp only [sequenceBytes, RawTransaction.toSighash, List.flatMap_map]
  apply flatMap_length_mono
  intro input _
  simp only [Transaction.Input.toSighash, Transaction.Input.bytes, List.length_append]
  omega

theorem outputs_length (tx : RawTransaction) : (outputBytes tx.toSighash).length ≤ tx.bytes.length :=
  output_segment tx

theorem selected_length (tx : RawTransaction) (index : Nat) (output : Sighash.Output)
    (selected : tx.toSighash.outputs[index]? = some output) : output.bytes.length ≤ tx.bytes.length :=
  (member_length tx.outputs Sighash.Output.bytes output (List.mem_of_getElem? selected)).trans (output_segment tx)

theorem all_length (tx : RawTransaction) (input : Bytes)
    (member : input ∈ ComponentDependencies.allInputs tx.toSighash) : input.length ≤ tx.bytes.length := by
  simp only [ComponentDependencies.allInputs, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact prevouts_length tx
  · exact sequences_length tx
  · exact outputs_length tx

theorem context_length (tx : RawTransaction) (context : Context) (same : context.tx = tx.toSighash)
    (input : Bytes) (member : input ∈ ComponentDependencies.inputs context) : input.length ≤ tx.bytes.length := by
  simp only [ComponentDependencies.inputs, List.mem_append] at member
  rcases member with all | selected
  · rw [same] at all
    exact all_length tx input all
  · unfold ComponentDependencies.singleInput at selected
    cases chosen : context.tx.outputs[context.inputIndex.val]? with
    | none => simp [chosen] at selected
    | some output =>
      have exactInput : input = output.bytes := by simpa [chosen] using selected
      subst input
      apply selected_length tx context.inputIndex.val output
      simpa only [same] using chosen

/-- This uses the parser's exact reconstruction theorem, not a separate
claim that the supplied raw bytes describe the selected transaction. -/
theorem prepared_length {raw : Bytes} {index : Nat} {coins : UtxoSet}
    (prepared : Prepared raw index coins) (input : Bytes)
    (member : input ∈ ComponentDependencies.inputs prepared.context) : input.length ≤ raw.length := by
  rw [← prepared.reconstructs]
  exact context_length prepared.tx prepared.context rfl input member

theorem componentFits {bound : Nat} (enough : 4000000 ≤ bound)
    {raw : Bytes} {index : Nat} {coins : UtxoSet} (prepared : Prepared raw index coins) :
    OraclePrimitives.ComponentFits (bound := bound) prepared.context := by
  intro input member
  exact (prepared_length prepared input member).trans (prepared.wireLimit.trans enough)

theorem fullComponentFits {bound : Nat} (enough : 4000000 ≤ bound)
    {raw : Bytes} {index : Nat} {coins : UtxoSet} (prepared : Prepared raw index coins) :
    FullChallengeProgram.ComponentFits bound prepared.context := by
  have fits := componentFits enough prepared
  constructor
  · exact fits _ (ComponentDependencies.all_mem_inputs prepared.context (by simp [ComponentDependencies.allInputs, prevoutBytes]))
  · exact fits _ (ComponentDependencies.all_mem_inputs prepared.context (by simp [ComponentDependencies.allInputs, sequenceBytes]))
  · exact fits _ (ComponentDependencies.all_mem_inputs prepared.context (by simp [ComponentDependencies.allInputs, outputBytes]))

end PQSBImprove.Security.PreparedComponentBounds
