/- Physical byte specialization of the inner digest selector. A selected
SINGLE output of exactly 32 bytes occurs inside the already prefix-known
all-outputs serialization. Its two actual raw SHA receipts therefore give
the prefix/beta/outside-flat selector, or one of the same-log bad events.
The component is never identified with an Outside32 flat cell. -/
import PQSBImprove.Security.InnerSelector
import PQSBImprove.Security.CausalByteHistory

namespace PQSBImprove.Security.ComponentSelector
open OracleComp OracleSpec Selection Sighash TypedHashChain ByteDoubleHash
open LazyDoubleHash LazyDoubleHashFlat ExternalPrefix CausalByteHistory

theorem relabel_unlabel {bound : Nat} (enough : 32 ≤ bound) (log : QueryLog (splitSpec bound)) :
    relabel enough (unlabel enough log) = log :=
  rename_inverse (queryEquiv bound enough).symm log

/-- A digest in the actual raw receipt closure supplies both physical
inner accesses, retaining their recorded intermediate and final answers. -/
theorem inner_receipts {bound : Nat} (enough : 32 ≤ bound) (log : QueryLog (byteSpec bound))
    (input value : Middle) (known : (List.ofFn input, value) ∈ ObservedCompletion.history enough log) :
    ∃ middle, (⟨Sum.inr input, middle⟩ : Sigma (splitSpec bound)) ∈ relabel enough log ∧
      (⟨Sum.inr middle, value⟩ : Sigma (splitSpec bound)) ∈ relabel enough log := by
  obtain ⟨address, middle, same, first, second⟩ := (ObservedCompletion.history_member_iff enough log _ _).mp known
  have addressEq : address = encoded enough input := bytes_injective bound same
  subst address
  refine ⟨middle, ?_, ?_⟩
  · have mapped : (⟨queryEquiv bound enough (encoded enough input), middle⟩ : Sigma (splitSpec bound)) ∈
        relabel enough log := List.mem_map.mpr ⟨⟨encoded enough input, middle⟩, first, rfl⟩
    have equal := congrArg (fun query => (⟨query, middle⟩ : Sigma (splitSpec bound)))
      (queryEquiv_encoded bound enough input)
    exact equal ▸ mapped
  · have mapped : (⟨queryEquiv bound enough (encoded enough middle), value⟩ : Sigma (splitSpec bound)) ∈
        relabel enough log := List.mem_map.mpr ⟨⟨encoded enough middle, value⟩, second, rfl⟩
    have equal := congrArg (fun query => (⟨query, value⟩ : Sigma (splitSpec bound)))
      (queryEquiv_encoded bound enough middle)
    exact equal ▸ mapped

/-- A prefix-known containing serialization gives an actual raw receipt
in that same split prefix, even when the serialization itself has length32. -/
theorem prefix_contains {bound : Nat} (enough : 32 ≤ bound) (before : QueryLog (splitSpec bound))
    (containing : Bytes) (known : ObservedContexts.Known
      (ObservedCompletion.history enough (unlabel enough before)) containing)
    (input : Middle) (embedded : (List.ofFn input).IsInfix containing) :
    ∃ query value, (⟨query, value⟩ : Sigma (splitSpec bound)) ∈ before ∧ contains enough query input := by
  obtain ⟨digest, known⟩ := known
  obtain ⟨address, middle, same, first, _⟩ :=
    (ObservedCompletion.history_member_iff enough _ containing digest).mp known
  have mapped : (⟨queryEquiv bound enough address, middle⟩ : Sigma (splitSpec bound)) ∈
      relabel enough (unlabel enough before) := List.mem_map.mpr ⟨⟨address, middle⟩, first, rfl⟩
  rw [relabel_unlabel] at mapped
  refine ⟨queryEquiv bound enough address, middle, mapped, ?_⟩
  simpa only [contains, inputBytes, Equiv.symm_apply_apply, same] using embedded

/-- All hypotheses concern this one supported execution, its exact prefix
and raw receipt closure. The bad events are the original byte-log events
whose probability bounds are already proved separately. -/
theorem byte_digest {bound : Nat} {Result : Type} (enough : 32 ≤ bound)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (client : OracleComp (splitSpec bound) Result)
    (result : (Result × QueryLog (splitSpec bound)) × Cache (Outside32 bound) Middle)
    (execution : result ∈ support (simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn flat))
      (program client.withQueryLog))) (good : result.2.failed = false)
    (valid : DeferredPrivateTables.Consistent alpha beta flat result.2)
    (raw : QueryLog (byteSpec bound)) (sameLog : result.1.2 = relabel enough raw)
    (noPrediction : ¬ PastInputPrediction.Prediction bytes raw)
    (noCollision : ¬ ObservedCompletion.RawCollision raw)
    (boundary : Cache (Outside32 bound) Middle) (before after : QueryLog (splitSpec bound))
    (left right : QueryLog (externalSpec (Outside32 bound) Middle))
    (head : Steps (empty (Outside32 bound) Middle) before left boundary)
    (tail : Steps boundary after right result.2) (sameRun : result.1.2 = before ++ after)
    (containing : Bytes) (visible : ObservedContexts.Known
      (ObservedCompletion.history enough (unlabel enough before)) containing)
    (input value : Middle) (embedded : (List.ofFn input).IsInfix containing)
    (known : (List.ofFn input, value) ∈ ObservedCompletion.history enough raw) :
    InnerSelector.digest beta flat before input = value := by
  obtain ⟨query, queryValue, present, inside⟩ := prefix_contains enough before containing visible input embedded
  obtain ⟨middle, first, second⟩ := inner_receipts enough raw input value known
  have absentPrediction : ¬ CausalAliases.Prediction (contains enough) result.1.2 := by
    rw [sameLog]
    exact fun event => noPrediction (prediction_unlabel enough raw event)
  have absentCollision : ¬ CausalAliases.Collision result.1.2 := by
    rw [sameLog]
    exact fun event => noCollision (collision_unlabel enough raw event)
  rw [← sameLog] at first second
  exact InnerSelector.observed_digest alpha beta flat client result execution good valid (contains enough)
    absentPrediction absentCollision boundary before after left right head tail sameRun query queryValue present
    input middle value inside first second

/-- The source SINGLE input is the selected serialized output itself.
Its containment in all outputs is proved from the actual selected index,
not supplied as an unrelated substring premise. -/
theorem single_digest {bound : Nat} {Result : Type} (enough : 32 ≤ bound)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (client : OracleComp (splitSpec bound) Result)
    (result : (Result × QueryLog (splitSpec bound)) × Cache (Outside32 bound) Middle)
    (execution : result ∈ support (simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn flat))
      (program client.withQueryLog))) (good : result.2.failed = false)
    (valid : DeferredPrivateTables.Consistent alpha beta flat result.2)
    (raw : QueryLog (byteSpec bound)) (sameLog : result.1.2 = relabel enough raw)
    (noPrediction : ¬ PastInputPrediction.Prediction bytes raw)
    (noCollision : ¬ ObservedCompletion.RawCollision raw)
    (boundary : Cache (Outside32 bound) Middle) (before after : QueryLog (splitSpec bound))
    (left right : QueryLog (externalSpec (Outside32 bound) Middle))
    (head : Steps (empty (Outside32 bound) Middle) before left boundary)
    (tail : Steps boundary after right result.2) (sameRun : result.1.2 = before ++ after)
    (context : Context) (covered : ObservedContexts.CoversAll
      (ObservedCompletion.history enough (unlabel enough before)) context)
    (output : Output) (selected : context.tx.outputs[context.inputIndex.val]? = some output)
    (input value : Middle) (length32 : output.bytes = List.ofFn input)
    (known : (output.bytes, value) ∈ ObservedCompletion.history enough raw) :
    InnerSelector.digest beta flat before input = value := by
  have visible := covered (ContextBinding.outputBytes context.tx) (by simp [ComponentDependencies.allInputs])
  have embedded := ComponentDependencies.selected_infix context output selected
  rw [length32] at embedded known
  exact byte_digest enough alpha beta flat client result execution good valid raw sameLog noPrediction noCollision
    boundary before after left right head tail sameRun (ContextBinding.outputBytes context.tx) visible
    input value embedded known

/-- The specialization to the actual independent-table execution derives
its consistency and old lazy support. The same returned raw log, selected
output and prefix are retained. -/
theorem table_single_digest {bound : Nat} {Result : Type} (enough : 32 ≤ bound)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (client : OracleComp (splitSpec bound) Result)
    (result : (Result × QueryLog (splitSpec bound)) × Cache (Outside32 bound) Middle)
    (returned : result = (simulateQ (DeferredPrivateTables.answer alpha beta flat) client.withQueryLog).run
      (empty (Outside32 bound) Middle)) (good : result.2.failed = false)
    (raw : QueryLog (byteSpec bound)) (sameLog : result.1.2 = relabel enough raw)
    (noPrediction : ¬ PastInputPrediction.Prediction bytes raw)
    (noCollision : ¬ ObservedCompletion.RawCollision raw)
    (boundary : Cache (Outside32 bound) Middle) (before after : QueryLog (splitSpec bound))
    (left right : QueryLog (externalSpec (Outside32 bound) Middle))
    (head : Steps (empty (Outside32 bound) Middle) before left boundary)
    (tail : Steps boundary after right result.2) (sameRun : result.1.2 = before ++ after)
    (context : Context) (covered : ObservedContexts.CoversAll
      (ObservedCompletion.history enough (unlabel enough before)) context)
    (output : Output) (selected : context.tx.outputs[context.inputIndex.val]? = some output)
    (input value : Middle) (length32 : output.bytes = List.ofFn input)
    (known : (output.bytes, value) ∈ ObservedCompletion.history enough raw) :
    InnerSelector.digest beta flat before input = value := by
  have facts := InnerSelector.table_facts alpha beta flat client
  change _ ∧ _ at facts
  rw [← returned] at facts
  exact single_digest enough alpha beta flat client result facts.1 good facts.2 raw sameLog noPrediction noCollision
    boundary before after left right head tail sameRun context covered output selected input value length32 known

end PQSBImprove.Security.ComponentSelector
