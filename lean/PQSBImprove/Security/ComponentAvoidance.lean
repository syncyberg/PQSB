/- Own-block component dependence exposes an actual raw prediction event.
The witness is a digest already present in the same finite raw receipt
closure, so no collision or self-embedding at an unqueried input is charged.
This applies to all three ALL serializations and the selected SINGLE output. -/
import PQSBImprove.Security.ComponentSelector

namespace PQSBImprove.Security.ComponentAvoidance
open OracleComp OracleSpec Selection Sighash TypedHashChain ByteDoubleHash
open LazyDoubleHash LazyDoubleHashFlat CausalByteHistory ComponentDependencies

/-- A recorded two-step digest embedded in its own raw input is a causal
two-edge cycle. This includes an exactly32-byte first input and repetitions. -/
theorem history_prediction {bound : Nat} (enough : 32 ≤ bound)
    (raw : QueryLog (byteSpec bound)) (cache : Cache (Outside32 bound) Middle)
    (cached : ∀ entry ∈ relabel enough raw, cache.raw entry.1 = some entry.2)
    (input : Bytes) (value : Middle) (known : (input, value) ∈ ObservedCompletion.history enough raw)
    (embedded : (List.ofFn value).IsInfix input) : PastInputPrediction.Prediction bytes raw := by
  obtain ⟨address, middle, sameInput, first, second⟩ :=
    (ObservedCompletion.history_member_iff enough raw input value).mp known
  have firstMapped : (⟨queryEquiv bound enough address, middle⟩ : Sigma (splitSpec bound)) ∈
      relabel enough raw := List.mem_map.mpr ⟨⟨address, middle⟩, first, rfl⟩
  have secondMapped : (⟨queryEquiv bound enough (encoded enough middle), value⟩ : Sigma (splitSpec bound)) ∈
      relabel enough raw := List.mem_map.mpr ⟨⟨encoded enough middle, value⟩, second, rfl⟩
  have sameEntry := congrArg (fun query => (⟨query, value⟩ : Sigma (splitSpec bound)))
    (queryEquiv_encoded bound enough middle)
  have secondInner : (⟨Sum.inr middle, value⟩ : Sigma (splitSpec bound)) ∈ relabel enough raw :=
    sameEntry ▸ secondMapped
  apply prediction_unlabel enough raw
  apply CausalAliases.cycle_two (contains enough) cache (relabel enough raw) cached
    (queryEquiv bound enough address) (.inr middle) middle value firstMapped secondInner
  · exact contains_inner enough middle
  · simpa only [contains, inputBytes, Equiv.symm_apply_apply, sameInput] using embedded

/-- The original good supported execution supplies the cache consistency
needed by the chronological cycle theorem. -/
theorem observed_prediction {bound : Nat} {Result : Type} (enough : 32 ≤ bound)
    (flat : Outside32 bound → Middle) (client : OracleComp (splitSpec bound) Result)
    (result : (Result × QueryLog (splitSpec bound)) × Cache (Outside32 bound) Middle)
    (execution : result ∈ support (simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn flat))
      (program client.withQueryLog))) (good : result.2.failed = false)
    (raw : QueryLog (byteSpec bound)) (sameLog : result.1.2 = relabel enough raw)
    (input : Bytes) (value : Middle) (known : (input, value) ∈ ObservedCompletion.history enough raw)
    (embedded : (List.ofFn value).IsInfix input) : PastInputPrediction.Prediction bytes raw := by
  have cached := CausalAliases.actual_cached flat client result execution good
  rw [sameLog] at cached
  exact history_prediction enough raw result.2 cached input value known embedded

/-- If any actual component serialization is a coordinate of its own ALL
block, one of the three actual ALL receipts predicts an earlier/current raw
input window. SINGLE uses allOutputs, not an unqueried selected-output hash. -/
theorem dependency_prediction {bound : Nat} {Result : Type} (enough : 32 ≤ bound)
    (flat : Outside32 bound → Middle) (client : OracleComp (splitSpec bound) Result)
    (result : (Result × QueryLog (splitSpec bound)) × Cache (Outside32 bound) Middle)
    (execution : result ∈ support (simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn flat))
      (program client.withQueryLog))) (good : result.2.failed = false)
    (raw : QueryLog (byteSpec bound)) (sameLog : result.1.2 = relabel enough raw)
    (hash : Hash256) (context : Context)
    (consistent : ObservedContexts.Consistent hash (ObservedCompletion.history enough raw))
    (covered : ObservedContexts.CoversAll (ObservedCompletion.history enough raw) context)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (dependency : OwnDependency hash context pool first pub) :
    PastInputPrediction.Prediction bytes raw := by
  obtain ⟨input, member, embedded, _⟩ := dependency_selfEmbedded hash context pool first pub dependency
  obtain ⟨value, known⟩ := covered input member
  have answer := consistent (input, value) known
  rw [SelfEmbedded, answer] at embedded
  exact observed_prediction enough flat client result execution good raw sameLog input value known embedded

theorem avoids {bound : Nat} {Result : Type} (enough : 32 ≤ bound)
    (flat : Outside32 bound → Middle) (client : OracleComp (splitSpec bound) Result)
    (result : (Result × QueryLog (splitSpec bound)) × Cache (Outside32 bound) Middle)
    (execution : result ∈ support (simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn flat))
      (program client.withQueryLog))) (good : result.2.failed = false)
    (raw : QueryLog (byteSpec bound)) (sameLog : result.1.2 = relabel enough raw)
    (hash : Hash256) (context : Context)
    (consistent : ObservedContexts.Consistent hash (ObservedCompletion.history enough raw))
    (covered : ObservedContexts.CoversAll (ObservedCompletion.history enough raw) context)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (noPrediction : ¬ PastInputPrediction.Prediction bytes raw) :
    Avoids context pool first pub (CanonicalFields.ofContext hash context) := by
  rw [avoids_own_iff]
  exact fun dependency => noPrediction (dependency_prediction enough flat client result execution good raw sameLog
    hash context consistent covered pool first pub dependency)

end PQSBImprove.Security.ComponentAvoidance
