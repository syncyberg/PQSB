/- Probability of the actual supported component-self-embedding event.
Its witnesses retain the original full result, actual raw receipts,
algorithm interpretation, transaction context, and good final cache.
The event-to-queried-cell implication is proved through ComponentExposure;
it is not supplied as a security premise.

The experiment samples one independent flat table, then runs the same
private-coin external simulator with at most Q+56 flat queries. No concrete
SHA uniformity or arbitrary 32-byte component flattening is claimed. -/
import PQSBImprove.Security.ComponentExposure
import PQSBImprove.Security.PrivateQueryBound

namespace PQSBImprove.Security.ComponentProbability
open Selection Transaction TypedHashChain ByteDoubleHash WitnessLocality FlatAgreement
open OracleComp OracleSpec LazyDoubleHashFlat Sighash.ComponentDependencies
open Introspection.Malleable.CommitReveal
open scoped ENNReal

abbrev Record (bound : Nat) (Result : Type) :=
  (Result × QueryLog (splitSpec bound)) × LazyDoubleHash.Cache (Outside32 bound) Middle

/-- This is a same-result component event, not an existential unqueried
input. All three actual ALL serialization requests must occur in the
original result's completion list. The source interpretation is constrained
by both the original return value and its complete raw receipt log. -/
def Event {bound : Nat} {Result : Type} (enough : 32 ≤ bound)
    (client : OracleComp (byteSpec bound) Result) (requested : Result → List (Input bound))
    (record : Record bound Result) : Prop :=
  ∃ (source : Input bound → Middle) (algorithms : OracleSoundness.Algorithms) (context : Sighash.Context)
    (bounded : ∀ input ∈ allInputs context.tx, input.length ≤ bound),
    record.1 = (evalWithAnswerFn (QueryImpl.ofFn source) client,
      byteReceipts enough (shaComplete enough requested client) source) ∧
    record.2.failed = false ∧
    (∀ input, source input = algorithms.sha256 (bytes input)) ∧
    (∀ input (member : input ∈ allInputs context.tx), ofBytes input (bounded input member) ∈
      requested (evalWithAnswerFn (QueryImpl.ofFn source) client)) ∧
    Sighash.StableAlternatives.SelfEmbedding algorithms.hash256 context

/-- Every supported event witness exposes an actual flat query in this
same execution and at the same ≥157-byte component input. -/
theorem event_queried {bound : Nat} {Result : Type} (enough : 32 ≤ bound)
    (client : OracleComp (byteSpec bound) Result) (requested : Result → List (Input bound))
    (table : Outside32 bound → Middle)
    (result : Record bound Result × QueryLog (externalSpec (Outside32 bound) Middle))
    (execution : result ∈ support (simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn table))
      (ComponentExposure.program enough client requested)))
    (event : Event enough client requested result.1) :
    ∃ input, FlatQueryLog.Queried input result.2 ∧
      SelfEmbedding.Embedded (fun outer : Outside32 bound => bytes outer.val) input table := by
  obtain ⟨source, algorithms, context, bounded, observed, good, sameSource, included, bad⟩ := event
  rcases result with ⟨⟨observations, cache⟩, log⟩
  dsimp only at observed good
  subst observations
  obtain ⟨input, _, _, queried, embedded, _⟩ := ComponentExposure.selfEmbedding_queried
    enough client requested source table cache log execution good algorithms sameSource context bounded included bad
  exact ⟨input, queried, embedded⟩

/-- The actual full logged result is preserved in the probability space.
Private uniform draws are included, while only real flat queries enter the
proved Q+56 charge. The initialization cache remains the existing empty one. -/
theorem logged_event_le {bound : Nat} {Result : Type} (enough : 32 ≤ bound)
    (client : OracleComp (byteSpec bound) Result) (requested : Result → List (Input bound))
    (queries : Nat) (bounded : IsTotalQueryBound client queries)
    (length : ∀ result, (requested result).length ≤ 28) :
    Pr{let table ← $ᵗ (Outside32 bound → Middle)
       let result ← simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn table))
         (ComponentExposure.program enough client requested)}[
      Event enough client requested result.1] ≤ (queries + 56) * SelfEmbedding.charge bound := by
  have queried := PrivateQueryBound.outside_queried_bound
    (LazyDoubleHashFlat.program (compile bound enough (shaComplete enough requested client)).withQueryLog)
    (queries + 56) (ComponentCompletion.flat_budget enough requested client queries bounded length)
  simp only [Nat.cast_add, Nat.cast_ofNat] at queried
  apply le_trans ?_ queried
  refine Introspection.Malleable.CommitReveal.prEvent_bind_mono _ _ _ fun table _ => ?_
  exact prEvent_mono_of_support _ _ _ fun result supported event =>
    event_queried enough client requested table result supported event

/-- Erasing only the external log preserves the exact original return,
raw receipts and cache event law. Instrumentation is therefore not a
restriction on the actual completed execution. -/
theorem event_law {bound : Nat} {Result : Type} (enough : 32 ≤ bound)
    (client : OracleComp (byteSpec bound) Result) (requested : Result → List (Input bound))
    (table : Outside32 bound → Middle) :
    Pr{let result ← (simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn table))
      (LazyDoubleHashFlat.program (compile bound enough (shaComplete enough requested client)).withQueryLog))}[
        Event enough client requested result] =
      Pr{let result ← (simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn table))
        (ComponentExposure.program enough client requested))}[Event enough client requested result.1] := by
  rw [← ComponentExposure.forget_external_log enough client requested, simulateQ_map, prEvent_map]

/-- The component-self-embedding event for the original completed result
has the explicit queried-window bound. Source/Algorithms/context witnesses
may depend on the result; their actual receipt linkage is proved above. -/
theorem event_le {bound : Nat} {Result : Type} (enough : 32 ≤ bound)
    (client : OracleComp (byteSpec bound) Result) (requested : Result → List (Input bound))
    (queries : Nat) (bounded : IsTotalQueryBound client queries)
    (length : ∀ result, (requested result).length ≤ 28) :
    Pr{let table ← $ᵗ (Outside32 bound → Middle)
       let result ← simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn table))
         (LazyDoubleHashFlat.program (compile bound enough (shaComplete enough requested client)).withQueryLog)}[
      Event enough client requested result] ≤ (queries + 56) * SelfEmbedding.charge bound := by
  have equal := prEvent_bind_congr' ($ᵗ (Outside32 bound → Middle))
    (fun table => do
      let result ← simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn table))
        (LazyDoubleHashFlat.program (compile bound enough (shaComplete enough requested client)).withQueryLog)
      pure (Event enough client requested result))
    (fun table => do
      let result ← simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn table))
        (ComponentExposure.program enough client requested)
      pure (Event enough client requested result.1))
    (fun table => by
      simpa only [bind_pure_comp, prEvent_map, Function.comp_def, id_eq] using
        event_law enough client requested table)
  simp only [bind_pure_comp] at equal
  exact equal.le.trans (logged_event_le enough client requested queries bounded length)

end PQSBImprove.Security.ComponentProbability
