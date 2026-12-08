/- The actual accepted witness reaches the finite curve-counting event
using representatives determined by its raw SHA query prefix. Both collision
inputs and every prediction witness belong to the same completed execution.
The selected input index remains explicit; this deterministic theorem does
not supply the adaptive block probability reduction. -/
import PQSBImprove.Security.CausalCanonical

set_option maxRecDepth 4096

namespace PQSBImprove.Security.CausalTrace
open Selection Segwit Encoding ECDSA Sighash CanonicalFields
open Transaction OracleDisclosure FixedQueries Curve.DigestSampling
open WitnessLocality OracleComp OracleSpec TypedHashChain ByteDoubleHash
open CausalByteHistory
open Introspection.Malleable

attribute [local irreducible] PQSB.pairsD Curve.affineFiber Curve.reducedFiber Curve.curveData
  PQSB.tagArrangementCount PQSB.arrNum PQSB.IsTagArrangement PQSB.RelaxedAccepts
  successes queryEvents

section Completion
variable {bound : Nat} {Result : Type} (enough : 32 ≤ bound)
    (client : OracleComp (byteSpec bound) Result) (requested : Result → List (Input bound))
    (source : Input bound → Middle) (algorithms : OracleSoundness.Algorithms)
    (sameSource : ∀ input, source input = algorithms.sha256 (bytes input))
    (context : Sighash.Context) (valid : context.tx.Serializable)
    (references : Fin 113 → ReferenceOpening) {first : Nat}
    (supported : first ∈ [55, 56, 57, 58]) (pub : Bytes)
    (canonicalGate : Fin 9)
    (bounded : ∀ query, (queryBytes algorithms.hash256 context
      (referencePool algorithms.scriptHash references) first pub query).length ≤ bound)
    (canonicalIncluded : (FlatAgreement.actualInput algorithms context references first pub
      (canonicalGate, 1) (bounded (canonicalGate, 1))).val ∈
        requested (evalWithAnswerFn (QueryImpl.ofFn source) client))
    (componentBounded : ∀ input ∈ ComponentDependencies.allInputs context.tx, input.length ≤ bound)
    (componentsIncluded : ∀ input (member : input ∈ ComponentDependencies.allInputs context.tx),
      ofBytes input (componentBounded input member) ∈
        requested (evalWithAnswerFn (QueryImpl.ofFn source) client))

include sameSource valid canonicalIncluded componentsIncluded in
/-- The same actual canonical coordinate supplies the strict prefix.
Every component needed to reconstruct the context is proved to occur there
unless the raw prediction event occurred. Fixed-index reconstruction removes
the duplicate-outpoint branch without asserting index-choice independence. -/
theorem completed_counted (openings tags : Finset (Fin 113)) (target : Bytes → Word)
    (counted : (fun request : Query => target (queryBytes algorithms.hash256 context
      (referencePool algorithms.scriptHash references) first pub request)) ∈
        successes (queryEvents references first openings tags)) :
    ∃ before : QueryLog (splitSpec bound),
      CausalAliases.FirstReceipt
        (relabel enough (tableQueryLog (shaComplete enough requested client) source))
        (queryEquiv bound enough (FlatAgreement.actualInput algorithms context references first pub
          (canonicalGate, 1) (bounded (canonicalGate, 1))).val)
        (source (FlatAgreement.actualInput algorithms context references first pub
          (canonicalGate, 1) (bounded (canonicalGate, 1))).val) before ∧
      (ObservedCanonical.Hit (ObservedCompletion.history enough (unlabel enough before)) algorithms
          (fun other => other.inputIndex.val = context.inputIndex.val) context
          references supported pub openings tags target ∨
        PastInputPrediction.Prediction bytes (tableQueryLog (shaComplete enough requested client) source) ∨
        ObservedCompletion.RawCollision (tableQueryLog (shaComplete enough requested client) source)) := by
  classical
  let canonical := (FlatAgreement.actualInput algorithms context references first pub
    (canonicalGate, 1) (bounded (canonicalGate, 1))).val
  let completed := shaComplete enough requested client
  let log := tableQueryLog completed source
  have canonicalReceipt := (ComponentCompletion.completed_receipts enough requested client source
    canonical canonicalIncluded).1
  obtain ⟨before, firstReceipt⟩ := first_relabel enough log source
    (ObservedCompletion.raw_receipts completed source) canonical (source canonical) canonicalReceipt
  refine ⟨before, firstReceipt, ?_⟩
  by_cases predicted : PastInputPrediction.Prediction bytes log
  · exact Or.inr (Or.inl predicted)
  · have covered := completed_all_fields_before enough requested client source algorithms sameSource
      context (actualGateContext (referencePool algorithms.scriptHash references) first pub canonicalGate)
      canonical rfl (source canonical) before firstReceipt componentBounded componentsIncluded predicted
    have consistent := before_consistent enough completed source algorithms sameSource _ _ before firstReceipt
    rcases ObservedCanonical.counted_or_collision_at_index
      (ObservedCompletion.history enough (unlabel enough before)) algorithms
      (fun other => other.inputIndex.val = context.inputIndex.val) context.inputIndex.val
      (fun _ selected => selected) context consistent covered valid rfl
      references supported pub openings tags target counted with hit | collision
    · exact Or.inl hit
    · exact Or.inr (Or.inr (CausalCanonical.raw_collision_mono
        (before_prefix enough log _ _ before firstReceipt).subset
        (ObservedCompletion.history_collision enough _ collision)))


include sameSource valid componentsIncluded in

/-- The original authenticated payload and the full prior release record
are retained. The 25 digest agreements are derived from the same successful
flat simulation, and its actual canonical query supplies the selecting prefix.
No acceptance-to-counting or unqueried representative interface is assumed. -/
theorem indexed_completed
    (table : Outside32 bound → Middle)
    (cache : LazyDoubleHash.Cache (Outside32 bound) Middle)
    (execution : ((evalWithAnswerFn (QueryImpl.ofFn source) client,
        FlatAgreement.byteReceipts enough (shaComplete enough requested client) source), cache) ∈
      support (simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn table))
        (LazyDoubleHashFlat.program (compile bound enough (shaComplete enough requested client)).withQueryLog)))
    (good : cache.failed = false) (trace : WitnessTrace) (witness : Stack)
    (outcome : LocalOutcome algorithms trace context references first pub witness)
    (included : ∀ query ∈ WitnessLocality.queries (traceTypes trace),
      (FlatAgreement.actualInput algorithms context references first pub query (bounded query)).val ∈
        requested (evalWithAnswerFn (QueryImpl.ofFn source) client)) :
    ∃ payload : OracleDisclosure.Payload, ∃ remaining : List (Fin 113),
      payload.Matches trace witness ∧
      PQSB.tagPoolRunDepth (List.finRange 113) trace.depths =
        some (payload.openingIndices, payload.tagIndices, remaining) ∧
      PQSB.TagAccepts 113 payload.openingIndices payload.tagIndices ∧
      ∀ (count : Nat) (openings tags : Finset (Fin 113))
        (transcript : Introspection.Malleable.Requests (HashChain.Sel 113 1) (HashChain.Val Item Item) count),
        DerivableIndices.PriorRequests (tables algorithms) (secrets references) openings tags transcript →
        (¬ payload.Derivable algorithms transcript) ∨
          (¬ Function.Injective (HashChain.commit (liftTable (tables algorithms)) (secrets references))) ∨
          ∃ before : QueryLog (splitSpec bound),
      CausalAliases.FirstReceipt
        (relabel enough (tableQueryLog (shaComplete enough requested client) source))
        (queryEquiv bound enough (FlatAgreement.actualInput algorithms context references first pub
          (canonicalGate, 1) (bounded (canonicalGate, 1))).val)
        (source (FlatAgreement.actualInput algorithms context references first pub
          (canonicalGate, 1) (bounded (canonicalGate, 1))).val) before ∧
      (ObservedCanonical.Hit (ObservedCompletion.history enough (unlabel enough before)) algorithms
          (fun other => other.inputIndex.val = context.inputIndex.val) context
          references supported pub openings tags (FlatAgreement.flatWord table) ∨
        PastInputPrediction.Prediction bytes (tableQueryLog (shaComplete enough requested client) source) ∨
        ObservedCompletion.RawCollision (tableQueryLog (shaComplete enough requested client) source)) := by
  obtain ⟨payload, remaining, corresponds, indexed, accepted, priorOutcome⟩ := outcome
  refine ⟨payload, remaining, corresponds, indexed, accepted, ?_⟩
  intro count openings tags transcript prior
  rcases priorOutcome count openings tags transcript prior with nonderivable | collision | counted
  · exact Or.inl nonderivable
  · exact Or.inr (Or.inl collision)
  · apply Or.inr
    apply Or.inr
    have same := FlatAgreement.completed_byte_agreement enough client requested source table cache
      execution good algorithms sameSource context references first pub trace bounded included
    exact completed_counted enough client requested source algorithms sameSource context valid
      references supported pub canonicalGate bounded
      (included (canonicalGate, 1) (WitnessLocality.canonical_mem (traceTypes trace) canonicalGate))
      componentBounded componentsIncluded openings tags (FlatAgreement.flatWord table)
      (counted _ (bytes_agree algorithms context references first pub trace (FlatAgreement.flatWord table) same))

end Completion
end PQSBImprove.Security.CausalTrace
