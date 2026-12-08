/- The actual raw-spend transcript reaches the same fixed-query event as the
finite probability theorem. Uniform-table probability is not transferred to
the concrete algorithm or an adaptive adversary by this deterministic result. -/
import PQSBImprove.Transaction.ReleasedSoundness
import PQSBImprove.Transaction.QueryBridge
import PQSBImprove.Generator.ArrangementCertificate
import PQSBImprove.Generator.ArrangementSearch

namespace PQSBImprove.Transaction
open Selection Segwit ECDSA Security.ChainAdapter

/-- Preserve the full raw-spend and honest-release conclusion while composing
additional properties of that same prepared transaction and execution trace. -/
def RawSpendResult (references : Fin 113 → ReferenceOpening) (first : Nat) (pub : Bytes)
    (raw : Bytes) (index : Nat) (coins : UtxoSet)
    (extra : Prepared raw index coins → Stack → WitnessTrace → Prop) : Prop :=
  ∃ prepared : Prepared raw index coins,
    prepare raw index coins = some prepared ∧
    prepared.output.script = p2wsh Hash.sha256
      (fullBytes (referencePool Hash.scriptHash references) first pub) ∧
    ((∃ (actual : Bytes) (stack : Stack), prepared.wire = stack.reverse ++ [actual] ∧
        actual.length ≤ 10000 ∧ prepared.input.scriptSig = [] ∧
        HashCollision Hash.sha256 (fullBytes (referencePool Hash.scriptHash references) first pub) actual) ∨
      ∃ witness : Stack, prepared.wire = witness.reverse ++
          [fullBytes (referencePool Hash.scriptHash references) first pub] ∧
        prepared.input.scriptSig = [] ∧ prepared.wire.length = 45 ∧
        (∀ item ∈ witness, item.length ≤ 520) ∧
        ∃ trace : WitnessTrace,
          trace.Valid (concreteEnvironment prepared.context) (referencePool Hash.scriptHash references)
            first pub witness ∧
          trace.BasePayload (referencePool Hash.scriptHash references) witness ∧
          ((trace.Authenticated (concreteEnvironment prepared.context) references first pub witness ∧
              trace.ReleasedPayload references witness ∧ extra prepared witness trace) ∨
            OpeningCollision Hash.scriptHash references trace.frames ∨ TagCollision references witness))

theorem RawSpendResult.map (references : Fin 113 → ReferenceOpening) (first : Nat) (pub : Bytes)
    (raw : Bytes) (index : Nat) (coins : UtxoSet)
    {before after : Prepared raw index coins → Stack → WitnessTrace → Prop}
    (result : RawSpendResult references first pub raw index coins before)
    (transform : ∀ prepared witness trace,
      trace.Valid (concreteEnvironment prepared.context) (referencePool Hash.scriptHash references)
        first pub witness →
      trace.Authenticated (concreteEnvironment prepared.context) references first pub witness →
      trace.ReleasedPayload references witness → before prepared witness trace → after prepared witness trace) :
    RawSpendResult references first pub raw index coins after := by
  obtain ⟨prepared, found, locking, cases⟩ := result
  refine ⟨prepared, found, locking, ?_⟩
  rcases cases with collision | sound
  · exact Or.inl collision
  · obtain ⟨witness, wire, empty, length, items, trace, valid, payload, cases⟩ := sound
    refine Or.inr ⟨witness, wire, empty, length, items, trace, valid, payload, ?_⟩
    rcases cases with ⟨authenticated, released, prior⟩ | collision
    · exact Or.inl ⟨authenticated, released, transform prepared witness trace valid authenticated released prior⟩
    · exact Or.inr collision

/-- Every honest prior transcript yields literal nonderivability or membership
of the concrete response table in the bounded event, with value exceptions. -/
def WitnessTrace.UpstreamQueryOutcome (trace : WitnessTrace) (context : Sighash.Context)
    (references : Fin 113 → ReferenceOpening) (first : Nat) (pub : Bytes) (witness : Stack) : Prop :=
  ∀ (t : Nat) (openings tags : Finset (Fin 113)) (transcript : Transcript t),
    PriorRequests references openings tags transcript →
      (¬ WitnessDerivable transcript trace.frames witness) ∨
        trace.QueryOutcome context references first pub witness openings tags

theorem WitnessTrace.upstream_query_outcome (trace : WitnessTrace) (context : Sighash.Context)
    (references : Fin 113 → ReferenceOpening) {first : Nat}
    (supported : first ∈ [55, 56, 57, 58]) (pub : Bytes) (witness : Stack)
    (upstream : trace.UpstreamOutcome context references first pub witness) :
    trace.UpstreamQueryOutcome context references first pub witness := by
  intro t openings tags transcript prior
  rcases upstream t openings tags transcript prior with nonderivable | known
  · exact Or.inl nonderivable
  · exact Or.inr (trace.knowledge_query_outcome context references supported pub witness openings tags known)

/-- The top acceptance theorem preserves P8's full result and identifies the
actual concrete digest table with the event in the ideal probability theorem. -/
theorem generated_spend_query_sound (references : Fin 113 → ReferenceOpening) {first : Nat}
    (supported : first ∈ [55, 56, 57, 58]) (pub : Bytes) (pubSize : pub.length ≤ 75)
    (raw : Bytes) (index : Nat) (coins : UtxoSet)
    (accepted : verifyGenerated (referencePool Hash.scriptHash references) first pub raw index coins = true) :
    RawSpendResult references first pub raw index coins
      (fun prepared witness trace =>
        trace.UpstreamQueryOutcome prepared.context references first pub witness) := by
  have prior : RawSpendResult references first pub raw index coins
      (fun prepared witness trace => trace.UpstreamOutcome prepared.context references first pub witness) :=
    generated_spend_released_sound references supported pub pubSize raw index coins accepted
  exact prior.map references first pub raw index coins
    (fun prepared witness trace _ _ _ outcome =>
      trace.upstream_query_outcome prepared.context references supported pub witness outcome)

/-- An executable release-side check, separate from the production Python cap. -/
def certifiedPayload (payload : Payload) : Bool :=
  Generator.ArrangementCertificate.check payload.openingIndices payload.tagIndices

theorem certifiedPayload_priorCount (payload : Payload) (first : Nat)
    (checked : certifiedPayload payload = true) :
    priorCount first payload.openingSet payload.tagSet = PQSB.arrNum 1 (gateLimit first) :=
  Generator.ArrangementCertificate.prior_count_eq_one (gateLimit first) checked

theorem certifiedPayload_query_bound (payload : Payload)
    (references : Fin 113 → ReferenceOpening) {first : Nat}
    (supported : first ∈ [55, 56, 57, 58]) (checked : certifiedPayload payload = true) :
    Security.FixedQueries.tableProbability
      (queryEvents references first payload.openingSet payload.tagSet) ≤
        (PQSB.arrNum 1 (gateLimit first) : ℚ) / (Encoding.scalarOrder : ℚ) ^ 9 +
          Curve.WordCounting.reductionBias := by
  simpa only [certifiedPayload_priorCount payload first checked] using
    queryEvents_probability_le references supported payload.openingSet payload.tagSet

/-- The production-shaped capped enumerator, rather than the alternate
exhaustive certificate checker. Source/runtime correspondence remains separate. -/
def sourcePayloadCap (payload : Payload) : Bool :=
  decide (Generator.ArrangementSearch.arrangements
    (List.ofFn payload.openingIndices) (List.ofFn payload.tagIndices) 1 ≤ 1)

theorem sourcePayloadCap_priorCount (payload : Payload) (first : Nat)
    (valid : PQSB.TagAccepts 113 payload.openingIndices payload.tagIndices)
    (checked : sourcePayloadCap payload = true) :
    priorCount first payload.openingSet payload.tagSet = PQSB.arrNum 1 (gateLimit first) := by
  have multiplicity := Generator.ArrangementSearch.released_count_eq_one
    payload.openingIndices payload.tagIndices valid (of_decide_eq_true checked)
  have eight := PQSB.card_gates_of_tagAccepts valid
  have subsets : (Finset.univ.image payload.openingIndices).powersetCard 8 =
      {Finset.univ.image payload.openingIndices} := by
    simpa only [eight] using Finset.powersetCard_self (Finset.univ.image payload.openingIndices)
  unfold priorCount Payload.openingSet Payload.tagSet
  rw [subsets, Finset.sum_singleton, Generator.ArrangementCertificate.count_union, multiplicity]

theorem sourcePayloadCap_query_bound (payload : Payload)
    (references : Fin 113 → ReferenceOpening) {first : Nat}
    (supported : first ∈ [55, 56, 57, 58])
    (valid : PQSB.TagAccepts 113 payload.openingIndices payload.tagIndices)
    (checked : sourcePayloadCap payload = true) :
    Security.FixedQueries.tableProbability
      (queryEvents references first payload.openingSet payload.tagSet) ≤
        (PQSB.arrNum 1 (gateLimit first) : ℚ) / (Encoding.scalarOrder : ℚ) ^ 9 +
          Curve.WordCounting.reductionBias := by
  simpa only [sourcePayloadCap_priorCount payload first valid checked] using
    queryEvents_probability_le references supported payload.openingSet payload.tagSet

end PQSBImprove.Transaction
