/- Raw generated-spend acceptance yields an honest released request transcript
on the authenticated branch. One actual payload carries byte correspondence,
upstream validity, malleability and release facts. All collision cases remain. -/
import PQSBImprove.Transaction.UpstreamSoundness
import PQSBImprove.Security.Release

namespace PQSBImprove.Transaction
open Selection Segwit ECDSA Security.ChainAdapter
open OracleComp OracleSpec

/-- The deterministic indexed pool run identifies the authentication indices
with the indices of any actual payload extracted from that same trace. -/
theorem WitnessTrace.payload_origins (trace : WitnessTrace)
    (environment : Environment Curve.Point) (references : Fin 113 → ReferenceOpening)
    (first : Nat) (pub : Bytes) (witness : Stack) (payload : Payload) (remaining : List (Fin 113))
    (indexed : PQSB.tagPoolRunDepth (List.finRange 113) trace.depths =
      some (payload.openingIndices, payload.tagIndices, remaining))
    (authenticated : trace.Authenticated environment references first pub witness) :
    PQSB.TagAccepts 113 payload.openingIndices payload.tagIndices ∧
      OpeningReferencesAt references trace.frames payload.openingIndices ∧
      TagReferencesAt references witness payload.tagIndices := by
  obtain ⟨openingIndices, tagIndices, authenticatedRest, authenticatedRun,
    accepted, openingOrigins, tagOrigins, _⟩ := authenticated
  have same := Option.some.inj (indexed.symm.trans authenticatedRun)
  have openingEq : payload.openingIndices = openingIndices := congrArg Prod.fst same
  have tagEq : payload.tagIndices = tagIndices := congrArg (fun result => result.2.1) same
  subst openingIndices
  subst tagIndices
  exact ⟨accepted, openingOrigins, tagOrigins⟩

/-- All release properties belong to one payload containing the original
spending values and the same selected occurrences. The sampler is arbitrary. -/
def WitnessTrace.ReleasedPayload (trace : WitnessTrace)
    (references : Fin 113 → ReferenceOpening) (witness : Stack) : Prop :=
  ∃ payload : Payload, ∃ remaining : List (Fin 113),
    payload.Matches trace.frames witness ∧
    PQSB.tagPoolRunDepth (List.finRange 113) trace.depths =
      some (payload.openingIndices, payload.tagIndices, remaining) ∧
    PQSB.TagAccepts 113 payload.openingIndices payload.tagIndices ∧
    OpeningReferencesAt references trace.frames payload.openingIndices ∧
    TagReferencesAt references witness payload.tagIndices ∧
    payload = referencePayload references payload.openingIndices payload.tagIndices ∧
    PriorRequests references payload.openingSet payload.tagSet payload.release ∧
    payload.openingSet.card = 8 ∧ payload.tagSet.card = 3 ∧
    Disjoint payload.openingSet payload.tagSet ∧ (payload.openingSet ∪ payload.tagSet).card = 11 ∧
    ∀ secretSampler : ProbComp (Fin 113 → Bytes),
      (base secretSampler).verify oracle
        (fun i => List.ofFn (referencePool Hash.scriptHash references i))
        payload.selections payload.values = true ∧
      ∀ transcript : Transcript 11,
        ((payload.selections, payload.values) ∈
          (base secretSampler).mall oracle
            (fun i => List.ofFn (referencePool Hash.scriptHash references i)) transcript ↔
          WitnessDerivable transcript trace.frames witness)

/-- Strengthen the already verified actual payload. Authentication is transferred
through equality of the indexed selection results, not by choosing unrelated indices. -/
theorem WitnessTrace.released_payload (trace : WitnessTrace)
    (environment : Environment Curve.Point) (references : Fin 113 → ReferenceOpening)
    (first : Nat) (pub : Bytes) (witness : Stack)
    (actualPayload : trace.BasePayload (referencePool Hash.scriptHash references) witness)
    (authenticated : trace.Authenticated environment references first pub witness) :
    trace.ReleasedPayload references witness := by
  obtain ⟨payload, remaining, corresponds, indexed, verified⟩ := actualPayload
  obtain ⟨accepted, openingOrigins, tagOrigins⟩ :=
    trace.payload_origins environment references first pub witness payload remaining indexed authenticated
  have same := payload.eq_reference_of_authenticated references corresponds openingOrigins tagOrigins
  obtain ⟨prior, openingCount, tagCount, disjoint, usedCount⟩ :=
    payload.authenticated_release references accepted corresponds openingOrigins tagOrigins
  exact ⟨payload, remaining, corresponds, indexed, accepted, openingOrigins, tagOrigins,
    same, prior, openingCount, tagCount, disjoint, usedCount, verified⟩

/-- The source-generated raw-spend theorem retains the P2WSH SHA256,
opening HASH160 and tag RIPEMD160 collision branches. On the authenticated
branch, the same actual payload yields an honest 8/3 release and the literal
upstream verification/Mall equivalence. No sampling or search claim is made. -/
theorem generated_spend_released_sound (references : Fin 113 → ReferenceOpening) {first : Nat}
    (supported : first ∈ [55, 56, 57, 58]) (pub : Bytes) (pubSize : pub.length ≤ 75)
    (raw : Bytes) (index : Nat) (coins : UtxoSet)
    (accepted : verifyGenerated (referencePool Hash.scriptHash references) first pub raw index coins = true) :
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
                trace.ReleasedPayload references witness ∧
                trace.UpstreamOutcome prepared.context references first pub witness) ∨
              OpeningCollision Hash.scriptHash references trace.frames ∨ TagCollision references witness)) := by
  obtain ⟨prepared, found, locking, cases⟩ :=
    generated_spend_chain_sound references supported pub pubSize raw index coins accepted
  refine ⟨prepared, found, locking, ?_⟩
  rcases cases with collision | sound
  · exact Or.inl collision
  · obtain ⟨witness, wire, empty, length, items, trace, valid, actualPayload, cases⟩ := sound
    refine Or.inr ⟨witness, wire, empty, length, items, trace, valid, actualPayload, ?_⟩
    rcases cases with ⟨authenticated, outcome⟩ | collision
    · exact Or.inl ⟨authenticated,
        trace.released_payload (concreteEnvironment prepared.context) references first pub witness
          actualPayload authenticated, outcome⟩
    · exact Or.inr collision

end PQSBImprove.Transaction
