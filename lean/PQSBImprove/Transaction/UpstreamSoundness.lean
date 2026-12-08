/- The source-generated raw-spend checker connected to the pinned upstream
hash-chain derivability relation. This is deterministic event decomposition,
not an instantiation of the random-oracle unforgeability experiment. -/
import PQSBImprove.Transaction.Generated
import PQSBImprove.Security.Payload

namespace PQSBImprove.Transaction
open Selection Segwit ECDSA Security.ChainAdapter
open OracleComp OracleSpec

/-- One payload contains the exact spending values and the same selected
occurrences. Verification and malleability do not depend on the key sampler. -/
def WitnessTrace.BasePayload (trace : WitnessTrace) (pool : Bytecode.CommitmentPool)
    (witness : Stack) : Prop :=
  ∃ payload : Payload, ∃ remaining : List (Fin 113),
    payload.Matches trace.frames witness ∧
    PQSB.tagPoolRunDepth (List.finRange 113) trace.depths =
      some (payload.openingIndices, payload.tagIndices, remaining) ∧
    ∀ secretSampler : ProbComp (Fin 113 → Bytes),
      (base secretSampler).verify oracle (fun i => List.ofFn (pool i)) payload.selections payload.values = true ∧
      ∀ transcript : Transcript 11,
        ((payload.selections, payload.values) ∈
          (base secretSampler).mall oracle (fun i => List.ofFn (pool i)) transcript ↔
          WitnessDerivable transcript trace.frames witness)

/-- Base validity follows directly from the actual checked hashes, before
reference authentication and its collision split. -/
theorem WitnessTrace.base_payload (trace : WitnessTrace) (context : Sighash.Context)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (witness : Stack)
    (valid : trace.Valid (concreteEnvironment context) pool first pub witness) :
    trace.BasePayload pool witness := by
  obtain ⟨_, _, _, _, _, _, _, run, _, openings, tags⟩ := valid
  obtain ⟨openingIndices, tagIndices, remaining, indexed, accepted, _, _, _, openingValues, tagValues, _⟩ :=
    indexed_tag_selection pool run
  let dummySampler : ProbComp (Fin 113 → Bytes) := pure (fun _ => [])
  obtain ⟨payload, sameOpenings, sameTags, corresponds, checked⟩ :=
    exists_verified_payload dummySampler (fun i => List.ofFn (pool i)) openingIndices tagIndices
      accepted openingValues tagValues openings tags
  refine ⟨payload, remaining, corresponds, ?_, ?_⟩
  · simpa only [sameOpenings, sameTags] using indexed
  · intro secretSampler
    have verified := (payload_verify_iff secretSampler (fun i => List.ofFn (pool i)) payload).mpr
      ((payload_verify_iff dummySampler (fun i => List.ofFn (pool i)) payload).mp checked)
    refine ⟨verified, ?_⟩
    intro transcript
    rw [payload_mall_iff secretSampler (fun i => List.ofFn (pool i)) payload corresponds transcript]
    simp only [verified, true_and]

/-- For any honest prior request transcript, either the actual values are not
derivable in the upstream relation or the precise prior-count/collision outcome
holds. No prior index-knowledge or hash injectivity hypothesis is imposed. -/
def WitnessTrace.UpstreamOutcome (trace : WitnessTrace) (context : Sighash.Context)
    (references : Fin 113 → ReferenceOpening) (first : Nat) (pub : Bytes) (witness : Stack) : Prop :=
  ∀ (t : Nat) (openings tags : Finset (Fin 113)) (transcript : Transcript t),
    PriorRequests references openings tags transcript →
      (¬ WitnessDerivable transcript trace.frames witness) ∨
        trace.KnowledgeOutcome context references first pub witness openings tags

theorem WitnessTrace.upstream_outcome (trace : WitnessTrace) (context : Sighash.Context)
    (references : Fin 113 → ReferenceOpening) {first : Nat}
    (supported : first ∈ [55, 56, 57, 58]) (pub : Bytes) (witness : Stack)
    (valid : trace.Valid (concreteEnvironment context) (referencePool Hash.scriptHash references)
      first pub witness)
    (authenticated : trace.Authenticated (concreteEnvironment context) references first pub witness) :
    trace.UpstreamOutcome context references first pub witness := by
  classical
  intro t openings tags transcript prior
  by_cases derived : WitnessDerivable transcript trace.frames witness
  · exact Or.inr (trace.knowledge_outcome context references supported pub witness valid authenticated
      openings tags (derived.known prior))
  · exact Or.inl derived

/-- One complete theorem for the source-shaped generator, raw bytes, concrete
hashes/curve, exact indexed transcript and literal upstream derivability cases.
The nonderivable branch still requires the base-scheme security reduction;
the counted branch still requires the actual oracle/signer probability model. -/
theorem generated_spend_chain_sound (references : Fin 113 → ReferenceOpening) {first : Nat}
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
                trace.UpstreamOutcome prepared.context references first pub witness) ∨
              OpeningCollision Hash.scriptHash references trace.frames ∨ TagCollision references witness)) := by
  have checked := generated_acceptance (referencePool Hash.scriptHash references)
    supported pub pubSize raw index coins accepted
  obtain ⟨prepared, found, locking, cases⟩ :=
    concrete_spend_counted references supported pub pubSize raw index coins checked
  refine ⟨prepared, found, locking, ?_⟩
  rcases cases with collision | sound
  · exact Or.inl collision
  · obtain ⟨witness, wire, empty, length, items, trace, valid, cases⟩ := sound
    refine Or.inr ⟨witness, wire, empty, length, items, trace, valid,
      trace.base_payload prepared.context (referencePool Hash.scriptHash references) first pub witness valid, ?_⟩
    rcases cases with ⟨authenticated, _⟩ | collision
    · exact Or.inl ⟨authenticated,
        trace.upstream_outcome prepared.context references supported pub witness valid authenticated⟩
    · exact Or.inr collision

end PQSBImprove.Transaction
