/- Value-based prior knowledge at the same raw-spend trace, with explicit
duplicate-secret/hash-collision cases and a separate finite sampling bound. -/
module
public import PQSBImprove.Transaction.CountingSoundness
public import PQSBImprove.Segwit.Knowledge
public import PQSBImprove.Curve.WordCounting

@[expose] public section
namespace PQSBImprove.Transaction
open Selection Segwit ECDSA

noncomputable def priorCandidates (context : Sighash.Context)
    (references : Fin 113 → ReferenceOpening) (first : Nat) (pub : Bytes)
    (openings tags : Finset (Fin 113)) : Finset (Fin 9 → ZMod Encoding.scalarOrder) :=
  let environment := concreteEnvironment context
  let before := fullBytes (referencePool Hash.scriptHash references) first pub
  let tail := encode (finalCode pub)
  Curve.PriorDigestSet (gateLimit first) (fun j => (references j).signature.s)
    (otherGateMessagesAfter environment first before tail)
    (otherGateMessagesBefore environment first before tail) openings tags

noncomputable def priorCount (first : Nat) (openings tags : Finset (Fin 113)) : Nat :=
  ∑ selected ∈ openings.powersetCard 8,
    PQSB.arrNum (PQSB.tagArrangementCount 113 selected (openings ∪ tags)) (gateLimit first)

/-- This probability is over fresh independent uniform words with this fixed
candidate set. It is not the probability of the concrete transaction's hashes. -/
theorem priorCandidates_word_bound (context : Sighash.Context)
    (references : Fin 113 → ReferenceOpening) {first : Nat}
    (supported : first ∈ [55, 56, 57, 58]) (pub : Bytes)
    (openings tags : Finset (Fin 113)) :
    Curve.WordCounting.wordProbability (priorCandidates context references first pub openings tags) ≤
      (priorCount first openings tags : ℚ) / (Encoding.scalarOrder : ℚ) ^ 9 +
        Curve.WordCounting.reductionBias :=
  Curve.WordCounting.prior_wordProbability_le (gateLimit first) (gateLimit_le supported) _ _ _ openings tags

/-- One authenticated transcript either identifies the precise duplicate/hash
collision defeating occurrence-level knowledge, or belongs to the prior count.
No prior-index disclosure premise is supplied by the caller. -/
def WitnessTrace.KnowledgeOutcome (trace : WitnessTrace) (context : Sighash.Context)
    (references : Fin 113 → ReferenceOpening) (first : Nat) (pub : Bytes) (witness : Stack)
    (openings tags : Finset (Fin 113)) : Prop :=
  ∃ openingIndices : Fin 8 → Fin 113, ∃ tagIndices : Fin 3 → Fin 113,
    ∃ remaining : List (Fin 113),
      PQSB.tagPoolRunDepth (List.finRange 113) trace.depths = some (openingIndices, tagIndices, remaining) ∧
      PQSB.TagAccepts 113 openingIndices tagIndices ∧
      OpeningReferencesAt references trace.frames openingIndices ∧
      TagReferencesAt references witness tagIndices ∧
      (SelectedDuplicateSecret references openings tags openingIndices tagIndices ∨
        SelectedTagSHA256Collision references openings tags tagIndices ∨
        let before := fullBytes (referencePool Hash.scriptHash references) first pub
        let tail := encode (finalCode pub)
        let candidates := priorCandidates context references first pub openings tags
        canonicalGateMessages (concreteEnvironment context) first before tail ∈ candidates ∧
          candidates.card ≤ priorCount first openings tags ∧
          Curve.WordCounting.wordProbability candidates ≤
            (priorCount first openings tags : ℚ) / (Encoding.scalarOrder : ℚ) ^ 9 +
              Curve.WordCounting.reductionBias)

theorem WitnessTrace.knowledge_outcome (trace : WitnessTrace) (context : Sighash.Context)
    (references : Fin 113 → ReferenceOpening) {first : Nat}
    (supported : first ∈ [55, 56, 57, 58]) (pub : Bytes) (witness : Stack)
    (valid : trace.Valid (concreteEnvironment context) (referencePool Hash.scriptHash references)
      first pub witness)
    (authenticated : trace.Authenticated (concreteEnvironment context) references first pub witness)
    (openings tags : Finset (Fin 113))
    (known : WitnessValuesKnown references openings tags trace.frames witness) :
    trace.KnowledgeOutcome context references first pub witness openings tags := by
  classical
  obtain ⟨openingIndices, tagIndices, remaining, indexed, accepted, origins, tagOrigins, _⟩ := authenticated
  refine ⟨openingIndices, tagIndices, remaining, indexed, accepted, origins, tagOrigins, ?_⟩
  rcases known_prior_digest_or_exception Hash.scriptHash Hash.hash256 context references openings tags
      accepted valid.2.2.2.1 known origins tagOrigins with member | duplicate | collision
  · refine Or.inr (Or.inr ⟨member, ?_, priorCandidates_word_bound context references supported pub openings tags⟩)
    exact Curve.priorDigestSet_card (gateLimit first) (gateLimit_le supported) _ _ _ openings tags
  · exact Or.inl duplicate
  · exact Or.inr (Or.inl collision)

/-- The full raw-spend conclusion now supports value-based prior knowledge.
All collision branches and all existing execution facts remain explicit. -/
theorem concrete_spend_knowledge (references : Fin 113 → ReferenceOpening) {first : Nat}
    (supported : first ∈ [55, 56, 57, 58]) (pub : Bytes) (pubSize : pub.length ≤ 75)
    (raw : Bytes) (index : Nat) (coins : UtxoSet)
    (accepted : verifyConcrete (referencePool Hash.scriptHash references) first pub raw index coins = true) :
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
            ((trace.Authenticated (concreteEnvironment prepared.context) references first pub witness ∧
                ∀ priorOpenings priorTags,
                  WitnessValuesKnown references priorOpenings priorTags trace.frames witness →
                  trace.KnowledgeOutcome prepared.context references first pub witness priorOpenings priorTags) ∨
              OpeningCollision Hash.scriptHash references trace.frames ∨ TagCollision references witness)) := by
  obtain ⟨prepared, found, locking, cases⟩ :=
    concrete_spend_counted references supported pub pubSize raw index coins accepted
  refine ⟨prepared, found, locking, ?_⟩
  rcases cases with collision | sound
  · exact Or.inl collision
  · obtain ⟨witness, wire, empty, length, items, trace, valid, cases⟩ := sound
    refine Or.inr ⟨witness, wire, empty, length, items, trace, valid, ?_⟩
    rcases cases with ⟨authenticated, _⟩ | collision
    · exact Or.inl ⟨authenticated,
        trace.knowledge_outcome prepared.context references supported pub witness valid authenticated⟩
    · exact Or.inr collision

end PQSBImprove.Transaction
