/- Instantiate the full source-generated raw-spend theorem with the proved
separated-cell keys and their canonical DER openings. Duplicate-reference
exceptions disappear by proof; hash collisions and security-game obligations
remain explicit. No assumption on the cell permutation's distribution is used. -/
import PQSBImprove.Transaction.QuerySoundness
import PQSBImprove.Generator.ReferenceKeys

namespace PQSBImprove.Transaction
open Selection Segwit ECDSA Security.ChainAdapter
open Generator.KeyMaterial

attribute [local irreducible] Security.FixedQueries.successes queryEvents priorCandidates

/-- With generated keys, value reuse can change an occurrence only through a
SHA256 tag collision. The same concrete query event remains the counted case. -/
def WitnessTrace.GeneratedQueryCase (trace : WitnessTrace) (context : Sighash.Context)
    (cells : Equiv.Perm Cell) (offsets : Cell → Offset) (first : Nat) (pub : Bytes) (witness : Stack)
    (openings tags : Finset (Fin 113)) : Prop :=
  let references := Generator.ReferenceKeys.references cells offsets
  ∃ openingIndices : Fin 8 → Fin 113, ∃ tagIndices : Fin 3 → Fin 113,
    ∃ remaining : List (Fin 113),
      PQSB.tagPoolRunDepth (List.finRange 113) trace.depths = some (openingIndices, tagIndices, remaining) ∧
      PQSB.TagAccepts 113 openingIndices tagIndices ∧
      OpeningReferencesAt references trace.frames openingIndices ∧
      TagReferencesAt references witness tagIndices ∧
      (SelectedTagSHA256Collision references openings tags tagIndices ∨
        actualQueryTable context (referencePool Hash.scriptHash references) first pub ∈
          Security.FixedQueries.successes (queryEvents references first openings tags)) ∧
      Security.FixedQueries.tableProbability (queryEvents references first openings tags) ≤
        (priorCount first openings tags : ℚ) / (Encoding.scalarOrder : ℚ) ^ 9 + Curve.WordCounting.reductionBias

theorem WitnessTrace.generated_query_case (trace : WitnessTrace) (context : Sighash.Context)
    (cells : Equiv.Perm Cell) (offsets : Cell → Offset) (first : Nat) (pub : Bytes) (witness : Stack)
    (openings tags : Finset (Fin 113))
    (outcome : trace.QueryOutcome context (Generator.ReferenceKeys.references cells offsets)
      first pub witness openings tags) :
    trace.GeneratedQueryCase context cells offsets first pub witness openings tags := by
  obtain ⟨openingIndices, tagIndices, remaining, indexed, accepted, origins, tagOrigins, cases, probability⟩ := outcome
  refine ⟨openingIndices, tagIndices, remaining, indexed, accepted, origins, tagOrigins, ?_, probability⟩
  rcases cases with duplicate | collision | counted
  · exact (Generator.ReferenceKeys.no_selected_duplicate cells offsets openings tags
      openingIndices tagIndices duplicate).elim
  · exact Or.inl collision
  · exact Or.inr counted

def WitnessTrace.GeneratedKeyOutcome (trace : WitnessTrace) (context : Sighash.Context)
    (cells : Equiv.Perm Cell) (offsets : Cell → Offset) (first : Nat) (pub : Bytes) (witness : Stack) : Prop :=
  ∀ (t : Nat) (openings tags : Finset (Fin 113)) (transcript : Transcript t),
    PriorRequests (Generator.ReferenceKeys.references cells offsets) openings tags transcript →
      (¬ WitnessDerivable transcript trace.frames witness) ∨
        trace.GeneratedQueryCase context cells offsets first pub witness openings tags

theorem WitnessTrace.generated_key_outcome (trace : WitnessTrace) (context : Sighash.Context)
    (cells : Equiv.Perm Cell) (offsets : Cell → Offset) (first : Nat) (pub : Bytes) (witness : Stack)
    (outcome : trace.UpstreamQueryOutcome context (Generator.ReferenceKeys.references cells offsets)
      first pub witness) :
    trace.GeneratedKeyOutcome context cells offsets first pub witness := by
  intro t openings tags transcript prior
  rcases outcome t openings tags transcript prior with nonderivable | queried
  · exact Or.inl nonderivable
  · exact Or.inr (trace.generated_query_case context cells offsets first pub witness openings tags queried)

/-- The reference openings are constructed here from the actual key-generation
formula, with parsing, scalar range, fixed r and hash type all discharged. -/
theorem generated_key_spend_sound (cells : Equiv.Perm Cell) (offsets : Cell → Offset) {first : Nat}
    (supported : first ∈ [55, 56, 57, 58]) (pub : Bytes) (pubSize : pub.length ≤ 75)
    (raw : Bytes) (index : Nat) (coins : UtxoSet)
    (accepted : verifyGenerated
      (referencePool Hash.scriptHash (Generator.ReferenceKeys.references cells offsets))
      first pub raw index coins = true) :
    RawSpendResult (Generator.ReferenceKeys.references cells offsets) first pub raw index coins
      (fun prepared witness trace =>
        trace.GeneratedKeyOutcome prepared.context cells offsets first pub witness) := by
  have result := generated_spend_query_sound (Generator.ReferenceKeys.references cells offsets)
    supported pub pubSize raw index coins accepted
  exact result.map (Generator.ReferenceKeys.references cells offsets) first pub raw index coins
    (fun prepared witness trace _ _ _ outcome =>
      trace.generated_key_outcome prepared.context cells offsets first pub witness outcome)

end PQSBImprove.Transaction
