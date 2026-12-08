/- Relate exact selected occurrences to fixed prior disclosure sets. -/
module
public import PQSBImprove.Segwit.CountingBridge
public import PQSBImprove.Curve.DisclosureBounds

@[expose] public section
namespace PQSBImprove.Segwit
open Selection Encoding ECDSA Finset

attribute [local irreducible] PQSB.pairsD Curve.affineFiber Curve.reducedFiber Curve.curveData

/-- This is an explicit prior-knowledge condition on original commitment occurrences.
It is not inferred from script acceptance or from collision freedom. Opened entries
also reveal their SHA256 tags, explaining the union in the second condition. -/
def DisclosedIndices (openings tags : Finset (Fin 113))
    (openingIndices : Fin 8 → Fin 113) (tagIndices : Fin 3 → Fin 113) : Prop :=
  (∀ i, openingIndices i ∈ openings) ∧ (∀ i, tagIndices i ∈ openings ∪ tags)

/-- The explicit complement records recovery of an occurrence outside the prior
sets. Its probability requires a separate preimage/knowledge security argument. -/
def UndisclosedIndex (openings tags : Finset (Fin 113))
    (openingIndices : Fin 8 → Fin 113) (tagIndices : Fin 3 → Fin 113) : Prop :=
  (∃ i, openingIndices i ∉ openings) ∨ (∃ i, tagIndices i ∉ openings ∪ tags)

theorem disclosed_or_undisclosed (openings tags : Finset (Fin 113))
    (openingIndices : Fin 8 → Fin 113) (tagIndices : Fin 3 → Fin 113) :
    DisclosedIndices openings tags openingIndices tagIndices ∨
      UndisclosedIndex openings tags openingIndices tagIndices := by
  classical
  by_cases disclosed : DisclosedIndices openings tags openingIndices tagIndices
  · exact Or.inl disclosed
  · right
    simpa only [DisclosedIndices, UndisclosedIndex, not_and_or, not_forall] using disclosed

theorem selected_openings_eq_prior {openings tags : Finset (Fin 113)}
    {openingIndices : Fin 8 → Fin 113} {tagIndices : Fin 3 → Fin 113}
    (accepted : PQSB.TagAccepts 113 openingIndices tagIndices)
    (disclosed : DisclosedIndices openings tags openingIndices tagIndices)
    (atMostEight : openings.card ≤ 8) : univ.image openingIndices = openings := by
  apply eq_of_subset_of_card_le
  · intro j member
    obtain ⟨i, _, rfl⟩ := mem_image.mp member
    exact disclosed.1 i
  · rw [card_image_of_injective _ (PQSB.injective_of_tagAccepts accepted), card_univ,
      Fintype.card_fin]
    exact atMostEight

theorem prior_arrangement {openings tags : Finset (Fin 113)}
    {openingIndices : Fin 8 → Fin 113} {tagIndices : Fin 3 → Fin 113}
    (accepted : PQSB.TagAccepts 113 openingIndices tagIndices)
    (disclosed : DisclosedIndices openings tags openingIndices tagIndices)
    (atMostEight : openings.card ≤ 8) :
    PQSB.IsTagArrangement 113 openings tags openingIndices tagIndices := by
  apply (PQSB.isTagArrangement_iff_union openingIndices tagIndices).mpr
  exact ⟨PQSB.injective_of_tagAccepts accepted,
    selected_openings_eq_prior accepted disclosed atMostEight,
    PQSB.injective_tags_of_tagAccepts accepted, disclosed.2, accepted⟩

/-- The exact transaction digest tuple belongs to the count for fixed prior sets,
provided the explicit prior-index condition holds and at most eight openings were released. -/
theorem prior_tagged_digest
    (hash : Bool → Bytes → Fin 20 → UInt8) (hash256 : Sighash.Hash256) (transaction : Sighash.Context)
    (references : Fin 113 → ReferenceOpening) {tail before : Bytes} {first : Nat} {frames : List Frame}
    {openingIndices : Fin 8 → Fin 113} {tagIndices : Fin 3 → Fin 113}
    (openings tags : Finset (Fin 113))
    (accepted : PQSB.TagAccepts 113 openingIndices tagIndices)
    (checks : ECVGates (Curve.environment hash hash256 transaction) tail (limits first) before frames)
    (origins : OpeningReferencesAt references frames openingIndices)
    (disclosed : DisclosedIndices openings tags openingIndices tagIndices)
    (atMostEight : openings.card ≤ 8) :
    let environment := Curve.environment hash hash256 transaction
    canonicalGateMessages environment first before tail ∈
      Curve.TaggedDigestSet (gateLimit first) (fun j => (references j).signature.s)
        (otherGateMessagesAfter environment first before tail)
        (otherGateMessagesBefore environment first before tail) openings tags := by
  classical
  simp only [Curve.TaggedDigestSet, mem_filter, mem_univ, true_and]
  exact ⟨openingIndices, tagIndices,
    prior_arrangement accepted disclosed atMostEight,
    indexed_ecvGates_relaxed hash hash256 transaction references openingIndices checks origins⟩

/-- With any number of prior openings, membership holds in the union over all
eight-element subsets. Tags of unused prior openings remain available to the pins. -/
theorem prior_digest
    (hash : Bool → Bytes → Fin 20 → UInt8) (hash256 : Sighash.Hash256) (transaction : Sighash.Context)
    (references : Fin 113 → ReferenceOpening) {tail before : Bytes} {first : Nat} {frames : List Frame}
    {openingIndices : Fin 8 → Fin 113} {tagIndices : Fin 3 → Fin 113}
    (openings tags : Finset (Fin 113))
    (accepted : PQSB.TagAccepts 113 openingIndices tagIndices)
    (checks : ECVGates (Curve.environment hash hash256 transaction) tail (limits first) before frames)
    (origins : OpeningReferencesAt references frames openingIndices)
    (disclosed : DisclosedIndices openings tags openingIndices tagIndices) :
    let environment := Curve.environment hash hash256 transaction
    canonicalGateMessages environment first before tail ∈
      Curve.PriorDigestSet (gateLimit first) (fun j => (references j).signature.s)
        (otherGateMessagesAfter environment first before tail)
        (otherGateMessagesBefore environment first before tail) openings tags := by
  classical
  change _ ∈ (openings.powersetCard 8).biUnion _
  apply mem_biUnion.mpr
  refine ⟨univ.image openingIndices, mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
  · intro j member
    obtain ⟨i, _, rfl⟩ := mem_image.mp member
    exact disclosed.1 i
  · rw [card_image_of_injective _ (PQSB.injective_of_tagAccepts accepted), card_univ,
      Fintype.card_fin]
  · simp only [Curve.TaggedDigestSet, mem_filter, mem_univ, true_and]
    exact ⟨openingIndices, tagIndices,
      ⟨PQSB.injective_of_tagAccepts accepted, rfl, PQSB.injective_tags_of_tagAccepts accepted,
        disclosed.2, accepted⟩,
      indexed_ecvGates_relaxed hash hash256 transaction references openingIndices checks origins⟩

end PQSBImprove.Segwit
