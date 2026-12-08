/- Fixed-disclosure digest bounds, with explicit arrangement multiplicity. -/
module
public import PQSBImprove.Curve.Counting

@[expose] public section
namespace PQSBImprove.Curve
open Encoding Finset

open scoped Classical in
noncomputable def TaggedDigestSet {n : Nat} (limits : Fin 8 → Nat) (openingS : Fin n → ZMod scalarOrder)
    (otherAfter otherBefore : Fin 8 → Fin 256 → ZMod scalarOrder)
    (openings tags : Finset (Fin n)) : Finset (Fin 9 → ZMod scalarOrder) :=
  univ.filter fun digests =>
    ∃ positions : Fin 8 → Fin n, ∃ tagPositions : Fin 3 → Fin n,
      PQSB.IsTagArrangement n openings tags positions tagPositions ∧
        ∀ i, PQSB.RelaxedAccepts curveData (limits i) (openingS (positions i))
          (otherAfter i) (otherBefore i) (digests i.succ) (digests i.castSucc)

theorem taggedDigestSet_card {n : Nat} (limits : Fin 8 → Nat) (bounded : ∀ i, limits i ≤ 59)
    (openingS : Fin n → ZMod scalarOrder)
    (otherAfter otherBefore : Fin 8 → Fin 256 → ZMod scalarOrder)
    (openings tags : Finset (Fin n)) :
    (TaggedDigestSet limits openingS otherAfter otherBefore openings tags).card ≤
      PQSB.arrNum (PQSB.tagArrangementCount n openings tags) limits :=
  tagged_digest_count limits bounded openingS otherAfter otherBefore openings tags

/-- A universal, deliberately coarse arrangement bound. In particular, a release
of eight openings and three tags need not have the paper's preferred multiplicity one. -/
theorem tagArrangementCount_le {n : Nat} (openings tags : Finset (Fin n)) :
    PQSB.tagArrangementCount n openings tags ≤
      openings.card.descFactorial 8 * tags.card.descFactorial 3 := by
  classical
  rw [← PQSB.card_injective_into 8 openings, ← PQSB.card_injective_into 3 tags,
    ← card_product]
  apply card_le_card
  intro pair member
  obtain ⟨injective, same, tagInjective, tagMembers, _⟩ := (mem_filter.mp member).2
  exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, injective, fun i =>
    same ▸ mem_image_of_mem pair.1 (mem_univ i)⟩,
    mem_filter.mpr ⟨mem_univ _, tagInjective, tagMembers⟩⟩

theorem tagArrangementCount_le_241920 {n : Nat} (openings tags : Finset (Fin n))
    (openingCount : openings.card = 8) (tagCount : tags.card = 3) :
    PQSB.tagArrangementCount n openings tags ≤ 241920 := by
  have bound := tagArrangementCount_le openings tags
  rw [openingCount, tagCount] at bound
  exact bound

theorem arrNum_mono {arrangements bound : Nat} (le : arrangements ≤ bound) (limits : Fin 8 → Nat) :
    PQSB.arrNum arrangements limits ≤ PQSB.arrNum bound limits := by
  unfold PQSB.arrNum PQSB.arrMain
  gcongr

theorem taggedDigestSet_card_of_arrangements {n : Nat} (limits : Fin 8 → Nat)
    (bounded : ∀ i, limits i ≤ 59) (openingS : Fin n → ZMod scalarOrder)
    (otherAfter otherBefore : Fin 8 → Fin 256 → ZMod scalarOrder)
    (openings tags : Finset (Fin n)) (arrangements : Nat)
    (multiplicity : PQSB.tagArrangementCount n openings tags ≤ arrangements) :
    (TaggedDigestSet limits openingS otherAfter otherBefore openings tags).card ≤
      PQSB.arrNum arrangements limits :=
  (taggedDigestSet_card limits bounded openingS otherAfter otherBefore openings tags).trans
    (arrNum_mono multiplicity limits)

open scoped Classical in
/-- When more than eight openings were disclosed, one must count every possible
eight-element subset. The fixed-eight theorem cannot be applied to a post-selected subset alone. -/
noncomputable def PriorDigestSet {n : Nat} (limits : Fin 8 → Nat) (openingS : Fin n → ZMod scalarOrder)
    (otherAfter otherBefore : Fin 8 → Fin 256 → ZMod scalarOrder)
    (openings tags : Finset (Fin n)) : Finset (Fin 9 → ZMod scalarOrder) :=
  (openings.powersetCard 8).biUnion fun selected =>
    TaggedDigestSet limits openingS otherAfter otherBefore selected (openings ∪ tags)

theorem priorDigestSet_card {n : Nat} (limits : Fin 8 → Nat) (bounded : ∀ i, limits i ≤ 59)
    (openingS : Fin n → ZMod scalarOrder)
    (otherAfter otherBefore : Fin 8 → Fin 256 → ZMod scalarOrder)
    (openings tags : Finset (Fin n)) :
    (PriorDigestSet limits openingS otherAfter otherBefore openings tags).card ≤
      ∑ selected ∈ openings.powersetCard 8,
        PQSB.arrNum (PQSB.tagArrangementCount n selected (openings ∪ tags)) limits := by
  classical
  exact (card_biUnion_le).trans (sum_le_sum fun selected _ =>
    taggedDigestSet_card limits bounded openingS otherAfter otherBefore selected (openings ∪ tags))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- Integer certificates for the coarse worst-case 8! * 3! pair count. These are
cardinality bounds for independent uniform field challenges, not a hash security claim. -/
theorem coarse_release_certificates :
    PQSB.arrNum 241920 PQSB.tag113D64 * 2 ^ 46 < PQSB.secpQ ^ 9 ∧
    PQSB.arrNum 241920 PQSB.tag113D72 * 2 ^ 54 < PQSB.secpQ ^ 9 ∧
    PQSB.arrNum 241920 PQSB.pptD80 * 2 ^ 62 < PQSB.secpQ ^ 9 ∧
    PQSB.arrNum 241920 PQSB.pptD88 * 2 ^ 70 < PQSB.secpQ ^ 9 := by
  decide +kernel

theorem taggedDigestSet_weight_lt {n : Nat} (limits : Fin 8 → Nat)
    (bounded : ∀ i, limits i ≤ 59) (openingS : Fin n → ZMod scalarOrder)
    (otherAfter otherBefore : Fin 8 → Fin 256 → ZMod scalarOrder)
    (openings tags : Finset (Fin n)) (arrangements bits : Nat)
    (multiplicity : PQSB.tagArrangementCount n openings tags ≤ arrangements)
    (certificate : PQSB.arrNum arrangements limits * 2 ^ bits < PQSB.secpQ ^ 9) :
    (TaggedDigestSet limits openingS otherAfter otherBefore openings tags).card * 2 ^ bits <
      scalarOrder ^ 9 :=
  lt_of_le_of_lt (Nat.mul_le_mul_right _
    (taggedDigestSet_card_of_arrangements limits bounded openingS otherAfter otherBefore
      openings tags arrangements multiplicity)) certificate

end PQSBImprove.Curve
