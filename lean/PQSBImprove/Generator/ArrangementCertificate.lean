/- A checked single-arrangement release certificate. The exhaustive search is
the pinned upstream function, whose soundness theorem is reused directly.
This does not assert that the Python capped enumerator computes the same result. -/
module
public import PQSBImprove.Curve.WordCounting
public import PQSBImprove.Security.FixedQueries

@[expose] public section
namespace PQSBImprove.Generator.ArrangementCertificate
open Finset Curve

/-- Check that the supplied accepted pair is the only pair available after its
release. The search and all arithmetic are executable definitions. -/
def check (openings : Fin 8 → Fin 113) (tags : Fin 3 → Fin 113) : Bool :=
  decide (PQSB.TagAccepts 113 openings tags) &&
    PQSB.tagSearch (List.ofFn fun i => (openings i).val)
      (List.ofFn fun i => (tags i).val)
      (fun es ts => ([(openings, tags)].map PQSB.pairVals).contains (es, ts))

theorem accepted {openings : Fin 8 → Fin 113} {tags : Fin 3 → Fin 113}
    (checked : check openings tags = true) : PQSB.TagAccepts 113 openings tags :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp checked).1

/-- The external producer contributes only the pair. The conclusion follows
from the verified exhaustive checker, with no trusted arrangement count. -/
theorem count_eq_one {openings : Fin 8 → Fin 113} {tags : Fin 3 → Fin 113}
    (checked : check openings tags = true) :
    PQSB.tagArrangementCount 113 (univ.image openings) (univ.image tags) = 1 := by
  apply PQSB.tagArrangementCount_eq_of_search
    (List.ofFn fun i => (openings i).val) (List.ofFn fun i => (tags i).val) [(openings, tags)]
  · intro value member
    obtain ⟨i, _, rfl⟩ := mem_image.mp member
    exact List.mem_ofFn.mpr ⟨i, rfl⟩
  · intro value member
    obtain ⟨i, _, rfl⟩ := mem_image.mp member
    exact List.mem_ofFn.mpr ⟨i, rfl⟩
  · exact (Bool.and_eq_true_iff.mp checked).2
  · intro pair member
    have same := List.mem_singleton.mp member
    subst pair
    exact PQSB.isTagArrangement_self (accepted checked)
  · simp

/-- Opened roots also reveal their tags, but the eight gate positions consume
every root occurrence. Upstream's union lemma excludes their reuse at pins. -/
theorem count_union (openings tags : Finset (Fin 113)) :
    PQSB.tagArrangementCount 113 openings (openings ∪ tags) =
      PQSB.tagArrangementCount 113 openings tags := by
  unfold PQSB.tagArrangementCount
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro pair _
  exact (PQSB.isTagArrangement_iff_union pair.1 pair.2).symm

theorem count_union_eq_one {openings : Fin 8 → Fin 113} {tags : Fin 3 → Fin 113}
    (checked : check openings tags = true) :
    PQSB.tagArrangementCount 113 (univ.image openings)
      ((univ.image openings) ∪ (univ.image tags)) = 1 := by
  rw [count_union]
  exact count_eq_one checked

theorem prior_count_eq_one (limits : Fin 8 → Nat)
    {openings : Fin 8 → Fin 113} {tags : Fin 3 → Fin 113}
    (checked : check openings tags = true) :
    (∑ selected ∈ (univ.image openings).powersetCard 8,
      PQSB.arrNum (PQSB.tagArrangementCount 113 selected
        ((univ.image openings) ∪ (univ.image tags))) limits) = PQSB.arrNum 1 limits := by
  have eight := PQSB.card_gates_of_tagAccepts (accepted checked)
  have subsets : (univ.image openings).powersetCard 8 = {univ.image openings} := by
    simpa only [eight] using powersetCard_self (univ.image openings)
  rw [subsets, sum_singleton, count_union_eq_one checked]

/-- A checked cap-one release discharges multiplicity in the ideal fixed-query
bound. This does not infer that the production signer always passes this check. -/
theorem prior_tableProbability_le (limits : Fin 8 → Nat)
    (bounded : ∀ i, limits i ≤ 59) (openingS : Fin 113 → ZMod Encoding.scalarOrder)
    {openings : Fin 8 → Fin 113} {tags : Fin 3 → Fin 113}
    (checked : check openings tags = true) :
    Security.FixedQueries.tableProbability (fun alternative =>
      Curve.PriorDigestSet limits openingS
        (Security.FixedQueries.alternativeAfter alternative)
        (Security.FixedQueries.alternativeBefore alternative)
        (univ.image openings) (univ.image tags)) ≤
      (PQSB.arrNum 1 limits : ℚ) / (Encoding.scalarOrder : ℚ) ^ 9 +
        Curve.WordCounting.reductionBias := by
  have bound := Security.FixedQueries.prior_tableProbability_le limits bounded openingS
    (univ.image openings) (univ.image tags)
  simpa only [prior_count_eq_one limits checked] using bound

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- Integer-bit certificates for the four covered limits with one arrangement.
The finer fractional-bit certificates remain upstream results. -/
theorem one_arrangement_certificates :
    PQSB.arrNum 1 PQSB.tag113D64 * 2 ^ 63 < PQSB.secpQ ^ 9 ∧
    PQSB.arrNum 1 PQSB.tag113D72 * 2 ^ 71 < PQSB.secpQ ^ 9 ∧
    PQSB.arrNum 1 PQSB.pptD80 * 2 ^ 79 < PQSB.secpQ ^ 9 ∧
    PQSB.arrNum 1 PQSB.pptD88 * 2 ^ 87 < PQSB.secpQ ^ 9 := by
  decide +kernel

theorem prior_tableProbability_lt (limits : Fin 8 → Nat)
    (bounded : ∀ i, limits i ≤ 59) (openingS : Fin 113 → ZMod Encoding.scalarOrder)
    {openings : Fin 8 → Fin 113} {tags : Fin 3 → Fin 113}
    (checked : check openings tags = true) (bits : Nat)
    (certificate : PQSB.arrNum 1 limits * 2 ^ bits < Encoding.scalarOrder ^ 9) :
    Security.FixedQueries.tableProbability (fun alternative =>
      Curve.PriorDigestSet limits openingS
        (Security.FixedQueries.alternativeAfter alternative)
        (Security.FixedQueries.alternativeBefore alternative)
        (univ.image openings) (univ.image tags)) <
      1 / (2 : ℚ) ^ bits + 1 / (2 : ℚ) ^ 123 :=
  lt_of_le_of_lt (prior_tableProbability_le limits bounded openingS checked)
    (add_lt_add (Curve.WordCounting.scalar_bound_lt certificate)
      Curve.DigestSampling.nine_bias_lt)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- The existing upstream cap-one example passes the additional checker.
This confirms that its executable acceptance premise is inhabited. -/
theorem upstream_example_checked : check PQSB.tagExample PQSB.tagExampleTags = true := by
  decide +kernel

/-- The upstream two-arrangement example cannot pass the cap-one checker. -/
theorem upstream_two_arrangements_rejected :
    check PQSB.tagVec19 PQSB.tagVec19Tags = false := by
  apply Bool.eq_false_iff.mpr
  intro checked
  have one := count_eq_one checked
  have two := PQSB.tagVec19_count
  omega

end PQSBImprove.Generator.ArrangementCertificate
