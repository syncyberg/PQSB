/- Combine concrete-curve counting with finite uniform 256-bit challenges.
Independent finite table averaging is explicit; no concrete hash distribution
or adaptive random-oracle experiment is assumed by these statements. -/
module
public import PQSBImprove.Curve.DisclosureBounds
public import PQSBImprove.Curve.DigestSampling

@[expose] public section
namespace PQSBImprove.Curve.WordCounting
open Encoding Finset DigestSampling

noncomputable def wordProbability (event : Finset (Fin 9 → ZMod scalarOrder)) : ℚ :=
  ((eventWords event).card : ℚ) / (wordCount : ℚ) ^ 9

def scalarProbability (event : Finset (Fin 9 → ZMod scalarOrder)) : ℚ :=
  (event.card : ℚ) / (scalarOrder : ℚ) ^ 9

def reductionBias : ℚ := 9 * (excess : ℚ) / wordCount

theorem wordProbability_le (event : Finset (Fin 9 → ZMod scalarOrder)) (bound : Nat)
    (count : event.card ≤ bound) :
    wordProbability event ≤ (bound : ℚ) / (scalarOrder : ℚ) ^ 9 + reductionBias := by
  have bias := (abs_le.mp (nine_digest_bias event)).2
  have countRat : (event.card : ℚ) ≤ bound := by exact_mod_cast count
  have ratio := div_le_div_of_nonneg_right countRat
    (show (0 : ℚ) ≤ (scalarOrder : ℚ) ^ 9 by positivity)
  change ((eventWords event).card : ℚ) / (wordCount : ℚ) ^ 9 ≤ _
  unfold reductionBias
  linarith

theorem scalar_bound_lt {bound bits : Nat}
    (certificate : bound * 2 ^ bits < scalarOrder ^ 9) :
    (bound : ℚ) / (scalarOrder : ℚ) ^ 9 < 1 / (2 : ℚ) ^ bits := by
  apply (div_lt_div_iff₀ (by norm_num [scalarOrder] : (0 : ℚ) < (scalarOrder : ℚ) ^ 9)
    (pow_pos (by norm_num : (0 : ℚ) < 2) bits)).mpr
  exact_mod_cast certificate

/-- A certified scalar count gives a strict uniform-word bound with the explicit
scalar-reduction error. The exponent is meaningful only for the supplied count certificate. -/
theorem wordProbability_lt (event : Finset (Fin 9 → ZMod scalarOrder)) (bound bits : Nat)
    (count : event.card ≤ bound) (certificate : bound * 2 ^ bits < scalarOrder ^ 9) :
    wordProbability event < 1 / (2 : ℚ) ^ bits + 1 / (2 : ℚ) ^ 123 :=
  lt_of_le_of_lt (wordProbability_le event bound count)
    (add_lt_add (scalar_bound_lt certificate) nine_bias_lt)

theorem tagged_wordProbability_le {n : Nat} (limits : Fin 8 → Nat)
    (bounded : ∀ i, limits i ≤ 59) (openingS : Fin n → ZMod scalarOrder)
    (otherAfter otherBefore : Fin 8 → Fin 256 → ZMod scalarOrder)
    (openings tags : Finset (Fin n)) :
    wordProbability (TaggedDigestSet limits openingS otherAfter otherBefore openings tags) ≤
      (PQSB.arrNum (PQSB.tagArrangementCount n openings tags) limits : ℚ) /
        (scalarOrder : ℚ) ^ 9 + reductionBias :=
  wordProbability_le _ _ (taggedDigestSet_card limits bounded openingS otherAfter otherBefore openings tags)

theorem tagged_wordProbability_lt {n : Nat} (limits : Fin 8 → Nat)
    (bounded : ∀ i, limits i ≤ 59) (openingS : Fin n → ZMod scalarOrder)
    (otherAfter otherBefore : Fin 8 → Fin 256 → ZMod scalarOrder)
    (openings tags : Finset (Fin n)) (arrangements bits : Nat)
    (multiplicity : PQSB.tagArrangementCount n openings tags ≤ arrangements)
    (certificate : PQSB.arrNum arrangements limits * 2 ^ bits < scalarOrder ^ 9) :
    wordProbability (TaggedDigestSet limits openingS otherAfter otherBefore openings tags) <
      1 / (2 : ℚ) ^ bits + 1 / (2 : ℚ) ^ 123 :=
  wordProbability_lt _ _ bits
    (taggedDigestSet_card_of_arrangements limits bounded openingS otherAfter otherBefore
      openings tags arrangements multiplicity) certificate

/-- With arbitrary fixed prior sets, the count includes every eight-element
opening subset. The sampling error is paid once for the union event. -/
theorem prior_wordProbability_le {n : Nat} (limits : Fin 8 → Nat)
    (bounded : ∀ i, limits i ≤ 59) (openingS : Fin n → ZMod scalarOrder)
    (otherAfter otherBefore : Fin 8 → Fin 256 → ZMod scalarOrder)
    (openings tags : Finset (Fin n)) :
    wordProbability (PriorDigestSet limits openingS otherAfter otherBefore openings tags) ≤
      ((∑ selected ∈ openings.powersetCard 8,
        PQSB.arrNum (PQSB.tagArrangementCount n selected (openings ∪ tags)) limits : Nat) : ℚ) /
          (scalarOrder : ℚ) ^ 9 + reductionBias :=
  wordProbability_le _ _ (priorDigestSet_card limits bounded openingS otherAfter otherBefore openings tags)

theorem prior_wordProbability_lt {n : Nat} (limits : Fin 8 → Nat)
    (bounded : ∀ i, limits i ≤ 59) (openingS : Fin n → ZMod scalarOrder)
    (otherAfter otherBefore : Fin 8 → Fin 256 → ZMod scalarOrder)
    (openings tags : Finset (Fin n)) (bits : Nat)
    (certificate : (∑ selected ∈ openings.powersetCard 8,
      PQSB.arrNum (PQSB.tagArrangementCount n selected (openings ∪ tags)) limits) *
        2 ^ bits < scalarOrder ^ 9) :
    wordProbability (PriorDigestSet limits openingS otherAfter otherBefore openings tags) <
      1 / (2 : ℚ) ^ bits + 1 / (2 : ℚ) ^ 123 :=
  wordProbability_lt _ _ bits
    (priorDigestSet_card limits bounded openingS otherAfter otherBefore openings tags) certificate

open scoped Classical in
noncomputable def jointWords {T : Type*} [Fintype T]
    (events : T → Finset (Fin 9 → ZMod scalarOrder)) : Finset (T × (Fin 9 → Word)) :=
  univ.filter fun pair => reduceVector pair.2 ∈ events pair.1

/-- The uniform product of a finite table index and nine independent uniform
256-bit words. The event may depend arbitrarily on the table index. -/
noncomputable def jointProbability {T : Type*} [Fintype T]
    (events : T → Finset (Fin 9 → ZMod scalarOrder)) : ℚ :=
  ((jointWords events).card : ℚ) / ((Fintype.card T : ℚ) * (wordCount : ℚ) ^ 9)

theorem jointWords_card {T : Type*} [Fintype T]
    (events : T → Finset (Fin 9 → ZMod scalarOrder)) :
    (jointWords events).card = ∑ table, (eventWords (events table)).card := by
  classical
  simpa only [jointWords, eventWords, true_and, filter_true] using
    (PQSB.card_filter_prod_dep (fun _ : T => True)
      (fun table words => reduceVector words ∈ events table))

theorem jointProbability_eq_average {T : Type*} [Fintype T]
    (events : T → Finset (Fin 9 → ZMod scalarOrder)) :
    jointProbability events = (∑ table, wordProbability (events table)) / Fintype.card T := by
  unfold jointProbability wordProbability
  rw [jointWords_card, Nat.cast_sum, ← sum_div]
  rw [div_div, mul_comm ((wordCount : ℚ) ^ 9)]

/-- Fixed-event bounds survive independent uniform averaging over arbitrary
alternative tables. This does not justify conditioning on an adaptive oracle transcript. -/
theorem jointProbability_le {T : Type*} [Fintype T] [Nonempty T]
    (events : T → Finset (Fin 9 → ZMod scalarOrder)) (bound : ℚ)
    (conditional : ∀ table, wordProbability (events table) ≤ bound) :
    jointProbability events ≤ bound := by
  rw [jointProbability_eq_average]
  apply (div_le_iff₀ (show (0 : ℚ) < Fintype.card T by exact_mod_cast Fintype.card_pos)).mpr
  calc
    ∑ table, wordProbability (events table) ≤ ∑ _table : T, bound :=
      sum_le_sum fun table _ => conditional table
    _ = bound * Fintype.card T := by simp [mul_comm]

/-- The same argument allows any explicit finite distribution on independent
alternative tables, not only a uniform choice. -/
theorem weighted_wordProbability_le {T : Type*} [Fintype T]
    (events : T → Finset (Fin 9 → ZMod scalarOrder)) (weights : T → ℚ)
    (nonnegative : ∀ table, 0 ≤ weights table) (normalized : ∑ table, weights table = 1)
    (bound : ℚ) (conditional : ∀ table, wordProbability (events table) ≤ bound) :
    (∑ table, weights table * wordProbability (events table)) ≤ bound := by
  calc
    ∑ table, weights table * wordProbability (events table) ≤ ∑ table, weights table * bound :=
      sum_le_sum fun table _ => mul_le_mul_of_nonneg_left (conditional table) (nonnegative table)
    _ = bound := by rw [← sum_mul, normalized, one_mul]

theorem tagged_independent_tables_le {T : Type*} [Fintype T] [Nonempty T] {n : Nat}
    (limits : Fin 8 → Nat) (bounded : ∀ i, limits i ≤ 59) (openingS : Fin n → ZMod scalarOrder)
    (otherAfter otherBefore : T → Fin 8 → Fin 256 → ZMod scalarOrder)
    (openings tags : Finset (Fin n)) :
    jointProbability (fun table =>
      TaggedDigestSet limits openingS (otherAfter table) (otherBefore table) openings tags) ≤
      (PQSB.arrNum (PQSB.tagArrangementCount n openings tags) limits : ℚ) /
        (scalarOrder : ℚ) ^ 9 + reductionBias :=
  jointProbability_le _ _ fun table =>
    tagged_wordProbability_le limits bounded openingS (otherAfter table) (otherBefore table) openings tags

theorem tagged_independent_tables_lt {T : Type*} [Fintype T] [Nonempty T] {n : Nat}
    (limits : Fin 8 → Nat) (bounded : ∀ i, limits i ≤ 59) (openingS : Fin n → ZMod scalarOrder)
    (otherAfter otherBefore : T → Fin 8 → Fin 256 → ZMod scalarOrder)
    (openings tags : Finset (Fin n)) (arrangements bits : Nat)
    (multiplicity : PQSB.tagArrangementCount n openings tags ≤ arrangements)
    (certificate : PQSB.arrNum arrangements limits * 2 ^ bits < scalarOrder ^ 9) :
    jointProbability (fun table =>
      TaggedDigestSet limits openingS (otherAfter table) (otherBefore table) openings tags) <
      1 / (2 : ℚ) ^ bits + 1 / (2 : ℚ) ^ 123 := by
  have count := tagged_independent_tables_le limits bounded openingS otherAfter otherBefore openings tags
  have arrangementBound := arrNum_mono multiplicity limits
  have ratio : (PQSB.arrNum (PQSB.tagArrangementCount n openings tags) limits : ℚ) /
      (scalarOrder : ℚ) ^ 9 ≤ (PQSB.arrNum arrangements limits : ℚ) / (scalarOrder : ℚ) ^ 9 :=
    div_le_div_of_nonneg_right (by exact_mod_cast arrangementBound) (by positivity)
  exact lt_of_le_of_lt (count.trans (add_le_add ratio (le_refl reductionBias)))
    (add_lt_add (scalar_bound_lt certificate) nine_bias_lt)

theorem prior_independent_tables_le {T : Type*} [Fintype T] [Nonempty T] {n : Nat}
    (limits : Fin 8 → Nat) (bounded : ∀ i, limits i ≤ 59) (openingS : Fin n → ZMod scalarOrder)
    (otherAfter otherBefore : T → Fin 8 → Fin 256 → ZMod scalarOrder)
    (openings tags : Finset (Fin n)) :
    jointProbability (fun table =>
      PriorDigestSet limits openingS (otherAfter table) (otherBefore table) openings tags) ≤
      ((∑ selected ∈ openings.powersetCard 8,
        PQSB.arrNum (PQSB.tagArrangementCount n selected (openings ∪ tags)) limits : Nat) : ℚ) /
          (scalarOrder : ℚ) ^ 9 + reductionBias :=
  jointProbability_le _ _ fun table =>
    prior_wordProbability_le limits bounded openingS (otherAfter table) (otherBefore table) openings tags

end PQSBImprove.Curve.WordCounting
