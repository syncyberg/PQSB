/- Exact scalar-reduction fibers and finite uniform-challenge sampling bounds.
No property of the concrete SHA256 distribution is assumed or asserted. -/
module
public import PQSBImprove.Curve.Fibers

@[expose] public section
namespace PQSBImprove.Curve.DigestSampling
open Encoding Finset

def wordCount : Nat := 2 ^ 256
abbrev Word := Fin wordCount
def excess : Nat := wordCount - scalarOrder

theorem order_lt_wordCount : scalarOrder < wordCount := by decide +kernel
theorem wordCount_lt_twice_order : wordCount < 2 * scalarOrder := by decide +kernel
theorem excess_lt : excess < 2 ^ 129 := by decide +kernel
theorem excess_pos : 0 < excess := by decide +kernel

def reduce (word : Word) : ZMod scalarOrder := word.val
def lift (scalar : ZMod scalarOrder) : Word :=
  ⟨scalar.val, scalar.val_lt.trans order_lt_wordCount⟩

@[simp] theorem reduce_lift (scalar : ZMod scalarOrder) : reduce (lift scalar) = scalar :=
  ZMod.natCast_zmod_val scalar

theorem lift_injective : Function.Injective lift :=
  Function.LeftInverse.injective reduce_lift

theorem value_lifts {word : Word} {scalar : ZMod scalarOrder} (same : reduce word = scalar) :
    word.val = scalar.val ∨ word.val = scalar.val + scalarOrder := by
  have modulus : word.val % scalarOrder = scalar.val := by
    simpa only [reduce, ZMod.val_natCast] using congrArg ZMod.val same
  have bound : word.val < 2 * scalarOrder := word.isLt.trans wordCount_lt_twice_order
  have quotient : word.val / scalarOrder < 2 := by
    apply (Nat.div_lt_iff_lt_mul (by decide : 0 < scalarOrder)).mpr
    simpa only [Nat.mul_comm] using bound
  have values : word.val / scalarOrder = 0 ∨ word.val / scalarOrder = 1 :=
    Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.le_of_lt_succ quotient)
  have decomposition := Nat.mod_add_div word.val scalarOrder
  rcases values with zero | one
  · left
    simpa only [modulus, zero, Nat.mul_zero, Nat.add_zero] using decomposition.symm
  · right
    simpa only [modulus, one, Nat.mul_one] using decomposition.symm

def secondLift (scalar : ZMod scalarOrder) (below : scalar.val < excess) : Word :=
  ⟨scalar.val + scalarOrder, by have order := order_lt_wordCount; unfold excess at below; omega⟩

@[simp] theorem reduce_secondLift (scalar : ZMod scalarOrder) (below : scalar.val < excess) :
    reduce (secondLift scalar below) = scalar := by
  simp [reduce, secondLift]

theorem secondLift_ne (scalar : ZMod scalarOrder) (below : scalar.val < excess) :
    secondLift scalar below ≠ lift scalar := by
  intro same
  have equality := congrArg Fin.val same
  have positive : 0 < scalarOrder := by decide
  simp only [secondLift, lift] at equality
  omega

def fiber (scalar : ZMod scalarOrder) : Finset Word := univ.filter fun word => reduce word = scalar

theorem fiber_eq (scalar : ZMod scalarOrder) :
    fiber scalar = if below : scalar.val < excess then {lift scalar, secondLift scalar below}
      else {lift scalar} := by
  ext word
  simp only [fiber, mem_filter, mem_univ, true_and]
  split
  next below =>
    simp only [mem_insert, mem_singleton]
    constructor
    · intro same
      rcases value_lifts same with first | second
      · exact Or.inl (Fin.ext first)
      · exact Or.inr (Fin.ext second)
    · rintro (rfl | rfl) <;> simp
  next above =>
    simp only [mem_singleton]
    constructor
    · intro same
      rcases value_lifts same with first | second
      · exact Fin.ext first
      · have bound := word.isLt
        have order := order_lt_wordCount
        unfold excess at above
        omega
    · rintro rfl
      exact reduce_lift scalar

/-- A scalar below 2^256-n has exactly two 256-bit preimages; every other
scalar has exactly one. The statement is independent of hash distribution. -/
theorem fiber_card (scalar : ZMod scalarOrder) :
    (fiber scalar).card = if scalar.val < excess then 2 else 1 := by
  rw [fiber_eq]
  split
  next below => simp [Ne.symm (secondLift_ne scalar below)]
  next => simp

def reduceVector {k : Nat} (words : Fin k → Word) : Fin k → ZMod scalarOrder :=
  fun i => reduce (words i)
def liftVector {k : Nat} (scalars : Fin k → ZMod scalarOrder) : Fin k → Word :=
  fun i => lift (scalars i)

@[simp] theorem reduce_liftVector {k : Nat} (scalars : Fin k → ZMod scalarOrder) :
    reduceVector (liftVector scalars) = scalars := by
  funext i
  exact reduce_lift (scalars i)

theorem liftVector_injective (k : Nat) : Function.Injective (liftVector (k := k)) :=
  Function.LeftInverse.injective reduce_liftVector

open scoped Classical in
noncomputable def eventWords {k : Nat} (event : Finset (Fin k → ZMod scalarOrder)) :
    Finset (Fin k → Word) := univ.filter fun words => reduceVector words ∈ event

/-- Uniform 256-bit input counting is sandwiched by the canonical scalar lifts
and the entire remaining word cube. This holds for every event and dimension. -/
theorem eventWords_card_bounds {k : Nat} (event : Finset (Fin k → ZMod scalarOrder)) :
    event.card ≤ (eventWords event).card ∧
      (eventWords event).card ≤ event.card + (wordCount ^ k - scalarOrder ^ k) := by
  classical
  let good : Finset (Fin k → Word) := univ.image liftVector
  have goodCard : good.card = scalarOrder ^ k := by
    rw [card_image_of_injective _ (liftVector_injective k), card_univ,
      Fintype.card_pi_const, ZMod.card]
  have liftedCard : (event.image liftVector).card = event.card :=
    card_image_of_injective _ (liftVector_injective k)
  constructor
  · rw [← liftedCard]
    apply card_le_card
    intro words member
    obtain ⟨scalars, scalarMember, rfl⟩ := mem_image.mp member
    simp only [eventWords, mem_filter, mem_univ, true_and, reduce_liftVector]
    exact scalarMember
  · have subset : eventWords event ⊆ event.image liftVector ∪ (univ \ good) := by
      intro words member
      by_cases canonical : words ∈ good
      · obtain ⟨scalars, _, rfl⟩ := mem_image.mp canonical
        apply mem_union_left
        apply mem_image_of_mem
        simpa only [eventWords, mem_filter, mem_univ, true_and, reduce_liftVector] using member
      · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_univ _, canonical⟩)
    have complement : (univ \ good).card = wordCount ^ k - scalarOrder ^ k := by
      rw [card_sdiff_of_subset (subset_univ _), goodCard, card_univ,
        Fintype.card_pi_const, Fintype.card_fin]
    exact (card_le_card subset).trans (by simpa only [liftedCard, complement] using
      (card_union_le (event.image liftVector) (univ \ good)))

private theorem ratio_distance {a c m n : ℚ} (positiveN : 0 < n) (positiveM : 0 < m)
    (order : n ≤ m) (nonnegative : 0 ≤ a) (bounded : a ≤ n)
    (lower : a ≤ c) (upper : c ≤ a + m - n) :
    |c / m - a / n| ≤ 1 - n / m := by
  have denominator : 0 < m * n := mul_pos positiveM positiveN
  have identity : c / m - a / n = (c * n - a * m) / (m * n) := by
    field_simp
  have budget : 1 - n / m = ((m - n) * n) / (m * n) := by
    field_simp
  rw [identity, budget, abs_div, abs_of_pos denominator]
  apply (div_le_div_iff_of_pos_right denominator).mpr
  apply abs_le.mpr
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr bounded) (sub_nonneg.mpr order)]
  · nlinarith [mul_nonneg nonnegative (sub_nonneg.mpr order)]

private theorem one_sub_pow_le (x : ℚ) (nonnegative : 0 ≤ x) (bounded : x ≤ 1) (k : Nat) :
    1 - x ^ k ≤ k * (1 - x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have powerBound : x ^ k ≤ 1 := pow_le_one₀ nonnegative bounded
    rw [pow_succ]
    push_cast
    nlinarith [mul_nonneg (sub_nonneg.mpr powerBound) (sub_nonneg.mpr bounded)]

/-- Every event has at most k*(2^256-n)/2^256 absolute probability difference
between uniform 256-bit inputs reduced coordinatewise and uniform field inputs.
These ratios describe finite uniform experiments, not deterministic SHA256. -/
theorem event_bias {k : Nat} (event : Finset (Fin k → ZMod scalarOrder)) :
    |((eventWords event).card : ℚ) / (wordCount : ℚ) ^ k -
      (event.card : ℚ) / (scalarOrder : ℚ) ^ k| ≤
        k * (excess : ℚ) / wordCount := by
  have npos : (0 : ℚ) < scalarOrder := by norm_num [scalarOrder]
  have mpos : (0 : ℚ) < wordCount := by norm_num [wordCount]
  have order : (scalarOrder : ℚ) ≤ wordCount := by exact_mod_cast order_lt_wordCount.le
  have powerOrder : scalarOrder ^ k ≤ wordCount ^ k := Nat.pow_le_pow_left order_lt_wordCount.le k
  obtain ⟨lower, upper⟩ := eventWords_card_bounds event
  have eventBound : event.card ≤ scalarOrder ^ k := by
    simpa only [Fintype.card_pi_const, ZMod.card] using card_le_univ event
  have upperRat : ((eventWords event).card : ℚ) ≤
      (event.card : ℚ) + (wordCount : ℚ) ^ k - (scalarOrder : ℚ) ^ k := by
    have cast := (show ((eventWords event).card : ℚ) ≤
      event.card + ((wordCount ^ k - scalarOrder ^ k : Nat) : ℚ) from by exact_mod_cast upper)
    rw [Nat.cast_sub powerOrder, Nat.cast_pow, Nat.cast_pow] at cast
    linarith
  have distance := ratio_distance (a := (event.card : ℚ)) (c := ((eventWords event).card : ℚ))
    (pow_pos npos k) (pow_pos mpos k) (by exact_mod_cast powerOrder)
    (Nat.cast_nonneg _) (by exact_mod_cast eventBound) (by exact_mod_cast lower) upperRat
  apply distance.trans
  have ratioNonnegative : (0 : ℚ) ≤ (scalarOrder : ℚ) / wordCount :=
    div_nonneg npos.le mpos.le
  have ratioBound : (scalarOrder : ℚ) / wordCount ≤ 1 := (div_le_one mpos).mpr order
  have budget := one_sub_pow_le ((scalarOrder : ℚ) / wordCount) ratioNonnegative ratioBound k
  rw [div_pow] at budget
  have excessCast : (excess : ℚ) = (wordCount : ℚ) - scalarOrder := by
    exact Nat.cast_sub order_lt_wordCount.le
  rw [excessCast]
  convert budget using 1; field_simp

theorem nine_digest_bias (event : Finset (Fin 9 → ZMod scalarOrder)) :
    |((eventWords event).card : ℚ) / (wordCount : ℚ) ^ 9 -
      (event.card : ℚ) / (scalarOrder : ℚ) ^ 9| ≤
        9 * (excess : ℚ) / wordCount := event_bias event

/-- A simple kernel-checked numerical envelope for the nine-coordinate bias. -/
theorem nine_bias_lt : 9 * (excess : ℚ) / wordCount < 1 / (2 : ℚ) ^ 123 := by
  norm_num [excess, wordCount, scalarOrder]

end PQSBImprove.Curve.DigestSampling
