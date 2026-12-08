/- The cardinality of the concrete secp256k1 point group.

The proof uses a degree-two fiber bound, the checked order of the standard
generator, and the absence of nonzero points of order two. It does not
assume a curve-order certificate or the Hasse bound. -/
module
public import PQSBImprove.Curve.GeneratorOrder
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Option

@[expose] public section
namespace PQSBImprove.Curve
open Encoding

def pointEquivOption :
    Point ≃ Option {xy : Fp × Fp // curve.Nonsingular xy.1 xy.2} :=
  curve.nonsingularPointEquiv

noncomputable instance pointFintype : Fintype Point := by
  classical
  exact Fintype.ofEquiv (Option {xy : Fp × Fp // curve.Nonsingular xy.1 xy.2})
    pointEquivOption.symm

theorem ordinate_card_le_two (x : Fp) :
    Nat.card {y : Fp // curve.Nonsingular x y} ≤ 2 := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  by_cases existsRoot : ∃ y : Fp, curve.Nonsingular x y
  · obtain ⟨root, valid⟩ := existsRoot
    apply le_trans (Finset.card_le_card (t := {root, -root}) ?_) Finset.card_le_two
    intro y hy
    have equation := (nonsingular_iff x y).mp (Finset.mem_filter.mp hy).2
    have rootEquation := (nonsingular_iff x root).mp valid
    simpa only [Finset.mem_insert, Finset.mem_singleton] using
      eq_or_eq_neg_of_sq_eq_sq y root (equation.trans rootEquation.symm)
  · have empty : Finset.univ.filter (fun y : Fp => curve.Nonsingular x y) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro y hy
      exact existsRoot ⟨y, (Finset.mem_filter.mp hy).2⟩
    simp [empty]

theorem point_card_le : Fintype.card Point ≤ 2 * fieldPrime + 1 := by
  classical
  rw [Fintype.card_congr pointEquivOption]
  rw [Fintype.card_option,
    Fintype.card_congr (Equiv.subtypeProdEquivSigmaSubtype curve.Nonsingular),
    Fintype.card_sigma]
  calc
    (∑ x : Fp, Fintype.card {y : Fp // curve.Nonsingular x y}) + 1 ≤
        (∑ _x : Fp, 2) + 1 :=
      Nat.add_le_add_right (Finset.sum_le_sum fun x _ => by
        simpa only [Nat.card_eq_fintype_card] using ordinate_card_le_two x) 1
    _ = 2 * fieldPrime + 1 := by simp [Fp, ZMod.card, Nat.mul_comm]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- A checked cubic-residue obstruction for the only possible affine
points of order two. Powers in `ZMod` use modular exponentiation. -/
theorem negative_seven_cubic_obstruction :
    (-7 : Fp) ^ ((fieldPrime - 1) / 3) ≠ 1 := by
  decide +kernel

theorem cube_ne_negative_seven (x : Fp) : x ^ 3 ≠ -7 := by
  intro equation
  have seven : (7 : Fp) ≠ 0 := by decide +kernel
  have nonzero : x ≠ 0 := by
    intro zero
    have bad : (0 : Fp) = -7 := by simpa [zero] using equation
    exact (neg_ne_zero.mpr seven) bad.symm
  have exponent : 3 * ((fieldPrime - 1) / 3) = fieldPrime - 1 := by decide +kernel
  apply negative_seven_cubic_obstruction
  rw [← equation, ← pow_mul, exponent]
  exact ZMod.pow_card_sub_one_eq_one nonzero

theorem two_nsmul_eq_zero_iff (point : Point) : 2 • point = 0 ↔ point = 0 := by
  constructor
  · intro doubled
    have negSelf : -point = point := by
      apply neg_eq_iff_add_eq_zero.mpr
      simpa only [two_nsmul] using doubled
    cases point with
    | zero => rfl
    | some x y valid =>
      have sameCoordinates := congrArg coordinates negSelf
      rw [coordinates_neg] at sameCoordinates
      have negY : -y = y := by
        simpa only [coordinates, Option.map_some, Option.some.injEq, Prod.mk.injEq,
          true_and] using sameCoordinates
      have twiceY : (2 : Fp) * y = 0 := by linear_combination -negY
      have two : (2 : Fp) ≠ 0 := by decide +kernel
      have zeroY : y = 0 := (mul_eq_zero.mp twiceY).resolve_left two
      have equation := (nonsingular_iff x y).mp valid
      have cube : x ^ 3 = -7 := by
        rw [zeroY, zero_pow (by decide : 2 ≠ 0)] at equation
        linear_combination -equation
      exact (cube_ne_negative_seven x cube).elim
  · rintro rfl
    exact nsmul_zero _

theorem two_not_dvd_point_card : ¬2 ∣ Fintype.card Point := by
  intro divides
  obtain ⟨point, order⟩ := exists_prime_addOrderOf_dvd_card (G := Point) 2 divides
  have doubled : 2 • point = 0 := by
    rw [← order]
    exact addOrderOf_nsmul_eq_zero point
  have zero := (two_nsmul_eq_zero_iff point).mp doubled
  simp [zero] at order

theorem point_card_eq_scalarOrder : Fintype.card Point = scalarOrder := by
  have divides : scalarOrder ∣ Fintype.card Point := by
    rw [← generator_order]
    exact addOrderOf_dvd_card
  obtain ⟨cofactor, cardinality⟩ := divides
  have positive : 0 < scalarOrder := by decide +kernel
  have bound : 2 * fieldPrime + 1 < 3 * scalarOrder := by decide +kernel
  have small : cofactor < 3 := by
    apply (Nat.mul_lt_mul_left positive).mp
    rw [← cardinality, Nat.mul_comm scalarOrder 3]
    exact point_card_le.trans_lt bound
  have nonzero : cofactor ≠ 0 := by
    intro zero
    rw [zero, Nat.mul_zero] at cardinality
    exact Fintype.card_ne_zero cardinality
  have possibilities : cofactor = 1 ∨ cofactor = 2 := by omega
  rcases possibilities with one | two
  · simpa [one] using cardinality
  · have even : 2 ∣ Fintype.card Point := by
      rw [cardinality, two]
      exact dvd_mul_left 2 scalarOrder
    exact (two_not_dvd_point_card even).elim

theorem point_natCard_eq_scalarOrder : Nat.card Point = scalarOrder := by
  rw [Nat.card_eq_fintype_card, point_card_eq_scalarOrder]

theorem scalarOrder_nsmul (point : Point) : scalarOrder • point = 0 := by
  rw [← point_card_eq_scalarOrder]
  exact card_nsmul_eq_zero

/-- Scalar multiplication is defined on every curve point because the
whole curve group, not merely the standard generator, has prime order. -/
instance pointScalarModule : Module (ZMod scalarOrder) Point :=
  AddCommGroup.zmodModule scalarOrder_nsmul

end PQSBImprove.Curve
