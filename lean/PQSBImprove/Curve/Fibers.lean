/- Concrete reduced-x fibers and the upstream secp256k1 curve-data interface. -/
module
public import PQSBImprove.Curve.Soundness

@[expose] public section
namespace PQSBImprove.Curve
open Encoding

set_option maxRecDepth 8192

/-- The nonzero affine points with this exact coordinate-field x value. -/
noncomputable def affineFiber (x : Fp) : Finset Point := by
  classical
  exact Finset.univ.filter (fun point => ∃ y valid,
    point = WeierstrassCurve.Affine.Point.some x y valid)

theorem mem_affineFiber (x : Fp) (point : Point) :
    point ∈ affineFiber x ↔ ∃ y valid,
      point = WeierstrassCurve.Affine.Point.some x y valid := by
  classical
  simp [affineFiber]

attribute [local irreducible] affineFiber

theorem affineFiber_card_le_two (x : Fp) : (affineFiber x).card ≤ 2 := by
  classical
  by_cases nonempty : (affineFiber x).Nonempty
  · obtain ⟨root, belongs⟩ := nonempty
    obtain ⟨y, valid, rfl⟩ := (mem_affineFiber x root).mp belongs
    apply le_trans (Finset.card_le_card (t := {WeierstrassCurve.Affine.Point.some x y valid,
      -WeierstrassCurve.Affine.Point.some x y valid}) ?_) Finset.card_le_two
    intro point member
    obtain ⟨y', valid', rfl⟩ := (mem_affineFiber x point).mp member
    simpa only [Finset.mem_insert, Finset.mem_singleton] using
      (WeierstrassCurve.Affine.Point.X_eq_iff (h₁ := valid') (h₂ := valid)).mp rfl
  · rw [Finset.not_nonempty_iff_eq_empty.mp nonempty]
    simp

theorem fieldPrime_lt_twice_scalarOrder : fieldPrime < 2 * scalarOrder := by decide +kernel
theorem scalarOrder_le_fieldPrime : scalarOrder ≤ fieldPrime := by decide +kernel

/-- A reduced coordinate has at most two canonical coordinate-field lifts. -/
theorem field_val_lifts {x : Fp} {reduced : ZMod scalarOrder}
    (same : (x.val : ZMod scalarOrder) = reduced) :
    x.val = reduced.val ∨ x.val = reduced.val + scalarOrder := by
  have modulus : x.val % scalarOrder = reduced.val := by
    simpa only [ZMod.val_natCast] using congrArg ZMod.val same
  have bound : x.val < 2 * scalarOrder := x.val_lt.trans fieldPrime_lt_twice_scalarOrder
  have quotient : x.val / scalarOrder < 2 := by
    apply (Nat.div_lt_iff_lt_mul (by decide : 0 < scalarOrder)).mpr
    simpa only [Nat.mul_comm] using bound
  have values : x.val / scalarOrder = 0 ∨ x.val / scalarOrder = 1 :=
    Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.le_of_lt_succ quotient)
  have decomposition := Nat.mod_add_div x.val scalarOrder
  rcases values with zero | one
  · left
    simpa only [modulus, zero, Nat.mul_zero, Nat.add_zero] using decomposition.symm
  · right
    simpa only [modulus, one, Nat.mul_one] using decomposition.symm

/-- Include the second coordinate lift only below the exact threshold p-n. -/
noncomputable def reducedFiber (reduced : ZMod scalarOrder) : Finset Point :=
  affineFiber (reduced.val : Fp) ∪
    if reduced.val < fieldPrime - scalarOrder then
      affineFiber ((reduced.val + scalarOrder : Nat) : Fp)
    else ∅

theorem mem_reducedFiber {point : Point} (nonzero : point ≠ 0) :
    point ∈ reducedFiber (xcoord point) := by
  classical
  cases point with
  | zero => exact (nonzero rfl).elim
  | some x y valid =>
    let reduced : ZMod scalarOrder := x.val
    change WeierstrassCurve.Affine.Point.some x y valid ∈ reducedFiber reduced
    have exactMember : WeierstrassCurve.Affine.Point.some x y valid ∈ affineFiber x :=
      (mem_affineFiber x _).mpr ⟨y, valid, rfl⟩
    rcases field_val_lifts (x := x) (reduced := reduced) rfl with first | second
    · apply Finset.mem_union_left
      have cast : (reduced.val : Fp) = x := by rw [← first, ZMod.natCast_zmod_val]
      rw [cast]
      exact exactMember
    · have below : reduced.val < fieldPrime - scalarOrder := by
        have bound := x.val_lt
        have order := scalarOrder_le_fieldPrime
        omega
      apply Finset.mem_union_right
      rw [ite_eq_left below]
      have cast : ((reduced.val + scalarOrder : Nat) : Fp) = x := by
        rw [← second, ZMod.natCast_zmod_val]
      rw [cast]
      exact exactMember

theorem reducedFiber_card (reduced : ZMod scalarOrder) :
    (reducedFiber reduced).card ≤ if reduced.val < fieldPrime - scalarOrder then 4 else 2 := by
  classical
  unfold reducedFiber
  split
  · have unionBound := Finset.card_union_le
      (affineFiber (reduced.val : Fp)) (affineFiber ((reduced.val + scalarOrder : Nat) : Fp))
    have first := affineFiber_card_le_two (reduced.val : Fp)
    have second := affineFiber_card_le_two ((reduced.val + scalarOrder : Nat) : Fp)
    omega
  · simpa only [Finset.union_empty] using affineFiber_card_le_two (reduced.val : Fp)

/-- The concrete curve discharges all fields of upstream's counting interface. -/
noncomputable def curveData : PQSB.CurveData scalarOrder Point where
  G := generator
  G_ne_zero := generator_ne_zero
  xc := xcoord
  xc_neg := xcoord_neg
  c := fieldPrime - scalarOrder
  fib := reducedFiber
  mem_fib := fun _ nonzero => mem_reducedFiber nonzero
  card_fib := reducedFiber_card

theorem curveData_threshold : curveData.c = PQSB.secpP - PQSB.secpQ := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- The standard generator's half has the exact short x-coordinate used upstream. -/
theorem curveData_r_val : curveData.r.val = PQSB.secpR := by
  change (xcoord ((2⁻¹ : ZMod scalarOrder) • generator)).val = PQSB.secpR
  decide +kernel

theorem curveData_r_ne_zero : curveData.r ≠ 0 := by
  intro zero
  have positive := PQSB.secpR_pos
  have value := curveData_r_val
  rw [zero, ZMod.val_zero] at value
  omega

theorem curveData_r_ge_threshold : curveData.c ≤ curveData.r.val := by
  rw [curveData_threshold, curveData_r_val]
  exact PQSB.secpR_ge.1

theorem curveData_neg_r_ge_threshold : curveData.c ≤ (-curveData.r).val := by
  rw [ZMod.neg_val, ite_eq_right curveData_r_ne_zero, curveData_r_val, curveData_threshold]
  exact PQSB.secpR_ge.2

theorem fiber_half_generator (point : Point) (nonzero : point ≠ 0)
    (same : xcoord point = curveData.r) : point = curveData.R ∨ point = -curveData.R :=
  curveData.fiber_r PQSB.secpQ_ne_two curveData_r_ge_threshold point nonzero same

end PQSBImprove.Curve
