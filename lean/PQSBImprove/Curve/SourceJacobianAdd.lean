/- Field-level refinement of pinned qsb2/ecc.py:50-76. These are the
source's complete Jacobian and mixed-affine addition branches. The raw
generic formula is a scaled Mathlib representative, not coordinate-equal
to Mathlib's choice. No Python integer/runtime equivalence is asserted. -/
import PQSBImprove.Curve.SourceJacobian

namespace PQSBImprove.Curve.SourceJacobianAdd
open WeierstrassCurve SourceJacobian
open scoped WeierstrassCurve.Jacobian

def horizontal (point other : Coordinates) : Fp :=
  other 0 * point 2 ^ 2 - point 0 * other 2 ^ 2

def vertical (point other : Coordinates) : Fp :=
  other 1 * point 2 ^ 3 - point 1 * other 2 ^ 3

def formulaX (point other : Coordinates) : Fp :=
  vertical point other ^ 2 - horizontal point other ^ 3 -
    2 * (point 0 * other 2 ^ 2) * horizontal point other ^ 2

/-- The nonexceptional source formula, with repeated multiplications
written as powers; its evaluation order has no field-level effect. -/
def formula (point other : Coordinates) : Coordinates :=
  ![formulaX point other,
    vertical point other * (point 0 * other 2 ^ 2 * horizontal point other ^ 2 - formulaX point other) -
      point 1 * other 2 ^ 3 * horizontal point other ^ 3,
    horizontal point other * point 2 * other 2]

def add (point other : Coordinates) : Coordinates :=
  if point 2 = 0 then other
  else if other 2 = 0 then point
  else if horizontal point other = 0 then
    if vertical point other = 0 then double point else infinity
  else formula point other

theorem formulaX_scaled (point other : Coordinates)
    (pointValid : jacobian.Equation point) (otherValid : jacobian.Equation other) :
    formulaX point other = (point 2 * other 2) ^ 2 * jacobian.addX point other := by
  have equation := Jacobian.addX_eq' pointValid otherValid
  simp only [show jacobian.a₁ = 0 from rfl, show jacobian.a₂ = 0 from rfl,
    zero_mul, add_zero, sub_zero] at equation
  unfold formulaX horizontal vertical
  unfold Jacobian.addZ at equation
  linear_combination -equation

/-- The source's representative rescales Mathlib's generic sum by -Z1*Z2.
This scalar is nonzero in the only branch where the source uses it. -/
theorem formula_eq (point other : Coordinates)
    (pointValid : jacobian.Equation point) (otherValid : jacobian.Equation other) :
    formula point other = -(point 2 * other 2) • jacobian.addXYZ point other := by
  have xeq := formulaX_scaled point other pointValid otherValid
  have yeq := Jacobian.negAddY_eq' (W' := jacobian) point other
  funext index
  fin_cases index
  · change formulaX point other = (-(point 2 * other 2)) ^ 2 * jacobian.addX point other
    rw [neg_sq]
    exact xeq
  · change vertical point other * (point 0 * other 2 ^ 2 * horizontal point other ^ 2 - formulaX point other) -
      point 1 * other 2 ^ 3 * horizontal point other ^ 3 =
        (-(point 2 * other 2)) ^ 3 * jacobian.addY point other
    have yNeg : jacobian.addY point other = -jacobian.negAddY point other := by
      simp [Jacobian.addY, Jacobian.negY, jacobian, curve]
    rw [yNeg, xeq]
    unfold horizontal vertical
    unfold Jacobian.addZ at yeq
    linear_combination -yeq
  · change horizontal point other * point 2 * other 2 = -(point 2 * other 2) * Jacobian.addZ point other
    unfold horizontal Jacobian.addZ
    ring

theorem horizontal_zero (point other : Coordinates) :
    horizontal point other = 0 ↔ point 0 * other 2 ^ 2 = other 0 * point 2 ^ 2 := by
  rw [horizontal, sub_eq_zero, eq_comm]

theorem vertical_zero (point other : Coordinates) :
    vertical point other = 0 ↔ point 1 * other 2 ^ 3 = other 1 * point 2 ^ 3 := by
  rw [vertical, sub_eq_zero, eq_comm]

theorem formula_refines (point other : Coordinates)
    (pointValid : jacobian.Nonsingular point) (otherValid : jacobian.Nonsingular other)
    (pointNonzero : point 2 ≠ 0) (otherNonzero : other 2 ≠ 0)
    (different : horizontal point other ≠ 0) :
    jacobian.Nonsingular (formula point other) ∧
      decode (formula point other) = decode point + decode other := by
  have hx := (horizontal_zero point other).not.mp different
  have notEquiv := Jacobian.not_equiv_of_X_ne hx
  have scale : IsUnit (-(point 2 * other 2)) := (neg_ne_zero.mpr (mul_ne_zero pointNonzero otherNonzero)).isUnit
  rw [formula_eq point other pointValid.1 otherValid.1, ← Jacobian.add_of_not_equiv notEquiv]
  constructor
  · exact (Jacobian.nonsingular_smul _ scale).mpr (Jacobian.nonsingular_add pointValid otherValid)
  · unfold decode
    rw [Jacobian.Point.toAffine_smul _ scale]
    exact Jacobian.Point.toAffine_add pointValid otherValid

/-- All exceptional source branches preserve validity and the exact affine
group sum: either infinity input, equal points, opposite points, or the
generic addition formula. -/
theorem add_refines (point other : Coordinates)
    (pointValid : jacobian.Nonsingular point) (otherValid : jacobian.Nonsingular other) :
    jacobian.Nonsingular (add point other) ∧
      decode (add point other) = decode point + decode other := by
  unfold add
  by_cases pointZero : point 2 = 0
  · rw [ite_eq_left pointZero]
    refine ⟨otherValid, ?_⟩
    unfold decode
    rw [Jacobian.Point.toAffine_of_Z_eq_zero pointZero, zero_add]
  · rw [ite_eq_right pointZero]
    by_cases otherZero : other 2 = 0
    · rw [ite_eq_left otherZero]
      refine ⟨pointValid, ?_⟩
      unfold decode
      rw [Jacobian.Point.toAffine_of_Z_eq_zero otherZero, add_zero]
    · rw [ite_eq_right otherZero]
      by_cases sameX : horizontal point other = 0
      · rw [ite_eq_left sameX]
        have hx := (horizontal_zero point other).mp sameX
        by_cases sameY : vertical point other = 0
        · rw [ite_eq_left sameY]
          have equivalent := Jacobian.equiv_of_X_eq_of_Y_eq pointZero otherZero hx ((vertical_zero point other).mp sameY)
          refine ⟨double_nonsingular point pointValid, ?_⟩
          rw [double_correct point pointValid]
          exact congrArg (fun value => decode point + value) (Jacobian.Point.toAffine_of_equiv equivalent)
        · rw [ite_eq_right sameY]
          have hy := (vertical_zero point other).not.mp sameY
          refine ⟨Jacobian.nonsingular_zero, ?_⟩
          have addition := Jacobian.Point.toAffine_add pointValid otherValid
          rw [Jacobian.add_of_Y_ne pointValid.1 otherValid.1 pointZero otherZero hx hy,
            Jacobian.Point.toAffine_smul _ (Jacobian.isUnit_addU_of_Y_ne pointZero otherZero hy)] at addition
          exact addition
      · rw [ite_eq_right sameX]
        exact formula_refines point other pointValid otherValid pointZero otherZero sameX

def fromAffine (point : Fp × Fp) : Coordinates := ![point.1, point.2, 1]

/-- Source `_jadd_affine`, whose second input is always a finite point. -/
def addAffine (point : Coordinates) (other : Fp × Fp) : Coordinates :=
  if point 2 = 0 then fromAffine other
  else
    let h := other.1 * point 2 ^ 2 - point 0
    let r := other.2 * point 2 ^ 3 - point 1
    if h = 0 then
      if r = 0 then double point else infinity
    else
      let x := r ^ 2 - h ^ 3 - 2 * point 0 * h ^ 2
      ![x, r * (point 0 * h ^ 2 - x) - point 1 * h ^ 3, h * point 2]

theorem addAffine_eq (point : Coordinates) (other : Fp × Fp) :
    addAffine point other = add point (fromAffine other) := by
  simp [addAffine, add, fromAffine, horizontal, vertical, formula, formulaX]

theorem addAffine_refines (point : Coordinates) (other : Fp × Fp)
    (pointValid : jacobian.Nonsingular point)
    (otherValid : jacobian.Nonsingular (fromAffine other)) :
    jacobian.Nonsingular (addAffine point other) ∧
      decode (addAffine point other) = decode point + decode (fromAffine other) := by
  rw [addAffine_eq]
  exact add_refines point (fromAffine other) pointValid otherValid

/-- The literal sequence of field assignments in `ecc._jadd`. -/
def sourceAdd (point other : Coordinates) : Coordinates :=
  if point 2 = 0 then other
  else if other 2 = 0 then point
  else
    let z1z1 := point 2 * point 2
    let z2z2 := other 2 * other 2
    let u1 := point 0 * z2z2
    let s1 := point 1 * other 2 * z2z2
    let h := other 0 * z1z1 - u1
    let r := other 1 * point 2 * z1z1 - s1
    if h = 0 then
      if r = 0 then double point else infinity
    else
      let hh := h * h
      let hhh := h * hh
      let v := u1 * hh
      let x := r * r - hhh - 2 * v
      ![x, r * (v - x) - s1 * hhh, h * point 2 * other 2]

theorem sourceAdd_eq (point other : Coordinates) : sourceAdd point other = add point other := by
  simp [sourceAdd, add, horizontal, vertical, formula, formulaX, pow_succ, mul_assoc]

/-- The literal sequence of field assignments in `ecc._jadd_affine`. -/
def sourceAddAffine (point : Coordinates) (other : Fp × Fp) : Coordinates :=
  if point 2 = 0 then fromAffine other
  else
    let z1z1 := point 2 * point 2
    let h := other.1 * z1z1 - point 0
    let r := other.2 * point 2 * z1z1 - point 1
    if h = 0 then
      if r = 0 then double point else infinity
    else
      let hh := h * h
      let hhh := h * hh
      let v := point 0 * hh
      let x := r * r - hhh - 2 * v
      ![x, r * (v - x) - point 1 * hhh, h * point 2]

theorem sourceAddAffine_eq (point : Coordinates) (other : Fp × Fp) :
    sourceAddAffine point other = addAffine point other := by
  simp [sourceAddAffine, addAffine, pow_succ, mul_assoc]

theorem sourceAdd_refines (point other : Coordinates)
    (pointValid : jacobian.Nonsingular point) (otherValid : jacobian.Nonsingular other) :
    jacobian.Nonsingular (sourceAdd point other) ∧
      decode (sourceAdd point other) = decode point + decode other := by
  rw [sourceAdd_eq]
  exact add_refines point other pointValid otherValid

theorem sourceAddAffine_refines (point : Coordinates) (other : Fp × Fp)
    (pointValid : jacobian.Nonsingular point)
    (otherValid : jacobian.Nonsingular (fromAffine other)) :
    jacobian.Nonsingular (sourceAddAffine point other) ∧
      decode (sourceAddAffine point other) = decode point + decode (fromAffine other) := by
  rw [sourceAddAffine_eq]
  exact addAffine_refines point other pointValid otherValid

end PQSBImprove.Curve.SourceJacobianAdd
