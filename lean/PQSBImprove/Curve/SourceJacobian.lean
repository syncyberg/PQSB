/- Field-level refinement of the pinned qsb2/ecc.py Jacobian formulas.
The coordinates follow the source's X/Z^2, Y/Z^3 convention and Z=0
infinity branch. This is an algebraic refinement, not a theorem about
Python integer execution, extraction, or a compiler. -/
module
public import PQSBImprove.Curve.Point
public import Mathlib.AlgebraicGeometry.EllipticCurve.Jacobian.Point

@[expose] public section
namespace PQSBImprove.Curve.SourceJacobian
open WeierstrassCurve

abbrev Coordinates := Fin 3 → Fp
abbrev jacobian : WeierstrassCurve.Jacobian Fp := curve.toJacobian

def infinity : Coordinates := ![1, 1, 0]

/-- Literal field operations of `ecc._jdbl`, including its infinity and
zero-y behavior without a separate exceptional-case implementation. -/
def double (point : Coordinates) : Coordinates :=
  let yy := point 1 * point 1
  let s := 4 * point 0 * yy
  let m := 3 * point 0 * point 0
  let x := m * m - 2 * s
  ![x, m * (s - x) - 8 * yy * yy, 2 * point 1 * point 2]

/-- The source's one-inversion affine conversion returns no coordinates
exactly on its infinity branch. -/
def affine (point : Coordinates) : Option (Fp × Fp) :=
  if point 2 = 0 then none
  else
    let zi := (point 2)⁻¹
    let zz := zi * zi
    some (point 0 * zz, point 1 * zz * zi)

noncomputable def decode (point : Coordinates) : Point :=
  Jacobian.Point.toAffine jacobian point

theorem double_eq (point : Coordinates) : double point = jacobian.dblXYZ point := by
  funext index
  fin_cases index <;>
    simp [double, Jacobian.dblXYZ, Jacobian.dblX, Jacobian.dblY,
      Jacobian.negDblY, Jacobian.dblZ, Jacobian.dblU_eq, Jacobian.negY,
      jacobian, curve, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two] <;> ring1

/-- The source-shaped doubling preserves the mathematical curve invariant. -/
theorem double_nonsingular (point : Coordinates) (valid : jacobian.Nonsingular point) :
    jacobian.Nonsingular (double point) := by
  rw [double_eq, ← Jacobian.add_self]
  exact Jacobian.nonsingular_add valid valid

/-- The exact optimized doubling has the affine group meaning used by the
concrete ECDSA verifier, for every valid input, including infinity. -/
theorem double_correct (point : Coordinates) (valid : jacobian.Nonsingular point) :
    decode (double point) = decode point + decode point := by
  unfold decode
  rw [double_eq, ← Jacobian.add_self]
  exact Jacobian.Point.toAffine_add valid valid

theorem affine_eq (point : Coordinates) (valid : jacobian.Nonsingular point) :
    affine point = Curve.coordinates (decode point) := by
  by_cases zero : point 2 = 0
  · rw [affine, ite_eq_left zero, decode, Jacobian.Point.toAffine_of_Z_eq_zero zero]
    rfl
  · rw [affine, ite_eq_right zero, decode, Jacobian.Point.toAffine_of_Z_ne_zero valid zero]
    change some (point 0 * ((point 2)⁻¹ * (point 2)⁻¹),
      point 1 * ((point 2)⁻¹ * (point 2)⁻¹) * (point 2)⁻¹) =
      some (point 0 / point 2 ^ 2, point 1 / point 2 ^ 3)
    simp only [div_eq_mul_inv]
    congr 2 <;> ring

end PQSBImprove.Curve.SourceJacobian
