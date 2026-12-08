/- Concrete secp256k1 points and the proved Mathlib affine group law.
The order of the entire point group is not assumed or proved in this module. -/
module
public import PQSBImprove.Curve.Field
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point

@[expose] public section
namespace PQSBImprove.Curve
open Encoding

def curve : WeierstrassCurve.Affine Fp := ⟨0, 0, 0, 0, 7⟩

abbrev Point := curve.Point

theorem equation_iff (x y : Fp) : curve.Equation x y ↔ y ^ 2 = x ^ 3 + 7 := by
  simp [WeierstrassCurve.Affine.equation_iff, curve]

/-- Every solution of the concrete equation is nonsingular. This is proved
from the characteristic and coefficients, without a curve-validity premise. -/
theorem nonsingular_of_equation {x y : Fp} (equation : y ^ 2 = x ^ 3 + 7) :
    curve.Nonsingular x y := by
  rw [WeierstrassCurve.Affine.nonsingular_iff']
  refine ⟨(equation_iff x y).mpr equation, ?_⟩
  simp only [curve, zero_mul, mul_zero, add_zero, zero_sub]
  have two : (2 : Fp) ≠ 0 := by decide +kernel
  have three : (3 : Fp) ≠ 0 := by decide +kernel
  have seven : (7 : Fp) ≠ 0 := by decide +kernel
  by_cases zero : x = 0
  · right
    apply mul_ne_zero two
    intro yZero
    have bad : (0 : Fp) = 7 := by simpa [zero, yZero] using equation
    exact seven bad.symm
  · exact Or.inl (neg_ne_zero.mpr (mul_ne_zero three (pow_ne_zero 2 zero)))

theorem nonsingular_iff (x y : Fp) : curve.Nonsingular x y ↔ y ^ 2 = x ^ 3 + 7 :=
  ⟨fun valid => (equation_iff x y).mp valid.1, nonsingular_of_equation⟩

theorem equation_of_nat {x y : Nat}
    (equation : y ^ 2 % fieldPrime = (x ^ 3 + 7) % fieldPrime) :
    (y : Fp) ^ 2 = (x : Fp) ^ 3 + 7 := by
  have cast := (ZMod.natCast_eq_natCast_iff' (y ^ 2) (x ^ 3 + 7) fieldPrime).mpr equation
  simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat] using cast

def ofCoordinates (x y : Nat)
    (equation : y ^ 2 % fieldPrime = (x ^ 3 + 7) % fieldPrime) : Point :=
  .some (x : Fp) (y : Fp) (nonsingular_of_equation (equation_of_nat equation))

def coordinates : Point → Option (Fp × Fp)
  | .zero => none
  | .some x y _ => some (x, y)

theorem coordinates_ofCoordinates (x y : Nat)
    (equation : y ^ 2 % fieldPrime = (x ^ 3 + 7) % fieldPrime) :
    coordinates (ofCoordinates x y equation) = some ((x : Fp), (y : Fp)) := rfl

theorem ofCoordinates_ne_zero (x y : Nat)
    (equation : y ^ 2 % fieldPrime = (x ^ 3 + 7) % fieldPrime) :
    ofCoordinates x y equation ≠ 0 :=
  WeierstrassCurve.Affine.Point.some_ne_zero _

theorem coordinates_equation {point : Point} {x y : Fp}
    (decoded : coordinates point = some (x, y)) : y ^ 2 = x ^ 3 + 7 := by
  cases point with
  | zero => simp [coordinates] at decoded
  | some a b valid =>
      cases decoded
      exact (nonsingular_iff _ _).mp valid

theorem coordinates_neg (point : Point) :
    coordinates (-point) = (coordinates point).map (fun xy => (xy.1, -xy.2)) := by
  cases point with
  | zero => rfl
  | some x y valid =>
      change some (x, curve.negY x y) = some (x, -y)
      simp [WeierstrassCurve.Affine.negY, curve]

/-- The affine x-coordinate reduced into the ECDSA scalar field. Infinity
receives zero only to make the map total; verification rejects infinity. -/
def xcoord : Point → ZMod scalarOrder
  | .zero => 0
  | .some x _ _ => x.val

theorem xcoord_neg (point : Point) : xcoord (-point) = xcoord point := by
  cases point <;> rfl

def generatorX : Nat := 0x79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798
def generatorY : Nat := 0x483ada7726a3c4655da4fbfc0e1108a8fd17b448a68554199c47d08ffb10d4b8

theorem generatorX_lt : generatorX < fieldPrime := by decide +kernel
theorem generatorY_lt : generatorY < fieldPrime := by decide +kernel

theorem generator_equation :
    generatorY ^ 2 % fieldPrime = (generatorX ^ 3 + 7) % fieldPrime := by decide +kernel

def generator : Point := ofCoordinates generatorX generatorY generator_equation

theorem generator_ne_zero : generator ≠ 0 := ofCoordinates_ne_zero _ _ _

theorem generator_coordinates : coordinates generator = some ((generatorX : Fp), (generatorY : Fp)) := rfl

end PQSBImprove.Curve
