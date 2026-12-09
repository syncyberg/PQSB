/- Source-shaped compressed-point lifting: integer range, modular powers,
square check and parity selection. All inverse-free modular powers denote
mathematical pow semantics; no Python VM correspondence is asserted. The
nonzero root is derived from the concrete curve's absence of two-torsion,
so the source P-y branch is canonical without an extra caller premise. -/
import PQSBImprove.Curve.SourceIntegerMul

namespace PQSBImprove.Curve.SourceIntegerLift
open SourceIntegerArithmetic SourceIntegerInverse WeierstrassCurve

abbrev Affine := Int × Int

def powMod (base : Int) (exponent : Nat) : Int := reduce (base ^ exponent)
def square (x : Int) : Int := reduce (powMod x 3 + 7)
def root (x : Int) : Int := powMod (square x) ((fieldPrime + 1) / 4)
def selected (y : Int) (odd : Bool) : Int :=
  if y.toNat % 2 = odd.toNat then y else (fieldPrime : Int) - y

def liftX (x : Int) (odd : Bool := false) : Option Affine :=
  if 0 ≤ x ∧ x < (fieldPrime : Int) then
    let y := root x
    if reduce (y * y) = square x then some (x, selected y odd) else none
  else none

@[simp] theorem powMod_cast (base : Int) (exponent : Nat) :
    (powMod base exponent : Fp) = (base : Fp) ^ exponent := by simp [powMod]

@[simp] theorem square_cast (x : Int) : (square x : Fp) = (x : Fp) ^ 3 + 7 := by simp [square]

@[simp] theorem root_cast (x : Int) :
    (root x : Fp) = ((x : Fp) ^ 3 + 7) ^ ((fieldPrime + 1) / 4) := by simp [root]

theorem root_range (x : Int) : 0 ≤ root x ∧ root x < (fieldPrime : Int) := reduce_range _

theorem parity_mask (y : Int) : y.toNat &&& 1 = y.toNat % 2 :=
  Nat.and_two_pow_sub_one_eq_mod y.toNat 1

theorem checked_square {x : Int} (checked : reduce (root x * root x) = square x) :
    (root x : Fp) ^ 2 = (x : Fp) ^ 3 + 7 := by
  have casted := congrArg (fun value : Int => (value : Fp)) checked
  simpa only [reduce_cast, Int.cast_mul, square_cast, pow_two] using casted

theorem checked_positive {x : Int} (checked : reduce (root x * root x) = square x) :
    0 < root x := by
  have equation := checked_square checked
  have nonzero : root x ≠ 0 := by
    intro zero
    rw [zero, Int.cast_zero, zero_pow (by decide : 2 ≠ 0)] at equation
    exact cube_ne_negative_seven (x : Fp) (by linear_combination -equation)
  have range := root_range x
  omega

theorem selected_properties (y : Int) (odd : Bool)
    (range : 0 < y ∧ y < (fieldPrime : Int)) :
    (0 ≤ selected y odd ∧ selected y odd < (fieldPrime : Int)) ∧
      (selected y odd).toNat % 2 = odd.toNat ∧
      (selected y odd : Fp) ^ 2 = (y : Fp) ^ 2 := by
  have yNat : (y.toNat : Int) = y := Int.toNat_of_nonneg (by omega)
  have modulus : fieldPrime % 2 = 1 := by have known := fieldPrime_mod_four; omega
  have oddBound : odd.toNat < 2 := by cases odd <;> decide
  unfold selected
  split
  next same => exact ⟨⟨by omega, range.2⟩, same, rfl⟩
  next different =>
    have positive : 0 ≤ (fieldPrime : Int) - y := by omega
    have otherNat := Int.toNat_of_nonneg positive
    refine ⟨⟨positive, by omega⟩, by omega, ?_⟩
    simp only [Int.cast_sub, Int.cast_natCast, ZMod.natCast_self, zero_sub, neg_sq]

def encoded (value : Affine) : Curve.Coordinates := ⟨value.1.toNat, value.2.toNat⟩

theorem encoded_valid (value : Affine) (range : AffineCanonical value)
    (equation : (value.2 : Fp) ^ 2 = (value.1 : Fp) ^ 3 + 7) : (encoded value).Valid := by
  have xNat : (value.1.toNat : Int) = value.1 := Int.toNat_of_nonneg range.1.1
  have yNat : (value.2.toNat : Int) = value.2 := Int.toNat_of_nonneg range.2.1
  have xUpper := range.1.2
  have yUpper := range.2.2
  change value.1.toNat < fieldPrime ∧ value.2.toNat < fieldPrime ∧ _
  refine ⟨by omega, by omega, ?_⟩
  apply (ZMod.natCast_eq_natCast_iff' _ _ fieldPrime).mp
  simp only [encoded, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat]
  change (value.2.toNat : Fp) ^ 2 = (value.1.toNat : Fp) ^ 3 + 7
  have xc : (value.1.toNat : Fp) = (value.1 : Fp) := by simpa only [Int.cast_natCast] using congrArg (fun integer : Int => (integer : Fp)) xNat
  have yc : (value.2.toNat : Fp) = (value.2 : Fp) := by simpa only [Int.cast_natCast] using congrArg (fun integer : Int => (integer : Fp)) yNat
  rw [xc, yc]
  exact equation

/-- A successful source result supplies the exact input x, canonical
coordinates, curve equation and requested parity. -/
theorem liftX_sound {x : Int} {odd : Bool} {value : Affine}
    (returned : liftX x odd = some value) :
    value.1 = x ∧ AffineCanonical value ∧ (encoded value).Valid ∧
      value.2.toNat % 2 = odd.toNat := by
  unfold liftX at returned
  split at returned
  next inRange =>
    dsimp only at returned
    split at returned
    next checked =>
      cases returned
      have properties := selected_properties (root x) odd ⟨checked_positive checked, (root_range x).2⟩
      have range : AffineCanonical (x, selected (root x) odd) := ⟨inRange, properties.1⟩
      exact ⟨rfl, range, encoded_valid _ range (properties.2.2.trans (checked_square checked)), properties.2.1⟩
    next => contradiction
  next => contradiction

/-- Existing concrete curve coordinates force the actual source exponent
candidate to pass its square test. No square-root correctness is assumed. -/
theorem root_checked (x y : Int) (range : AffineCanonical (x, y))
    (equation : (y : Fp) ^ 2 = (x : Fp) ^ 3 + 7) : reduce (root x * root x) = square x := by
  have valid := encoded_valid (x, y) range equation
  have standard := compressed_root_square valid.2.2
  have xc : (x.toNat : Fp) = (x : Fp) := by
    simpa only [Int.cast_natCast] using congrArg (fun integer : Int => (integer : Fp))
      (Int.toNat_of_nonneg range.1.1)
  have yc : (y.toNat : Fp) = (y : Fp) := by
    simpa only [Int.cast_natCast] using congrArg (fun integer : Int => (integer : Fp))
      (Int.toNat_of_nonneg range.2.1)
  simp only [encoded] at standard
  simp only [Nat.powMod_def, ZMod.natCast_mod, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat,
    xc, yc] at standard
  apply canonical_eq fieldPrime _ _ (reduce_range _) (reduce_range _)
  simp only [reduce_cast, Int.cast_mul, root_cast, Int.cast_add, Int.cast_ofNat, powMod_cast]
  simpa only [pow_two] using standard.trans equation

/-- The actual returned point is unique at its canonical x and parity. -/
theorem encoded_unique (left right : Curve.Coordinates) (leftValid : left.Valid)
    (rightValid : right.Valid) (sameX : left.x = right.x) (parity : left.y % 2 = right.y % 2) :
    left = right := by
  have ly := compressedY_eq (header := UInt8.ofNat (left.y % 2)) leftValid.2.1 leftValid.2.2
    (by simp)
  have ry := compressedY_eq (header := UInt8.ofNat (left.y % 2)) rightValid.2.1 rightValid.2.2
    (by simp [parity])
  have sameY : left.y = right.y := ly.symm.trans (sameX ▸ ry)
  cases left
  cases right
  simp_all

theorem liftX_complete (x y : Int) (range : AffineCanonical (x, y))
    (equation : (y : Fp) ^ 2 = (x : Fp) ^ 3 + 7)
    (odd : Bool) (parity : y.toNat % 2 = odd.toNat) : liftX x odd = some (x, y) := by
  have checked := root_checked x y range equation
  have actual : liftX x odd = some (x, selected (root x) odd) := by
    simp only [liftX, ite_eq_left range.1, ite_eq_left checked]
  have sound := liftX_sound actual
  have target := encoded_valid (x, y) range equation
  have same := encoded_unique _ _ sound.2.2.1 target rfl (sound.2.2.2.trans parity.symm)
  have sameY := congrArg Curve.Coordinates.y same
  have aNat := Int.toNat_of_nonneg sound.2.1.2.1
  have bNat := Int.toNat_of_nonneg range.2.1
  have equality : selected (root x) odd = y := by
    dsimp only [encoded] at sameY
    omega
  simpa only [equality] using actual

end PQSBImprove.Curve.SourceIntegerLift
