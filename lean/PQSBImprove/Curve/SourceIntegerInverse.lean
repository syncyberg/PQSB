/- Mathematical semantics of successful modular `pow(a % m, -1, m)`
and the pinned qsb2/ecc.py `_affine` assignments. The canonical inverse
is proved unique from the multiplication equation, rather than supplied
as a correctness premise. This does not verify the Python VM's pow code. -/
import PQSBImprove.Curve.SourceIntegerArithmetic

namespace PQSBImprove.Curve.SourceIntegerInverse
open SourceIntegerArithmetic

section Prime
variable (modulus : Nat) [Fact modulus.Prime]

/-- The unique canonical mathematical modular inverse on nonzero residues.
Zero is totalized internally; callers prove it cannot reach source pow. -/
def inverse (value : Int) : Int := ((value : ZMod modulus)⁻¹).val

theorem inverse_range (value : Int) :
    0 ≤ inverse modulus value ∧ inverse modulus value < (modulus : Int) := by
  exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (ZMod.val_lt _)⟩

@[simp] theorem inverse_cast (value : Int) :
    (inverse modulus value : ZMod modulus) = (value : ZMod modulus)⁻¹ := by
  simp [inverse]

theorem canonical_eq (left right : Int)
    (leftRange : 0 ≤ left ∧ left < (modulus : Int))
    (rightRange : 0 ≤ right ∧ right < (modulus : Int))
    (equal : (left : ZMod modulus) = (right : ZMod modulus)) : left = right := by
  rw [ZMod.intCast_eq_intCast_iff', Int.emod_eq_of_lt leftRange.1 leftRange.2,
    Int.emod_eq_of_lt rightRange.1 rightRange.2] at equal
  exact equal

theorem inverse_spec (value : Int) (nonzero : (value : ZMod modulus) ≠ 0) :
    (value * inverse modulus value) % (modulus : Int) = 1 := by
  apply canonical_eq modulus
  · exact ⟨Int.emod_nonneg _ (by exact_mod_cast (Fact.out : modulus.Prime).ne_zero),
      Int.emod_lt_of_pos _ (by exact_mod_cast (Fact.out : modulus.Prime).pos)⟩
  · exact ⟨by omega, by exact_mod_cast (Fact.out : modulus.Prime).one_lt⟩
  · simp [ZMod.intCast_mod, nonzero]

/-- A canonical integer satisfying the modular multiplication equation is
exactly the chosen inverse; there is no alternative trusted inverse. -/
theorem inverse_unique (value candidate : Int)
    (range : 0 ≤ candidate ∧ candidate < (modulus : Int))
    (equation : (value * candidate) % (modulus : Int) = 1) :
    candidate = inverse modulus value := by
  apply canonical_eq modulus _ _ range (inverse_range modulus value)
  rw [inverse_cast]
  have product : (value : ZMod modulus) * (candidate : ZMod modulus) = 1 := by
    have equality := congrArg (fun integer : Int => (integer : ZMod modulus)) equation
    simpa only [ZMod.intCast_mod, Int.cast_mul, Int.cast_one] using equality
  exact (ZMod.inv_eq_of_mul_eq_one modulus _ _ product).symm

end Prime

abbrev castAffine (point : Int × Int) : Fp × Fp := ((point.1 : Fp), (point.2 : Fp))

/-- The source `_affine`, including its raw integer infinity test and every
modular assignment after the single mathematical inverse. -/
def affine (point : Coordinates) : Option (Int × Int) :=
  if point 2 = 0 then none
  else
    let zi := inverse fieldPrime (point 2)
    let zz := reduce (zi * zi)
    some (reduce (point 0 * zz), reduce (point 1 * zz * zi))

theorem affine_canonical (point : Coordinates) (result : Int × Int)
    (returned : affine point = some result) : AffineCanonical result := by
  unfold affine at returned
  split at returned
  · contradiction
  · cases returned
    exact ⟨reduce_range _, reduce_range _⟩

theorem affine_inverse_valid (point : Coordinates) (canonical : Canonical point)
    (nonzero : point 2 ≠ 0) :
    (point 2 * inverse fieldPrime (point 2)) % (fieldPrime : Int) = 1 := by
  exact inverse_spec fieldPrime _ ((cast_zero_iff _ (canonical 2)).not.mpr nonzero)

theorem affine_cast (point : Coordinates) (canonical : Canonical point) :
    (affine point).map castAffine = SourceJacobian.affine (cast point) := by
  unfold affine SourceJacobian.affine
  simp only [SourceIntegerArithmetic.cast, cast_zero_iff _ (canonical 2)]
  split
  · rfl
  · simp [castAffine]

theorem affine_refines (point : Coordinates) (canonical : Canonical point)
    (valid : SourceJacobian.jacobian.Nonsingular (cast point)) :
    (affine point).map castAffine = Curve.coordinates (SourceJacobian.decode (cast point)) := by
  rw [affine_cast point canonical, SourceJacobian.affine_eq _ valid]

end PQSBImprove.Curve.SourceIntegerInverse
