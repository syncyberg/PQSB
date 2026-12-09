/- Literal integer `ecc.verify`: integer range rejection, modular inverse,
fixed-generator and arbitrary-point source loops, Jacobian addition and
canonical affine extraction. The exact equality retains the source range
guard, which a verifier over already-reduced field elements cannot recover.
Python execution and byte parsing are separate refinements. -/
import PQSBImprove.Curve.SourceIntegerMul

namespace PQSBImprove.Curve.SourceIntegerVerify
open Encoding SourceIntegerArithmetic SourceIntegerInverse WeierstrassCurve

abbrev Affine := Int × Int

def InRange (r s : Int) : Prop :=
  1 ≤ r ∧ r < (scalarOrder : Int) ∧ 1 ≤ s ∧ s < (scalarOrder : Int)

instance (r s : Int) : Decidable (InRange r s) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

def candidate (pub : Affine) (message r s : Int) : SourceIntegerArithmetic.Coordinates :=
  let w := inverse scalarOrder s
  let left := SourceIntegerGenerator.mulGenerator (SourceIntegerMul.reduced (message * w))
  let right := SourceIntegerWindow.mulPoint (SourceIntegerMul.reduced (r * w)) pub
  add left right

def check (result : Option Affine) (r : Int) : Bool :=
  match result with
  | none => false
  | some value => decide (value.1 % (scalarOrder : Int) = r)

/-- Pinned ecc.py169-175, retaining the raw integer signature range test. -/
def verify (pub : Option Affine) (message r s : Int) : Bool :=
  match pub with
  | none => false
  | some value =>
      if InRange r s then check (affine (candidate value message r s)) r else false

theorem candidate_correct (pub : Affine) (message r s : Int)
    (valid : SourceIntegerMul.Valid (some pub)) :
    Canonical (candidate pub message r s) ∧
      SourceJacobian.jacobian.Nonsingular (cast (candidate pub message r s)) ∧
      SourceJacobian.decode (cast (candidate pub message r s)) =
        ECDSA.verificationPoint generator (SourceIntegerMul.point (some pub))
          (message : ZMod scalarOrder) (r : ZMod scalarOrder) (s : ZMod scalarOrder) := by
  have input := valid pub rfl
  have left := SourceIntegerGenerator.mulGenerator_correct
    (SourceIntegerMul.reduced (message * inverse scalarOrder s)) (SourceIntegerMul.reduced_lt _)
  have right := SourceIntegerWindow.mulPoint_correct
    (SourceIntegerMul.reduced (r * inverse scalarOrder s)) pub input.1 input.2
  have added := add_refines _ _ left.1 right.1 left.2.1 right.2.1
  refine ⟨added.1, added.2.1, ?_⟩
  dsimp only [candidate]
  rw [added.2.2, left.2.2, right.2.2]
  simp only [SourceIntegerMul.reduced_eq, ← scalar_smul_eq, Int.cast_mul, inverse_cast,
    ECDSA.verificationPoint, SourceIntegerMul.point, castAffine]

theorem candidate_affine (pub : Affine) (message r s : Int)
    (valid : SourceIntegerMul.Valid (some pub)) :
    (affine (candidate pub message r s)).map castAffine =
      coordinates (ECDSA.verificationPoint generator (SourceIntegerMul.point (some pub))
        (message : ZMod scalarOrder) (r : ZMod scalarOrder) (s : ZMod scalarOrder)) := by
  have result := candidate_correct pub message r s valid
  rw [affine_refines _ result.1 result.2.1, result.2.2]

theorem point_nonzero (pub : Affine) (valid : SourceIntegerMul.Valid (some pub)) :
    SourceIntegerMul.point (some pub) ≠ 0 := by
  have ns := (valid pub rfl).2
  change SourceJacobian.decode (SourceJacobianAdd.fromAffine (castAffine pub)) ≠ 0
  rw [SourceJacobian.decode, SourceJacobianAdd.fromAffine, Jacobian.Point.toAffine_some ns]
  exact Affine.Point.some_ne_zero _

/-- A canonical actual affine result retains its exact integer x value;
its modulo-N equality is precisely the verifier's scalar-coordinate test. -/
theorem check_correct (result : Option Affine) (candidatePoint : Point) (r : Int)
    (range : 0 ≤ r ∧ r < (scalarOrder : Int))
    (canonical : ∀ value, result = some value → AffineCanonical value)
    (mapped : result.map castAffine = coordinates candidatePoint) :
    check result r = if candidatePoint = 0 then false else decide (xcoord candidatePoint = (r : ZMod scalarOrder)) := by
  cases candidatePoint with
  | zero =>
      cases result with
      | none => rfl
      | some value => contradiction
  | some x y valid =>
      cases result with
      | none => contradiction
      | some value =>
          have values := Option.some.inj mapped
          have xcast : (value.1 : Fp) = x := congrArg Prod.fst values
          have ranges := canonical value rfl
          have exactX : value.1 = (x.val : Int) :=
            canonical_eq fieldPrime _ _ ranges.1
              ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr x.val_lt⟩
              (by simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using xcast)
          rw [ite_eq_right (Affine.Point.some_ne_zero valid)]
          change decide (value.1 % (scalarOrder : Int) = r) =
            decide ((x.val : ZMod scalarOrder) = (r : ZMod scalarOrder))
          apply decide_eq_decide.mpr
          rw [exactX]
          have same := ZMod.intCast_eq_intCast_iff' (x.val : Int) r scalarOrder
          rw [Int.emod_eq_of_lt range.1 range.2] at same
          simpa only [Int.cast_natCast] using same.symm

theorem range_nonzero (value : Int) (positive : 1 ≤ value) (upper : value < (scalarOrder : Int)) :
    (value : ZMod scalarOrder) ≠ 0 := by
  intro zero
  have equal := canonical_eq scalarOrder value 0 ⟨by omega, upper⟩
    ⟨by omega, by decide +kernel⟩ (by simpa only [Int.cast_zero] using zero)
  omega

/-- The signature guard discharges the actual modular-inverse domain;
the totalized zero inverse is never reached by an accepted range branch. -/
theorem inverse_valid {r s : Int} (range : InRange r s) :
    (s * inverse scalarOrder s) % (scalarOrder : Int) = 1 :=
  inverse_spec scalarOrder s (range_nonzero s range.2.2.1 range.2.2.2)

/-- Total equality: invalid integer r/s are rejected before their residue
classes are passed to the mathematical verifier. Infinity is rejected too. -/
theorem verify_eq (pub : Option Affine) (message r s : Int) (valid : SourceIntegerMul.Valid pub) :
    verify pub message r s =
      if InRange r s then Curve.verify (SourceIntegerMul.point pub)
        (message : ZMod scalarOrder) (r : ZMod scalarOrder) (s : ZMod scalarOrder) else false := by
  cases pub with
  | none => simp [verify, SourceIntegerMul.point, Curve.verify, ECDSA.verify]
  | some pub =>
      by_cases range : InRange r s
      · have rNonzero := range_nonzero r range.1 range.2.1
        have sNonzero := range_nonzero s range.2.2.1 range.2.2.2
        have result := check_correct (affine (candidate pub message r s)) _ r
          ⟨by have lower : 1 ≤ r := range.1; omega, range.2.1⟩ (fun value found => affine_canonical _ value found)
          (candidate_affine pub message r s valid)
        simpa only [verify, ite_eq_left range, Curve.verify, ECDSA.verify,
          ite_eq_right (point_nonzero pub valid), ite_eq_right rNonzero,
          ite_eq_right sNonzero] using result
      · simp only [verify, ite_eq_right range]

theorem verify_of_range (pub : Option Affine) (message r s : Int)
    (valid : SourceIntegerMul.Valid pub) (range : InRange r s) :
    verify pub message r s = Curve.verify (SourceIntegerMul.point pub)
      (message : ZMod scalarOrder) (r : ZMod scalarOrder) (s : ZMod scalarOrder) := by
  rw [verify_eq pub message r s valid, ite_eq_left range]

theorem verify_iff (pub : Option Affine) (message r s : Int) (valid : SourceIntegerMul.Valid pub) :
    verify pub message r s = true ↔ InRange r s ∧
      PQSB.ECV generator xcoord (SourceIntegerMul.point pub)
        (message : ZMod scalarOrder) (r : ZMod scalarOrder) (s : ZMod scalarOrder) := by
  rw [verify_eq pub message r s valid]
  by_cases range : InRange r s
  · rw [ite_eq_left range, Curve.verify_iff_ecv]
    simp only [range, true_and]
  · simp [range]

end PQSBImprove.Curve.SourceIntegerVerify
