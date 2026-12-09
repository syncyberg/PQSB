/- Exported source `mul`: integer scalar reduction modulo N, infinity/zero
returns and exact fixed-generator versus arbitrary-point dispatch. Both
branches use the actual proved integer loops and affine normalization.
The result is the concrete scalar action, for arbitrary signed integers;
Python interpreter/compiler execution is not asserted here. -/
import PQSBImprove.Curve.SourceIntegerGenerator
import PQSBImprove.Curve.SourceIntegerWindow
import PQSBImprove.Curve.Soundness

namespace PQSBImprove.Curve.SourceIntegerMul
open Encoding SourceIntegerArithmetic SourceIntegerInverse

abbrev Affine := Int × Int

def generatorPair : Affine := ((generatorX : Int), (generatorY : Int))

def reduced (scalar : Int) : Nat := (scalar % (scalarOrder : Int)).toNat

theorem reduced_eq (scalar : Int) : reduced scalar = (scalar : ZMod scalarOrder).val := by
  exact (congrArg Int.toNat (ZMod.val_intCast (n := scalarOrder) scalar)).symm

theorem reduced_integer (scalar : Int) : (reduced scalar : Int) = scalar % (scalarOrder : Int) := by
  rw [reduced_eq, ZMod.val_intCast]

theorem reduced_lt (scalar : Int) : reduced scalar < scalarOrder := by
  rw [reduced_eq]
  exact ZMod.val_lt _

noncomputable def point : Option Affine → Point
  | none => 0
  | some value => SourceJacobian.decode (SourceJacobianAdd.fromAffine (castAffine value))

def Valid (input : Option Affine) : Prop :=
  ∀ value, input = some value → AffineCanonical value ∧
    SourceJacobian.jacobian.Nonsingular (SourceJacobianAdd.fromAffine (castAffine value))

theorem generator_valid : Valid (some generatorPair) := by
  intro value same
  cases same
  refine ⟨?_, ?_⟩
  · unfold AffineCanonical generatorPair
    decide +kernel
  · exact SourceGeneratorRows.initial_represents.1

theorem generator_point : point (some generatorPair) = generator := by
  have represented := SourceGeneratorRows.initial_represents.2
  simpa only [point, generatorPair, castAffine, SourceJacobianAdd.fromAffine,
    SourceGeneratorRows.initial, Int.cast_natCast, one_nsmul] using represented

/-- Scalar reduction precedes the infinity/zero tests. Generator dispatch
compares the exact canonical integer pair, as the pinned Python source. -/
def mul (scalar : Int) (input : Option Affine := some generatorPair) : Option Affine :=
  let k := reduced scalar
  match input with
  | none => none
  | some value =>
      if k = 0 then none
      else affine (if value = generatorPair then SourceIntegerGenerator.mulGenerator k
        else SourceIntegerWindow.mulPoint k value)

theorem mul_none (scalar : Int) : mul scalar none = none := rfl

theorem mul_zero (scalar : Int) (input : Option Affine) (zero : reduced scalar = 0) :
    mul scalar input = none := by
  cases input <;> simp only [mul, zero, ite_eq_left]

/-- Every actual returned pair is canonical, including arbitrary signed
input scalars. The infinity branch retains absence rather than fake zeros. -/
theorem mul_canonical (scalar : Int) (input : Option Affine) (output : Affine)
    (returned : mul scalar input = some output) : AffineCanonical output := by
  cases input with
  | none => contradiction
  | some value =>
      unfold mul at returned
      dsimp only at returned
      split at returned
      · contradiction
      · exact affine_canonical _ output returned

/-- The entire source-shaped modular integer algorithm computes the actual
proved secp256k1 scalar action. There is no returned-point equality premise. -/
theorem mul_correct (scalar : Int) (input : Option Affine) (valid : Valid input) :
    (mul scalar input).map castAffine = coordinates ((scalar : ZMod scalarOrder) • point input) := by
  rw [scalar_smul_eq, ← reduced_eq]
  cases input with
  | none => simp only [mul_none, Option.map_none, point, nsmul_zero]; rfl
  | some value =>
      have inputValid := valid value rfl
      by_cases zero : reduced scalar = 0
      · rw [mul_zero scalar _ zero, Option.map_none, zero, zero_nsmul]
        rfl
      · simp only [mul]
        rw [ite_eq_right zero]
        by_cases base : value = generatorPair
        · subst value
          rw [ite_eq_left rfl, SourceIntegerGenerator.mulGenerator_affine _ (reduced_lt scalar), generator_point]
        · rw [ite_eq_right base]
          have computed := SourceIntegerWindow.mulPoint_correct (reduced scalar) value inputValid.1 inputValid.2
          rw [affine_refines _ computed.1 computed.2.1, computed.2.2]
          rfl

theorem mul_generator (scalar : Int) :
    (mul scalar).map castAffine = coordinates ((scalar : ZMod scalarOrder) • generator) := by
  simpa only [generator_point] using mul_correct scalar (some generatorPair) generator_valid

/-- The source nonnegative scalar specialization used by actual signatures
and public keys, including their ordinary modulo reduction. -/
theorem mul_generator_nat (scalar : Nat) :
    (mul (scalar : Int)).map castAffine = coordinates ((scalar : ZMod scalarOrder) • generator) := by
  simpa only [Int.cast_natCast] using mul_generator (scalar : Int)

end PQSBImprove.Curve.SourceIntegerMul
