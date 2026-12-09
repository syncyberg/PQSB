/- Integer modular assignments of pinned qsb2/ecc.py Jacobian arithmetic.
Negative intermediate subtraction is retained before Euclidean reduction.
Canonical coordinate ranges justify every source integer zero branch.
The cast to the proved field algorithms is universal, while Python VM and
compiler execution correspondence remain separate from this semantics. -/
import PQSBImprove.Curve.SourceJacobianAdd

namespace PQSBImprove.Curve.SourceIntegerArithmetic
open Encoding

abbrev Coordinates := Fin 3 → Int
def reduce (value : Int) : Int := value % (fieldPrime : Int)
abbrev cast (point : Coordinates) : SourceJacobian.Coordinates := fun index => (point index : Fp)
def Canonical (point : Coordinates) : Prop := ∀ index, 0 ≤ point index ∧ point index < (fieldPrime : Int)

theorem reduce_range (value : Int) : 0 ≤ reduce value ∧ reduce value < (fieldPrime : Int) :=
  ⟨Int.emod_nonneg _ (by decide +kernel), Int.emod_lt_of_pos _ (by decide +kernel)⟩

@[simp] theorem reduce_cast (value : Int) : (reduce value : Fp) = (value : Fp) :=
  ZMod.intCast_mod value fieldPrime

theorem cast_zero_iff (value : Int) (range : 0 ≤ value ∧ value < (fieldPrime : Int)) :
    (value : Fp) = 0 ↔ value = 0 := by
  rw [← Int.cast_zero, ZMod.intCast_eq_intCast_iff', Int.emod_eq_of_lt range.1 range.2, Int.zero_emod]

theorem reduce_cast_zero (value : Int) : (value : Fp) = 0 ↔ reduce value = 0 := by
  rw [← reduce_cast value, cast_zero_iff _ (reduce_range value)]

def infinity : Coordinates := ![1, 1, 0]

theorem infinity_cast : cast infinity = SourceJacobian.infinity := by
  funext index
  fin_cases index <;> simp [cast, infinity, SourceJacobian.infinity]

def double (point : Coordinates) : Coordinates :=
  let yy := reduce (point 1 * point 1)
  let s := reduce (4 * point 0 * yy)
  let m := reduce (3 * point 0 * point 0)
  let x := reduce (m * m - 2 * s)
  ![x, reduce (m * (s - x) - 8 * yy * yy), reduce (2 * point 1 * point 2)]

theorem double_canonical (point : Coordinates) : Canonical (double point) := by
  intro index
  fin_cases index <;> exact reduce_range _

theorem double_cast (point : Coordinates) : cast (double point) = SourceJacobian.double (cast point) := by
  funext index
  fin_cases index <;> simp [double, SourceJacobian.double, cast]

/-- Literal full Jacobian addition, including integer truth tests before
any arithmetic in the two infinity branches. -/
def add (point other : Coordinates) : Coordinates :=
  if point 2 = 0 then other
  else if other 2 = 0 then point
  else
    let z1z1 := reduce (point 2 * point 2)
    let z2z2 := reduce (other 2 * other 2)
    let u1 := reduce (point 0 * z2z2)
    let s1 := reduce (point 1 * other 2 * z2z2)
    let h := reduce (other 0 * z1z1 - u1)
    let r := reduce (other 1 * point 2 * z1z1 - s1)
    if h = 0 then if r = 0 then double point else infinity
    else
      let hh := reduce (h * h)
      let hhh := reduce (h * hh)
      let v := reduce (u1 * hh)
      let x := reduce (r * r - hhh - 2 * v)
      ![x, reduce (r * (v - x) - s1 * hhh), reduce (h * point 2 * other 2)]

theorem infinity_canonical : Canonical infinity := by
  unfold Canonical infinity
  decide +kernel

theorem add_canonical (point other : Coordinates) (left : Canonical point) (right : Canonical other) :
    Canonical (add point other) := by
  unfold add
  split
  · exact right
  · split
    · exact left
    · dsimp only
      split
      · split
        · exact double_canonical point
        · exact infinity_canonical
      · intro index
        fin_cases index <;> exact reduce_range _

/-- Every branch and modular assignment has the same field interpretation.
Canonical ranges are essential for the two raw integer zero tests. -/
theorem add_cast (point other : Coordinates) (left : Canonical point) (right : Canonical other) :
    cast (add point other) = SourceJacobianAdd.sourceAdd (cast point) (cast other) := by
  unfold add SourceJacobianAdd.sourceAdd
  dsimp only
  simp only [cast, cast_zero_iff _ (left 2), cast_zero_iff _ (right 2)]
  split
  · rfl
  · split
    · rfl
    · simp only [← reduce_cast_zero, reduce_cast, Int.cast_mul, Int.cast_sub]
      split
      · split
        · exact double_cast point
        · exact infinity_cast
      · funext index
        fin_cases index <;> simp [cast, Int.cast_mul, Int.cast_sub, Int.cast_ofNat]

/-- Integer doubling refines the same affine group operation, retaining
the derived canonical output range. -/
theorem double_refines (point : Coordinates)
    (valid : SourceJacobian.jacobian.Nonsingular (cast point)) :
    Canonical (double point) ∧ SourceJacobian.jacobian.Nonsingular (cast (double point)) ∧
      SourceJacobian.decode (cast (double point)) =
        SourceJacobian.decode (cast point) + SourceJacobian.decode (cast point) := by
  refine ⟨double_canonical point, ?_⟩
  rw [double_cast]
  exact ⟨SourceJacobian.double_nonsingular _ valid, SourceJacobian.double_correct _ valid⟩

theorem add_refines (point other : Coordinates) (left : Canonical point) (right : Canonical other)
    (leftValid : SourceJacobian.jacobian.Nonsingular (cast point))
    (rightValid : SourceJacobian.jacobian.Nonsingular (cast other)) :
    Canonical (add point other) ∧ SourceJacobian.jacobian.Nonsingular (cast (add point other)) ∧
      SourceJacobian.decode (cast (add point other)) =
        SourceJacobian.decode (cast point) + SourceJacobian.decode (cast other) := by
  refine ⟨add_canonical point other left right, ?_⟩
  rw [add_cast point other left right]
  exact SourceJacobianAdd.sourceAdd_refines _ _ leftValid rightValid


/-- The mixed-affine source path keeps the affine x/y integer coordinates
and uses the same modular subtraction and zero-branch conventions. -/
def addAffine (point : Coordinates) (other : Int × Int) : Coordinates :=
  if point 2 = 0 then ![other.1, other.2, 1]
  else
    let z1z1 := reduce (point 2 * point 2)
    let h := reduce (other.1 * z1z1 - point 0)
    let r := reduce (other.2 * point 2 * z1z1 - point 1)
    if h = 0 then if r = 0 then double point else infinity
    else
      let hh := reduce (h * h)
      let hhh := reduce (h * hh)
      let v := reduce (point 0 * hh)
      let x := reduce (r * r - hhh - 2 * v)
      ![x, reduce (r * (v - x) - point 1 * hhh), reduce (h * point 2)]

def AffineCanonical (point : Int × Int) : Prop :=
  (0 ≤ point.1 ∧ point.1 < (fieldPrime : Int)) ∧ (0 ≤ point.2 ∧ point.2 < (fieldPrime : Int))

theorem addAffine_canonical (point : Coordinates) (other : Int × Int) (right : AffineCanonical other) :
    Canonical (addAffine point other) := by
  unfold addAffine
  split
  · intro index
    fin_cases index
    · exact right.1
    · exact right.2
    · change 0 ≤ (1 : Int) ∧ 1 < (fieldPrime : Int)
      decide +kernel
  · dsimp only
    split
    · split
      · exact double_canonical point
      · exact infinity_canonical
    · intro index
      fin_cases index <;> exact reduce_range _

theorem addAffine_cast (point : Coordinates) (other : Int × Int) (left : Canonical point) :
    cast (addAffine point other) = SourceJacobianAdd.sourceAddAffine (cast point) ((other.1 : Fp), (other.2 : Fp)) := by
  unfold addAffine SourceJacobianAdd.sourceAddAffine
  dsimp only
  simp only [cast, cast_zero_iff _ (left 2)]
  split
  · funext index
    fin_cases index <;> simp [cast, SourceJacobianAdd.fromAffine]
  · simp only [← reduce_cast_zero, reduce_cast, Int.cast_mul, Int.cast_sub]
    split
    · split
      · exact double_cast point
      · exact infinity_cast
    · funext index
      fin_cases index <;> simp [cast, Int.cast_mul, Int.cast_sub, Int.cast_ofNat]

theorem addAffine_refines (point : Coordinates) (other : Int × Int)
    (left : Canonical point) (right : AffineCanonical other)
    (leftValid : SourceJacobian.jacobian.Nonsingular (cast point))
    (rightValid : SourceJacobian.jacobian.Nonsingular (SourceJacobianAdd.fromAffine ((other.1 : Fp), (other.2 : Fp)))) :
    Canonical (addAffine point other) ∧ SourceJacobian.jacobian.Nonsingular (cast (addAffine point other)) ∧
      SourceJacobian.decode (cast (addAffine point other)) =
        SourceJacobian.decode (cast point) +
        SourceJacobian.decode (SourceJacobianAdd.fromAffine ((other.1 : Fp), (other.2 : Fp))) := by
  refine ⟨addAffine_canonical point other right, ?_⟩
  rw [addAffine_cast point other left]
  exact SourceJacobianAdd.sourceAddAffine_refines _ _ leftValid rightValid

end PQSBImprove.Curve.SourceIntegerArithmetic
