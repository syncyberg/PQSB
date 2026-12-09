/- Field-level source window multiplication. The table is built by the
pinned _mul_point recurrence, rather than supplied with a correctness
assumption. Digit processing is most-significant first. Python integer
execution and the separate fixed-generator table remain outside this file. -/
import PQSBImprove.Curve.SourceJacobianAdd

namespace PQSBImprove.Curve.SourceScalarWindow
open WeierstrassCurve SourceJacobian SourceJacobianAdd

def Represents (base : Point) (scalar : Nat) (point : Coordinates) : Prop :=
  jacobian.Nonsingular point ∧ decode point = scalar • base

theorem infinity_represents (base : Point) : Represents base 0 infinity := by
  exact ⟨Jacobian.nonsingular_zero, by simp [decode, infinity, Jacobian.Point.toAffine_zero]⟩

theorem double_represents {base : Point} {scalar : Nat} {point : Coordinates}
    (valid : Represents base scalar point) : Represents base (2 * scalar) (double point) := by
  refine ⟨double_nonsingular point valid.1, ?_⟩
  rw [double_correct point valid.1, valid.2, two_mul, add_nsmul]

theorem add_represents {base : Point} {left right : Nat} {point other : Coordinates}
    (leftValid : Represents base left point) (rightValid : Represents base right other) :
    Represents base (left + right) (sourceAdd point other) := by
  have added := sourceAdd_refines point other leftValid.1 rightValid.1
  exact ⟨added.1, by rw [added.2, leftValid.2, rightValid.2, add_nsmul]⟩

theorem addAffine_represents (base : Fp × Fp) {scalar : Nat} {point : Coordinates}
    (baseValid : jacobian.Nonsingular (fromAffine base))
    (valid : Represents (decode (fromAffine base)) scalar point) :
    Represents (decode (fromAffine base)) (scalar + 1) (sourceAddAffine point base) := by
  have added := sourceAddAffine_refines point base valid.1 baseValid
  exact ⟨added.1, by rw [added.2, valid.2, add_nsmul, one_nsmul]⟩

def lookup (table : List Coordinates) (index : Nat) : Coordinates :=
  (table[index]?).getD infinity

/-- The source's d=2,...,15 table append, with its exact earlier indices. -/
def tableEntry (base : Fp × Fp) (table : List Coordinates) (index : Nat) : Coordinates :=
  if index % 2 = 0 then double (lookup table (index / 2))
  else sourceAddAffine (lookup table (index - 1)) base

def buildTable (base : Fp × Fp) : Nat → List Coordinates
  | 0 => [infinity, fromAffine base]
  | extra + 1 =>
      let table := buildTable base extra
      table ++ [tableEntry base table (extra + 2)]

@[simp] theorem buildTable_length (base : Fp × Fp) (extra : Nat) :
    (buildTable base extra).length = extra + 2 := by
  induction extra with
  | zero => rfl
  | succ extra ih => simp [buildTable, ih, Nat.add_assoc]

theorem tableEntry_represents (base : Fp × Fp) (table : List Coordinates) (index : Nat)
    (baseValid : jacobian.Nonsingular (fromAffine base)) (minimum : 2 ≤ index)
    (entries : ∀ i, i < index → Represents (decode (fromAffine base)) i (lookup table i)) :
    Represents (decode (fromAffine base)) index (tableEntry base table index) := by
  unfold tableEntry
  split
  next even =>
    have previous := entries (index / 2) (Nat.div_lt_self (by omega) (by decide))
    have same : 2 * (index / 2) = index := by omega
    simpa only [same] using double_represents previous
  next odd =>
    have previous := entries (index - 1) (by omega)
    have same : index - 1 + 1 = index := by omega
    simpa only [same] using addAffine_represents base baseValid previous

/-- Every used table cell is present and has the scalar meaning derived
from its actual earlier source assignments. Default lookup is never used. -/
theorem buildTable_represents (base : Fp × Fp)
    (baseValid : jacobian.Nonsingular (fromAffine base)) (extra : Nat) :
    ∀ i, i < extra + 2 → Represents (decode (fromAffine base)) i (lookup (buildTable base extra) i) := by
  induction extra with
  | zero =>
    intro i bound
    have cases : i = 0 ∨ i = 1 := by omega
    rcases cases with rfl | rfl
    · exact infinity_represents _
    · exact ⟨baseValid, by simp [lookup, buildTable]⟩
  | succ extra ih =>
    intro i bound
    have nextValid := tableEntry_represents base (buildTable base extra) (extra + 2) baseValid (by omega) ih
    by_cases old : i < extra + 2
    · have present : i < (buildTable base extra).length := by simpa using old
      simpa only [buildTable, lookup, List.getElem?_append_left present] using ih i old
    · have last : i = (buildTable base extra).length := by rw [buildTable_length]; omega
      rw [lookup, buildTable, last, List.getElem?_append_right (by omega), Nat.sub_self]
      simpa only [List.getElem?_cons_zero, Option.getD_some, buildTable_length] using nextValid

theorem buildTable_read_present (base : Fp × Fp) (index : Nat) (bounded : index < 16) :
    ∃ point, (buildTable base 14)[index]? = some point ∧
      lookup (buildTable base 14) index = point := by
  have present : index < (buildTable base 14).length := by simpa using bounded
  refine ⟨(buildTable base 14)[index]'present, List.getElem?_eq_getElem present, ?_⟩
  simp only [lookup, List.getElem?_eq_getElem present, Option.getD_some]

def fourDoubles (point : Coordinates) : Coordinates := double (double (double (double point)))

theorem fourDoubles_represents {base : Point} {scalar : Nat} {point : Coordinates}
    (valid : Represents base scalar point) : Represents base (16 * scalar) (fourDoubles point) := by
  have proof := double_represents (double_represents (double_represents (double_represents valid)))
  simpa only [fourDoubles, ← Nat.mul_assoc] using proof

def bitStep (base : Fp × Fp) (state : Coordinates) (digit : Nat) : Coordinates :=
  let doubled := double state
  if digit = 1 then sourceAddAffine doubled base else doubled

def nibbleStep (base : Fp × Fp) (state : Coordinates) (digit : Nat) : Coordinates :=
  let doubled := fourDoubles state
  if digit = 0 then doubled else sourceAdd doubled (lookup (buildTable base 14) digit)

theorem bitStep_represents (base : Fp × Fp)
    (baseValid : jacobian.Nonsingular (fromAffine base)) {scalar digit : Nat} {state : Coordinates}
    (valid : Represents (decode (fromAffine base)) scalar state) (bounded : digit < 2) :
    Represents (decode (fromAffine base)) (2 * scalar + digit) (bitStep base state digit) := by
  unfold bitStep
  by_cases one : digit = 1
  · rw [ite_eq_left one, one]
    exact addAffine_represents base baseValid (double_represents valid)
  · have zero : digit = 0 := by omega
    rw [ite_eq_right one, zero, Nat.add_zero]
    exact double_represents valid

theorem nibbleStep_represents (base : Fp × Fp)
    (baseValid : jacobian.Nonsingular (fromAffine base)) {scalar digit : Nat} {state : Coordinates}
    (valid : Represents (decode (fromAffine base)) scalar state) (bounded : digit < 16) :
    Represents (decode (fromAffine base)) (16 * scalar + digit) (nibbleStep base state digit) := by
  unfold nibbleStep
  by_cases zero : digit = 0
  · rw [ite_eq_left zero, zero, Nat.add_zero]
    exact fourDoubles_represents valid
  · rw [ite_eq_right zero]
    exact add_represents (fourDoubles_represents valid) (buildTable_represents base baseValid 14 digit bounded)

/-- Literal descending digit positions: the source's shift loop starts
at the highest position and finishes at zero. Division denotes the exact
unsigned shift; remainder denotes its low-bit mask. -/
def digits (radix width scalar : Nat) : List Nat :=
  (List.range width).reverse.map fun position => scalar / radix ^ position % radix

@[simp] theorem digits_length (radix width scalar : Nat) : (digits radix width scalar).length = width := by
  simp [digits]

theorem digits_zero (radix scalar : Nat) : digits radix 0 scalar = [] := rfl

/-- The descending-position list has the same order as the source Horner
loop: all higher positions, then the least significant digit. -/
theorem digits_succ (radix width scalar : Nat) :
    digits radix (width + 1) scalar = digits radix width (scalar / radix) ++ [scalar % radix] := by
  unfold digits
  rw [List.range_succ_eq_map, List.reverse_cons, ← List.map_reverse,
    List.map_append, List.map_map]
  simp only [List.map_singleton, Nat.pow_zero, Nat.div_one]
  congr 1
  apply List.map_congr_left
  intro position _
  simp only [Function.comp_apply, Nat.succ_eq_add_one, Nat.pow_succ, Nat.div_div_eq_div_mul, Nat.mul_comm]

theorem digits_bound (radix width scalar : Nat) (positive : 0 < radix) :
    ∀ digit ∈ digits radix width scalar, digit < radix := by
  intro digit present
  obtain ⟨position, _, rfl⟩ := List.mem_map.mp present
  exact Nat.mod_lt _ positive

/-- Actual shift-and-mask digit extraction, including the source's
four-bit shifts and mask15 as bits=4. No digit-list equality is assumed. -/
theorem digits_bitwise (bits width scalar : Nat) :
    digits (2 ^ bits) width scalar = (List.range width).reverse.map
      (fun position => (scalar >>> (bits * position)) &&& (2 ^ bits - 1)) := by
  unfold digits
  apply List.map_congr_left
  intro position _
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Nat.pow_mul]

/-- A generic digit loop theorem used only after the actual source step
and table recurrence have been proved above. -/
theorem fold_digits_represents (base : Point) (radix : Nat) (positive : 0 < radix)
    (step : Coordinates → Nat → Coordinates)
    (stepCorrect : ∀ scalar digit state, Represents base scalar state → digit < radix →
      Represents base (radix * scalar + digit) (step state digit))
    (width scalar : Nat) (bounded : scalar < radix ^ width) :
    Represents base scalar ((digits radix width scalar).foldl step infinity) := by
  induction width generalizing scalar with
  | zero =>
    have zero : scalar = 0 := by simpa only [Nat.pow_zero, Nat.lt_one_iff] using bounded
    subst scalar
    exact infinity_represents base
  | succ width ih =>
    have quotient : scalar / radix < radix ^ width := by
      apply (Nat.div_lt_iff_lt_mul positive).mpr
      simpa only [Nat.pow_succ] using bounded
    have prior := ih (scalar / radix) quotient
    rw [digits_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have result := stepCorrect (scalar / radix) (scalar % radix) _ prior (Nat.mod_lt _ positive)
    have arithmetic : radix * (scalar / radix) + scalar % radix = scalar := by
      simpa only [Nat.add_comm] using Nat.mod_add_div scalar radix
    simpa only [arithmetic] using result

def binaryWidth (scalar : Nat) : Nat := max 1 (Nat.size scalar)
def nibbleWidth (scalar : Nat) : Nat := (Nat.size scalar + 3) / 4

theorem binary_zero : digits 2 (binaryWidth 0) 0 = [0] := rfl

theorem nibble_digits (scalar : Nat) :
    digits 16 (nibbleWidth scalar) scalar =
      (List.range ((Nat.size scalar + 3) / 4)).reverse.map
        (fun position => (scalar >>> (4 * position)) &&& 15) :=
  digits_bitwise 4 (nibbleWidth scalar) scalar

theorem binaryWidth_fits (scalar : Nat) : scalar < 2 ^ binaryWidth scalar :=
  Nat.size_le.mp (le_max_right _ _)

theorem nibbleWidth_fits (scalar : Nat) : scalar < 16 ^ nibbleWidth scalar := by
  rw [show (16 : Nat) = 2 ^ 4 from rfl, ← Nat.pow_mul, ← Nat.size_le]
  unfold nibbleWidth
  omega

/-- Exact small binary / four-bit Horner split in `_mul_point`. Each
iteration uses the actual descending scalar digits and actual built table.
For scalar zero, `bin(0)[2:]` is the one-digit binary string `0`. -/
def mulPoint (scalar : Nat) (base : Fp × Fp) : Coordinates :=
  if scalar < 16 then
    (digits 2 (binaryWidth scalar) scalar).foldl (bitStep base) infinity
  else
    (digits 16 (nibbleWidth scalar) scalar).foldl (nibbleStep base) infinity

theorem mulPoint_correct (scalar : Nat) (base : Fp × Fp)
    (baseValid : jacobian.Nonsingular (fromAffine base)) :
    jacobian.Nonsingular (mulPoint scalar base) ∧
      decode (mulPoint scalar base) = scalar • decode (fromAffine base) := by
  unfold mulPoint
  split
  · exact fold_digits_represents _ 2 (by decide) (bitStep base)
      (fun _ _ _ => bitStep_represents base baseValid) _ scalar (binaryWidth_fits scalar)
  · exact fold_digits_represents _ 16 (by decide) (nibbleStep base)
      (fun _ _ _ => nibbleStep_represents base baseValid) _ scalar (nibbleWidth_fits scalar)

theorem mulPoint_affine (scalar : Nat) (base : Fp × Fp)
    (baseValid : jacobian.Nonsingular (fromAffine base)) :
    affine (mulPoint scalar base) = Curve.coordinates (scalar • decode (fromAffine base)) := by
  have result := mulPoint_correct scalar base baseValid
  rw [affine_eq _ result.1, result.2]

end PQSBImprove.Curve.SourceScalarWindow
