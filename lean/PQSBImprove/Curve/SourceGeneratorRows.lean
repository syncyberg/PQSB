/- Exact successive-addition rows of pinned qsb2/ecc.py:_g_table.
Each row stores fifteen points and its final addition supplies the next
row's base. All row entries and their nonzeroness are derived from the
proved generator order, before batch normalization is applied. -/
import PQSBImprove.Curve.SourceScalarWindow
import PQSBImprove.Curve.GeneratorOrder

namespace PQSBImprove.Curve.SourceGeneratorRows
open WeierstrassCurve SourceJacobian SourceJacobianAdd SourceScalarWindow
open Encoding

/-- Starting with current, emit each old point and add base. For fifteen
entries this is the source's initial entry, fourteen row appends, and one
last addition to obtain the next row base. -/
def walk (base current : Coordinates) : Nat → List Coordinates × Coordinates
  | 0 => ([], current)
  | count + 1 =>
      let rest := walk base (sourceAdd current base) count
      (current :: rest.1, rest.2)

theorem walk_length (base current : Coordinates) (count : Nat) :
    (walk base current count).1.length = count := by
  induction count generalizing current with
  | zero => rfl
  | succ count ih => simp [walk, ih]

theorem walk_final {point : Point} {a b : Nat} {base current : Coordinates}
    (baseRep : Represents point a base) (currentRep : Represents point b current) (count : Nat) :
    Represents point (b + count * a) (walk base current count).2 := by
  induction count generalizing b current with
  | zero => simpa only [walk, Nat.zero_mul, Nat.add_zero] using currentRep
  | succ count ih =>
      have rest := ih (add_represents currentRep baseRep)
      simpa only [walk, Nat.succ_mul, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using rest

theorem walk_at {point : Point} {a b : Nat} {base current : Coordinates}
    (baseRep : Represents point a base) (currentRep : Represents point b current) (count index : Nat)
    (bounded : index < count) :
    Represents point (b + index * a) (lookup (walk base current count).1 index) := by
  induction count generalizing b current index with
  | zero => omega
  | succ count ih =>
      cases index with
      | zero => simpa only [walk, lookup, List.getElem?_cons_zero, Option.getD_some, Nat.zero_mul, Nat.add_zero] using currentRep
      | succ index =>
          have rest := ih (add_represents currentRep baseRep) index (by omega)
          simpa only [walk, lookup, List.getElem?_cons_succ, Nat.succ_mul,
            Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using rest

def buildRows : Nat → Coordinates → List (List Coordinates)
  | 0, _ => []
  | count + 1, base =>
      let row := walk base base 15
      row.1 :: buildRows count row.2

def row (rows : List (List Coordinates)) (index : Nat) : List Coordinates :=
  (rows[index]?).getD []

theorem buildRows_length (count : Nat) (base : Coordinates) :
    (buildRows count base).length = count := by
  induction count generalizing base with
  | zero => rfl
  | succ count ih => simp [buildRows, ih]

theorem row_length (count index : Nat) (base : Coordinates) (bounded : index < count) :
    (row (buildRows count base) index).length = 15 := by
  induction count generalizing index base with
  | zero => omega
  | succ count ih =>
      cases index with
      | zero => simp [row, buildRows, walk_length]
      | succ index => simpa only [row, buildRows, List.getElem?_cons_succ] using ih index _ (by omega)

theorem buildRows_flat_length (count : Nat) (base : Coordinates) :
    (buildRows count base).flatten.length = 15 * count := by
  induction count generalizing base with
  | zero => rfl
  | succ count ih => simp [buildRows, walk_length, ih, Nat.mul_succ, Nat.add_comm]

/-- The actual next-base addition multiplies the represented scalar by16. -/
theorem next_base {point : Point} {start : Nat} {base : Coordinates}
    (baseRep : Represents point (16 ^ start) base) :
    Represents point (16 ^ (start + 1)) (walk base base 15).2 := by
  have result := walk_final baseRep baseRep 15
  have scalar : 16 ^ start + 15 * 16 ^ start = 16 ^ (start + 1) := by
    rw [Nat.pow_succ]
    omega
  rw [scalar] at result
  exact result

/-- Both row and digit positions keep their exact original indices. -/
theorem row_represents {point : Point} (count start : Nat) (base : Coordinates)
    (baseRep : Represents point (16 ^ start) base) (rowIndex digit : Nat)
    (rowBound : rowIndex < count) (digitBound : digit < 15) :
    Represents point ((digit + 1) * 16 ^ (start + rowIndex))
      (lookup (row (buildRows count base) rowIndex) digit) := by
  induction count generalizing start base rowIndex with
  | zero => omega
  | succ count ih =>
      cases rowIndex with
      | zero =>
          have result := walk_at baseRep baseRep 15 digit digitBound
          have scalar : 16 ^ start + digit * 16 ^ start = (digit + 1) * 16 ^ (start + 0) := by
            simp only [Nat.add_zero]
            ring
          simpa only [row, buildRows, List.getElem?_cons_zero, Option.getD_some, scalar] using result
      | succ rowIndex =>
          have result := ih (start + 1) _ (next_base baseRep) rowIndex (by omega)
          simpa only [row, buildRows, List.getElem?_cons_succ, Nat.add_assoc,
            Nat.add_left_comm, Nat.add_comm] using result

def initial : Coordinates := ![(generatorX : Fp), (generatorY : Fp), 1]

theorem initial_represents : Represents generator 1 initial := by
  have valid : jacobian.Nonsingular initial :=
    (Jacobian.nonsingular_some _ _).mpr (nonsingular_of_equation (equation_of_nat generator_equation))
  refine ⟨valid, ?_⟩
  rw [one_nsmul, decode, initial, Jacobian.Point.toAffine_some valid]
  rfl

def generated : List (List Coordinates) := buildRows 64 initial

theorem generated_length : generated.length = 64 := buildRows_length 64 initial

theorem generated_flat_length : generated.flatten.length = 960 := buildRows_flat_length 64 initial

theorem generated_row_length (index : Nat) (bounded : index < 64) :
    (row generated index).length = 15 := row_length 64 index initial bounded

theorem generated_represents (rowIndex digit : Nat) (rowBound : rowIndex < 64) (digitBound : digit < 15) :
    Represents generator ((digit + 1) * 16 ^ rowIndex) (lookup (row generated rowIndex) digit) := by
  simpa only [generated, Nat.zero_add] using row_represents 64 0 initial initial_represents rowIndex digit rowBound digitBound

theorem coefficient_range (rowIndex digit : Nat) (rowBound : rowIndex < 64) (digitBound : digit < 15) :
    0 < (digit + 1) * 16 ^ rowIndex ∧ (digit + 1) * 16 ^ rowIndex < scalarOrder := by
  constructor
  · positivity
  · have powers : 16 ^ rowIndex ≤ 16 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
    exact (Nat.mul_le_mul (by omega : digit + 1 ≤ 15) powers).trans_lt (by decide +kernel)

theorem generated_nonzero (rowIndex digit : Nat) (rowBound : rowIndex < 64) (digitBound : digit < 15) :
    decode (lookup (row generated rowIndex) digit) ≠ 0 := by
  rw [(generated_represents rowIndex digit rowBound digitBound).2]
  intro zero
  have divides := addOrderOf_dvd_iff_nsmul_eq_zero.mpr zero
  rw [generator_order] at divides
  have ranges := coefficient_range rowIndex digit rowBound digitBound
  exact Nat.not_dvd_of_pos_of_lt ranges.1 ranges.2 divides

end PQSBImprove.Curve.SourceGeneratorRows
