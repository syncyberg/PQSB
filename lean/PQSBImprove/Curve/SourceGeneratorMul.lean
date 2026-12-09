/- The pinned `_mul_g` low-nibble loop over the actual normalized 64-row
source table. Each iteration reads row[d-1], shifts the remaining scalar,
and preserves the source's early break. The table invariant is derived from
its complete construction, never assumed. This is field/group semantics;
Python integer execution and the exported modulo wrapper remain separate. -/
import PQSBImprove.Curve.SourceGeneratorTable

namespace PQSBImprove.Curve.SourceGeneratorMul
open Encoding WeierstrassCurve SourceJacobian SourceJacobianAdd SourceScalarWindow

abbrev Row := List (Fp × Fp)

def read (row : Row) (digit : Nat) : Fp × Fp := (row[digit]?).getD (0, 0)

def step (row : Row) (state : Coordinates) (digit : Nat) : Coordinates :=
  if digit = 0 then state else sourceAddAffine state (read row (digit - 1))

/-- Source shift occurs after the optional addition; zero stops immediately,
including on the first row for scalar zero. -/
def run : List Row → Nat → Coordinates → Coordinates
  | [], _, state => state
  | row :: rows, scalar, state =>
      let updated := step row state (scalar % 16)
      let remaining := scalar / 16
      if remaining = 0 then updated else run rows remaining updated

def RowCorrect (row : Row) (weight : Nat) : Prop :=
  ∀ digit, digit < 15 →
    jacobian.Nonsingular (fromAffine (read row digit)) ∧
      decode (fromAffine (read row digit)) = ((digit + 1) * weight) • generator

def RowsCorrect (rows : List Row) (weight : Nat) : Prop :=
  ∀ index, index < rows.length →
    RowCorrect ((rows[index]?).getD []) (weight * 16 ^ index)

theorem step_correct (row : Row) (weight scalar digit : Nat) (state : Coordinates)
    (entries : RowCorrect row weight) (valid : Represents generator scalar state)
    (bounded : digit < 16) :
    Represents generator (scalar + digit * weight) (step row state digit) := by
  unfold step
  by_cases zero : digit = 0
  · simpa only [zero, ite_eq_left, Nat.zero_mul, Nat.add_zero] using valid
  · rw [ite_eq_right zero]
    have entry := entries (digit - 1) (by omega)
    have exactDigit : digit - 1 + 1 = digit := by omega
    have added := sourceAddAffine_refines state (read row (digit - 1)) valid.1 entry.1
    exact ⟨added.1, by rw [added.2, valid.2, entry.2, exactDigit, add_nsmul]⟩

theorem rows_tail (row : Row) (rows : List Row) (weight : Nat)
    (correct : RowsCorrect (row :: rows) weight) : RowsCorrect rows (16 * weight) := by
  intro index bounded
  have prior := correct (index + 1) (by simpa using bounded)
  simpa only [List.getElem?_cons_succ, Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm,
    Nat.mul_left_comm] using prior

/-- A bound on remaining scalar digits prevents exhaustion of the actual
row list before the source's early break. -/
theorem run_correct (rows : List Row) (weight scalar initial : Nat) (state : Coordinates)
    (correct : RowsCorrect rows weight) (valid : Represents generator initial state)
    (bounded : scalar < 16 ^ rows.length) :
    Represents generator (initial + scalar * weight) (run rows scalar state) := by
  induction rows generalizing weight scalar initial state with
  | nil =>
      have zero : scalar = 0 := by simpa using bounded
      simpa only [zero, Nat.zero_mul, Nat.add_zero, run] using valid
  | cons row rows ih =>
      have head : RowCorrect row weight := by
        simpa only [List.getElem?_cons_zero, Option.getD_some, Nat.pow_zero, Nat.mul_one]
          using correct 0 (by simp)
      have updated := step_correct row weight initial (scalar % 16) state head valid
        (Nat.mod_lt _ (by decide))
      unfold run
      dsimp only
      split
      next stopped =>
        have small : scalar < 16 := by omega
        simpa only [Nat.mod_eq_of_lt small] using updated
      next continues =>
        have quotient : scalar / 16 < 16 ^ rows.length := by
          apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 16)).mpr
          simpa only [List.length_cons, Nat.pow_succ] using bounded
        have result := ih (16 * weight) (scalar / 16) (initial + scalar % 16 * weight)
          _ (rows_tail row rows weight correct) updated quotient
        have arithmetic : initial + scalar % 16 * weight + scalar / 16 * (16 * weight) =
            initial + scalar * weight := by
          calc
            _ = initial + (scalar % 16 + 16 * (scalar / 16)) * weight := by ring
            _ = _ := by rw [Nat.mod_add_div]
        simpa only [arithmetic] using result

theorem table_correct : RowsCorrect SourceGeneratorTable.table 1 := by
  intro index bounded digit small
  have indexBound : index < 64 := by simpa only [SourceGeneratorTable.table_length] using bounded
  simpa only [Nat.one_mul, SourceGeneratorTable.tableRow, SourceGeneratorTable.entry, read]
    using SourceGeneratorTable.entry_correct index digit indexBound small

/-- Exact masks and shifts of the pinned integer source on natural scalars. -/
theorem run_bitwise (row : Row) (rows : List Row) (scalar : Nat) (state : Coordinates) :
    run (row :: rows) scalar state =
      let updated := step row state (scalar &&& 15)
      let remaining := scalar >>> 4
      if remaining = 0 then updated else run rows remaining updated := by
  rw [Nat.and_two_pow_sub_one_eq_mod scalar 4, Nat.shiftRight_eq_div_pow]
  rfl

def mulGenerator (scalar : Nat) : Coordinates := run SourceGeneratorTable.table scalar infinity

theorem scalar_fits {scalar : Nat} (bounded : scalar < scalarOrder) : scalar < 16 ^ 64 := by
  have orderBound : scalarOrder < 16 ^ 64 := by norm_num [scalarOrder]
  exact bounded.trans orderBound

theorem mulGenerator_correct (scalar : Nat) (bounded : scalar < scalarOrder) :
    jacobian.Nonsingular (mulGenerator scalar) ∧
      decode (mulGenerator scalar) = scalar • generator := by
  have correct := run_correct SourceGeneratorTable.table 1 scalar 0 infinity table_correct
    (infinity_represents generator) (by rw [SourceGeneratorTable.table_length]; exact scalar_fits bounded)
  simpa only [mulGenerator, Represents, Nat.mul_one, Nat.zero_add] using correct

theorem mulGenerator_affine (scalar : Nat) (bounded : scalar < scalarOrder) :
    affine (mulGenerator scalar) = Curve.coordinates (scalar • generator) := by
  have correct := mulGenerator_correct scalar bounded
  rw [affine_eq _ correct.1, correct.2]

end PQSBImprove.Curve.SourceGeneratorMul
