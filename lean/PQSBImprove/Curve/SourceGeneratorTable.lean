/- The source fixed-generator table after its single batch inversion.
Actual 64-by-15 Jacobian rows are flattened, normalized in original index
order, and sliced back into rows exactly as qsb2/ecc.py:97-108. No correct
table or nonzero coordinate premise is supplied by a caller. -/
import PQSBImprove.Curve.SourceGeneratorRows
import PQSBImprove.Curve.SourceBatchInverse

namespace PQSBImprove.Curve.SourceGeneratorTable
open WeierstrassCurve SourceJacobian SourceJacobianAdd SourceScalarWindow
open SourceGeneratorRows

private theorem fixed_flat_at {A : Type} (rows : List (List A)) (width : Nat)
    (lengths : ∀ row ∈ rows, row.length = width) (i j : Nat)
    (ib : i < rows.length) (jb : j < width) :
    rows.flatten[width * i + j]? = ((rows[i]?).getD [])[j]? := by
  induction rows generalizing i with
  | nil => simp at ib
  | cons head rest ih =>
    have headLength := lengths head (by simp)
    have tailLengths : ∀ row ∈ rest, row.length = width := fun row present => lengths row (by simp [present])
    cases i with
    | zero =>
        simp only [List.flatten_cons, Nat.mul_zero, Nat.zero_add, List.getElem?_cons_zero, Option.getD_some]
        exact List.getElem?_append_left (by omega)
    | succ i =>
        rw [List.flatten_cons, List.getElem?_append_right (by rw [headLength, Nat.mul_succ]; omega), headLength]
        have position : width * (i + 1) + j - width = width * i + j := by rw [Nat.mul_add]; omega
        rw [position]
        exact ih tailLengths i (by simpa using ib)

theorem generated_member {point : Coordinates} (present : point ∈ generated.flatten) :
    ∃ i j, i < 64 ∧ j < 15 ∧ point = lookup (row generated i) j := by
  obtain ⟨part, member, inner⟩ := List.mem_flatten.mp present
  obtain ⟨i, ib, atRow⟩ := List.mem_iff_getElem.mp member
  have iBound : i < 64 := by simpa only [generated_length] using ib
  have rowEq : row generated i = part := by
    simp only [row, List.getElem?_eq_getElem ib, Option.getD_some, atRow]
  have partLength : part.length = 15 := rowEq ▸ generated_row_length i iBound
  obtain ⟨j, jb, atPoint⟩ := List.mem_iff_getElem.mp inner
  refine ⟨i, j, iBound, by simpa only [partLength] using jb, ?_⟩
  simp only [lookup, rowEq, List.getElem?_eq_getElem jb, Option.getD_some, atPoint]

theorem generated_valid (point : Coordinates) (present : point ∈ generated.flatten) :
    jacobian.Nonsingular point := by
  obtain ⟨i, j, ib, jb, rfl⟩ := generated_member present
  exact (generated_represents i j ib jb).1

theorem generated_z_nonzero (point : Coordinates) (present : point ∈ generated.flatten) : point 2 ≠ 0 := by
  obtain ⟨i, j, ib, jb, rfl⟩ := generated_member present
  intro zero
  exact generated_nonzero i j ib jb (Jacobian.Point.toAffine_of_Z_eq_zero zero)

def normalizePoint (point : Coordinates) : Fp × Fp :=
  SourceBatchInverse.affineWithInverse point (point 2)⁻¹

theorem normalizePoint_refines (point : Coordinates) (valid : jacobian.Nonsingular point)
    (nonzero : point 2 ≠ 0) :
    jacobian.Nonsingular (fromAffine (normalizePoint point)) ∧
      decode (fromAffine (normalizePoint point)) = decode point := by
  have shape : fromAffine (normalizePoint point) = ![point 0 / point 2 ^ 2, point 1 / point 2 ^ 3, 1] := by
    funext index
    fin_cases index <;>
      simp [fromAffine, normalizePoint, SourceBatchInverse.affineWithInverse,
        div_eq_mul_inv, pow_succ, mul_assoc]
  have equivalent := Jacobian.equiv_some_of_Z_ne_zero nonzero
  rw [shape]
  exact ⟨(Jacobian.nonsingular_of_equiv equivalent).mp valid,
    (Jacobian.Point.toAffine_of_equiv equivalent).symm⟩

def normalizedFlat : List (Fp × Fp) := SourceBatchInverse.normalize generated.flatten

/-- The actual prefix/reverse batch algorithm produces each corresponding
coordinate pair. This uses the derived nonzero generated Z values. -/
theorem normalizedFlat_eq : normalizedFlat = generated.flatten.map normalizePoint := by
  have nonzero : ∀ value ∈ generated.flatten.map (fun point => point 2), value ≠ 0 := by
    intro value present
    obtain ⟨point, member, rfl⟩ := List.mem_map.mp present
    exact generated_z_nonzero point member
  unfold normalizedFlat SourceBatchInverse.normalize
  rw [SourceBatchInverse.batch_eq _ nonzero]
  simp only [List.map_map, List.zipWith_map_right, List.zipWith_self]
  rfl

theorem normalizedFlat_length : normalizedFlat.length = 960 := by
  rw [normalizedFlat_eq, List.length_map, generated_flat_length]

/-- Source `out[15*i : 15*i+15]` for all 64 original rows. -/
def table : List (List (Fp × Fp)) :=
  (List.range 64).map fun i => (normalizedFlat.drop (15 * i)).take 15

def tableRow (index : Nat) : List (Fp × Fp) := (table[index]?).getD []
def entry (index digit : Nat) : Fp × Fp := ((tableRow index)[digit]?).getD (0, 0)

theorem table_length : table.length = 64 := by simp [table]

theorem tableRow_eq (index : Nat) (bounded : index < 64) :
    tableRow index = (normalizedFlat.drop (15 * index)).take 15 := by
  simp [tableRow, table, List.getElem?_range bounded]

theorem tableRow_length (index : Nat) (bounded : index < 64) : (tableRow index).length = 15 := by
  rw [tableRow_eq index bounded, List.length_take, List.length_drop, normalizedFlat_length]
  omega

theorem entry_eq (index digit : Nat) (ib : index < 64) (db : digit < 15) :
    entry index digit = normalizePoint (lookup (row generated index) digit) := by
  have lengths : ∀ part ∈ generated, part.length = 15 := by
    intro part present
    obtain ⟨i, bound, atRow⟩ := List.mem_iff_getElem.mp present
    have iBound : i < 64 := by simpa only [generated_length] using bound
    have same : row generated i = part := by
      simp only [row, List.getElem?_eq_getElem bound, Option.getD_some, atRow]
    exact same ▸ generated_row_length i iBound
  have flatAt := fixed_flat_at generated 15 lengths index digit (by simpa only [generated_length] using ib) db
  have read : digit < (row generated index).length := by rw [generated_row_length index ib]; exact db
  have lookupEq : lookup (row generated index) digit = (row generated index)[digit]'read := by
    simp only [lookup, List.getElem?_eq_getElem read, Option.getD_some]
  rw [entry, tableRow_eq index ib, List.getElem?_take_of_lt db, List.getElem?_drop,
    normalizedFlat_eq, List.getElem?_map, flatAt]
  change (((row generated index)[digit]?).map normalizePoint).getD (0, 0) = _
  rw [List.getElem?_eq_getElem read, Option.map_some, Option.getD_some, lookupEq]

/-- Every actual table lookup is in range and represents the exact
positive source coefficient, with no inverse/table correctness premise. -/
theorem entry_correct (index digit : Nat) (ib : index < 64) (db : digit < 15) :
    jacobian.Nonsingular (fromAffine (entry index digit)) ∧
      decode (fromAffine (entry index digit)) = ((digit + 1) * 16 ^ index) • generator := by
  have rep := generated_represents index digit ib db
  have zNonzero : lookup (row generated index) digit 2 ≠ 0 := by
    intro zero
    exact generated_nonzero index digit ib db (Jacobian.Point.toAffine_of_Z_eq_zero zero)
  rw [entry_eq index digit ib db]
  have normalized := normalizePoint_refines _ rep.1 zNonzero
  exact ⟨normalized.1, normalized.2.trans rep.2⟩

theorem entry_present (index digit : Nat) (ib : index < 64) (db : digit < 15) :
    (tableRow index)[digit]? = some (entry index digit) := by
  have bounded : digit < (tableRow index).length := by rw [tableRow_length index ib]; exact db
  simp only [entry, List.getElem?_eq_getElem bounded, Option.getD_some]

end PQSBImprove.Curve.SourceGeneratorTable
