/- Literal integer fixed-generator normalization, row slicing and low-nibble
multiplication. The full table is constructed from actual integer rows,
its single inverse is proved well defined, and the final loop casts to
the proved field source algorithm. No table, inverse or result correctness
premise is supplied by the caller; Python VM execution remains separate. -/
import PQSBImprove.Curve.SourceIntegerRows
import PQSBImprove.Curve.SourceIntegerBatch
import PQSBImprove.Curve.SourceGeneratorMul

namespace PQSBImprove.Curve.SourceIntegerGenerator
open SourceIntegerArithmetic SourceIntegerInverse

abbrev Row := List (Int × Int)

def normalized : Row := SourceIntegerBatch.normalize SourceIntegerRows.generated.flatten

theorem normalized_cast : normalized.map castAffine = SourceGeneratorTable.normalizedFlat := by
  rw [normalized, SourceIntegerBatch.normalize_cast, SourceIntegerRows.generated_flat_cast]
  rfl

theorem normalized_canonical (point : Int × Int) (present : point ∈ normalized) :
    AffineCanonical point := SourceIntegerBatch.normalize_canonical _ point present

theorem inverse_valid :
    let values := SourceIntegerRows.generated.flatten.map (fun point => point 2)
    (SourceIntegerBatch.prefixes 1 values).2 *
      inverse fieldPrime (SourceIntegerBatch.prefixes 1 values).2 % (fieldPrime : Int) = 1 := by
  apply SourceIntegerBatch.inverse_valid
  intro value present
  obtain ⟨point, member, rfl⟩ := List.mem_map.mp present
  exact (SourceIntegerRows.generated_z_nonzero point member).2

/-- Exact original-index slices of the normalized output array. -/
def table : List Row := (List.range 64).map fun i => (normalized.drop (15 * i)).take 15

theorem table_cast : table.map (List.map castAffine) = SourceGeneratorTable.table := by
  simp only [table, List.map_map, SourceGeneratorTable.table]
  apply List.map_congr_left
  intro index _
  simp only [Function.comp_apply, List.map_take, List.map_drop, normalized_cast]

theorem table_canonical : ∀ row ∈ table, ∀ point ∈ row, AffineCanonical point := by
  intro row present point member
  obtain ⟨index, _, rfl⟩ := List.mem_map.mp present
  apply normalized_canonical
  exact List.mem_of_mem_drop (List.mem_of_mem_take member)

theorem table_length : table.length = 64 := by simp [table]

def read (row : Row) (digit : Nat) : Int × Int := (row[digit]?).getD (0, 0)

theorem read_canonical (row : Row) (digit : Nat)
    (valid : ∀ point ∈ row, AffineCanonical point) : AffineCanonical (read row digit) := by
  unfold read
  cases found : row[digit]? with
  | none =>
      change (0 ≤ (0 : Int) ∧ 0 < (fieldPrime : Int)) ∧ (0 ≤ (0 : Int) ∧ 0 < (fieldPrime : Int))
      decide +kernel
  | some point => exact valid point (List.mem_of_getElem? found)

theorem read_cast (row : Row) (digit : Nat) : castAffine (read row digit) =
    SourceGeneratorMul.read (row.map castAffine) digit := by
  unfold read SourceGeneratorMul.read
  rw [List.getElem?_map]
  cases row[digit]? <;> simp [castAffine]

def step (row : Row) (state : Coordinates) (digit : Nat) : Coordinates :=
  if digit = 0 then state else addAffine state (read row (digit - 1))

def run : List Row → Nat → Coordinates → Coordinates
  | [], _, state => state
  | row :: rows, scalar, state =>
      let updated := step row state (scalar % 16)
      let remaining := scalar / 16
      if remaining = 0 then updated else run rows remaining updated

theorem step_refines (row : Row) (state : Coordinates) (digit : Nat)
    (rowValid : ∀ point ∈ row, AffineCanonical point) (valid : Canonical state) :
    Canonical (step row state digit) ∧
      cast (step row state digit) = SourceGeneratorMul.step (row.map castAffine) (cast state) digit := by
  unfold step SourceGeneratorMul.step
  split
  · exact ⟨valid, rfl⟩
  · exact ⟨addAffine_canonical _ _ (read_canonical row _ rowValid),
      by rw [addAffine_cast _ _ valid]; exact congrArg (SourceJacobianAdd.sourceAddAffine (cast state)) (read_cast row _)⟩

theorem run_refines (rows : List Row) (scalar : Nat) (state : Coordinates)
    (rowsValid : ∀ row ∈ rows, ∀ point ∈ row, AffineCanonical point) (valid : Canonical state) :
    Canonical (run rows scalar state) ∧
      cast (run rows scalar state) =
        SourceGeneratorMul.run (rows.map (List.map castAffine)) scalar (cast state) := by
  induction rows generalizing scalar state with
  | nil => exact ⟨valid, rfl⟩
  | cons row rows ih =>
      have head := step_refines row state (scalar % 16) (rowsValid row (by simp)) valid
      have tailValid : ∀ part ∈ rows, ∀ point ∈ part, AffineCanonical point :=
        fun part present => rowsValid part (by simp [present])
      simp only [run, List.map_cons, SourceGeneratorMul.run]
      split
      · exact head
      · have result := ih (scalar / 16) (step row state (scalar % 16)) tailValid head.1
        exact ⟨result.1, by rw [result.2, head.2]⟩

def mulGenerator (scalar : Nat) : Coordinates := run table scalar infinity

theorem mulGenerator_refines (scalar : Nat) :
    Canonical (mulGenerator scalar) ∧
      cast (mulGenerator scalar) = SourceGeneratorMul.mulGenerator scalar := by
  have result := run_refines table scalar infinity table_canonical infinity_canonical
  simpa only [mulGenerator, table_cast, infinity_cast, SourceGeneratorMul.mulGenerator] using result

theorem mulGenerator_correct (scalar : Nat) (bounded : scalar < Encoding.scalarOrder) :
    Canonical (mulGenerator scalar) ∧
      SourceJacobian.jacobian.Nonsingular (cast (mulGenerator scalar)) ∧
      SourceJacobian.decode (cast (mulGenerator scalar)) = scalar • generator := by
  have result := mulGenerator_refines scalar
  refine ⟨result.1, ?_⟩
  rw [result.2]
  exact SourceGeneratorMul.mulGenerator_correct scalar bounded

theorem mulGenerator_affine (scalar : Nat) (bounded : scalar < Encoding.scalarOrder) :
    (affine (mulGenerator scalar)).map castAffine = Curve.coordinates (scalar • generator) := by
  have result := mulGenerator_correct scalar bounded
  rw [affine_refines _ result.1 result.2.1, result.2.2]

end PQSBImprove.Curve.SourceIntegerGenerator
