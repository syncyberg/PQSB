/- Integer-coordinate refinement of the pinned `_mul_point` table and
binary/four-bit loops. Every arithmetic step uses the literal modular
assignments, with canonical ranges derived throughout. The natural scalar
bit list is shared with the exact field-level source loop; no native
Python execution or outer modulo-wrapper equivalence is asserted. -/
import PQSBImprove.Curve.SourceIntegerArithmetic
import PQSBImprove.Curve.SourceScalarWindow

namespace PQSBImprove.Curve.SourceIntegerWindow
open SourceIntegerArithmetic

abbrev Affine := Int × Int

def fromAffine (point : Affine) : Coordinates := ![point.1, point.2, 1]

theorem fromAffine_canonical (point : Affine) (valid : AffineCanonical point) :
    Canonical (fromAffine point) := by
  intro index
  fin_cases index
  · exact valid.1
  · exact valid.2
  · change 0 ≤ (1 : Int) ∧ 1 < (fieldPrime : Int)
    decide +kernel

theorem fromAffine_cast (point : Affine) : cast (fromAffine point) =
    SourceJacobianAdd.fromAffine ((point.1 : Fp), (point.2 : Fp)) := by
  funext index
  fin_cases index <;> simp [SourceIntegerArithmetic.cast, fromAffine, SourceJacobianAdd.fromAffine]

def lookup (table : List Coordinates) (index : Nat) : Coordinates :=
  (table[index]?).getD infinity

theorem lookup_canonical (table : List Coordinates) (index : Nat)
    (valid : ∀ point ∈ table, Canonical point) : Canonical (lookup table index) := by
  unfold lookup
  cases found : table[index]? with
  | none => exact infinity_canonical
  | some point => exact valid point (List.mem_of_getElem? found)

theorem lookup_cast (table : List Coordinates) (index : Nat) :
    cast (lookup table index) = SourceScalarWindow.lookup (table.map cast) index := by
  unfold lookup SourceScalarWindow.lookup
  rw [List.getElem?_map]
  cases table[index]? <;> simp [infinity_cast]

def tableEntry (base : Affine) (table : List Coordinates) (index : Nat) : Coordinates :=
  if index % 2 = 0 then double (lookup table (index / 2))
  else addAffine (lookup table (index - 1)) base

def buildTable (base : Affine) : Nat → List Coordinates
  | 0 => [infinity, fromAffine base]
  | extra + 1 =>
      let table := buildTable base extra
      table ++ [tableEntry base table (extra + 2)]

theorem tableEntry_canonical (base : Affine) (table : List Coordinates) (index : Nat)
    (valid : AffineCanonical base) : Canonical (tableEntry base table index) := by
  unfold tableEntry
  split
  · exact double_canonical _
  · exact addAffine_canonical _ _ valid

theorem tableEntry_cast (base : Affine) (table : List Coordinates) (index : Nat)
    (valid : ∀ point ∈ table, Canonical point) :
    cast (tableEntry base table index) =
      SourceScalarWindow.tableEntry ((base.1 : Fp), (base.2 : Fp)) (table.map cast) index := by
  unfold tableEntry SourceScalarWindow.tableEntry
  split
  · rw [double_cast, lookup_cast]
  · rw [addAffine_cast _ _ (lookup_canonical _ _ valid), lookup_cast]

theorem buildTable_refines (base : Affine) (valid : AffineCanonical base) (extra : Nat) :
    (∀ point ∈ buildTable base extra, Canonical point) ∧
      (buildTable base extra).map cast =
        SourceScalarWindow.buildTable ((base.1 : Fp), (base.2 : Fp)) extra := by
  induction extra with
  | zero =>
      refine ⟨?_, ?_⟩
      · intro point present
        simp only [buildTable, List.mem_cons, List.not_mem_nil, or_false] at present
        rcases present with rfl | rfl
        · exact infinity_canonical
        · exact fromAffine_canonical base valid
      · simp only [buildTable, List.map_cons, List.map_nil, infinity_cast,
          fromAffine_cast, SourceScalarWindow.buildTable]
  | succ extra ih =>
      refine ⟨?_, ?_⟩
      · intro point present
        simp only [buildTable, List.mem_append, List.mem_singleton] at present
        rcases present with old | rfl
        · exact ih.1 point old
        · exact tableEntry_canonical _ _ _ valid
      · rw [buildTable, List.map_append, List.map_singleton, tableEntry_cast _ _ _ ih.1, ih.2]
        rfl

def fourDoubles (point : Coordinates) : Coordinates := double (double (double (double point)))

theorem fourDoubles_canonical (point : Coordinates) : Canonical (fourDoubles point) :=
  double_canonical _

theorem fourDoubles_cast (point : Coordinates) :
    cast (fourDoubles point) = SourceScalarWindow.fourDoubles (cast point) := by
  simp only [fourDoubles, SourceScalarWindow.fourDoubles, double_cast]

def bitStep (base : Affine) (state : Coordinates) (digit : Nat) : Coordinates :=
  let doubled := double state
  if digit = 1 then addAffine doubled base else doubled

def nibbleStep (base : Affine) (state : Coordinates) (digit : Nat) : Coordinates :=
  let doubled := fourDoubles state
  if digit = 0 then doubled else add doubled (lookup (buildTable base 14) digit)

theorem bitStep_refines (base : Affine) (valid : AffineCanonical base) (state : Coordinates)
    (digit : Nat) : Canonical (bitStep base state digit) ∧
    cast (bitStep base state digit) =
      SourceScalarWindow.bitStep ((base.1 : Fp), (base.2 : Fp)) (cast state) digit := by
  unfold bitStep SourceScalarWindow.bitStep
  dsimp only
  split
  · exact ⟨addAffine_canonical _ _ valid, by rw [addAffine_cast _ _ (double_canonical _), double_cast]⟩
  · exact ⟨double_canonical _, double_cast _⟩

theorem nibbleStep_refines (base : Affine) (valid : AffineCanonical base) (state : Coordinates)
    (digit : Nat) : Canonical (nibbleStep base state digit) ∧
    cast (nibbleStep base state digit) =
      SourceScalarWindow.nibbleStep ((base.1 : Fp), (base.2 : Fp)) (cast state) digit := by
  have table := buildTable_refines base valid 14
  have readValid := lookup_canonical (buildTable base 14) digit table.1
  unfold nibbleStep SourceScalarWindow.nibbleStep
  dsimp only
  split
  · exact ⟨fourDoubles_canonical _, fourDoubles_cast _⟩
  · refine ⟨add_canonical _ _ (fourDoubles_canonical _) readValid, ?_⟩
    rw [add_cast _ _ (fourDoubles_canonical _) readValid, fourDoubles_cast, lookup_cast, table.2]

/-- Whole-loop refinement retains every digit and its chronological state;
no result correctness or canonical-state premise is introduced after entry. -/
theorem fold_refines (digits : List Nat) (step : Coordinates → Nat → Coordinates)
    (fieldStep : SourceJacobian.Coordinates → Nat → SourceJacobian.Coordinates)
    (refines : ∀ state digit, Canonical (step state digit) ∧
      cast (step state digit) = fieldStep (cast state) digit)
    (state : Coordinates) (valid : Canonical state) :
    Canonical (digits.foldl step state) ∧
      cast (digits.foldl step state) = digits.foldl fieldStep (cast state) := by
  induction digits generalizing state with
  | nil => exact ⟨valid, rfl⟩
  | cons digit digits ih =>
      have head := refines state digit
      have tail := ih (step state digit) head.1
      exact ⟨tail.1, by simpa only [List.foldl_cons, head.2] using tail.2⟩

def mulPoint (scalar : Nat) (base : Affine) : Coordinates :=
  if scalar < 16 then
    (SourceScalarWindow.digits 2 (SourceScalarWindow.binaryWidth scalar) scalar).foldl
      (bitStep base) infinity
  else
    (SourceScalarWindow.digits 16 (SourceScalarWindow.nibbleWidth scalar) scalar).foldl
      (nibbleStep base) infinity

theorem mulPoint_refines (scalar : Nat) (base : Affine) (valid : AffineCanonical base) :
    Canonical (mulPoint scalar base) ∧
      cast (mulPoint scalar base) =
        SourceScalarWindow.mulPoint scalar ((base.1 : Fp), (base.2 : Fp)) := by
  unfold mulPoint SourceScalarWindow.mulPoint
  split
  · simpa only [infinity_cast] using fold_refines _ (bitStep base) _ (bitStep_refines base valid)
      infinity infinity_canonical
  · simpa only [infinity_cast] using fold_refines _ (nibbleStep base) _ (nibbleStep_refines base valid)
      infinity infinity_canonical

theorem mulPoint_correct (scalar : Nat) (base : Affine) (range : AffineCanonical base)
    (valid : SourceJacobian.jacobian.Nonsingular (SourceJacobianAdd.fromAffine ((base.1 : Fp), (base.2 : Fp)))) :
    Canonical (mulPoint scalar base) ∧
      SourceJacobian.jacobian.Nonsingular (cast (mulPoint scalar base)) ∧
      SourceJacobian.decode (cast (mulPoint scalar base)) =
        scalar • SourceJacobian.decode (SourceJacobianAdd.fromAffine ((base.1 : Fp), (base.2 : Fp))) := by
  have refined := mulPoint_refines scalar base range
  refine ⟨refined.1, ?_⟩
  rw [refined.2]
  exact SourceScalarWindow.mulPoint_correct scalar _ valid

end PQSBImprove.Curve.SourceIntegerWindow
