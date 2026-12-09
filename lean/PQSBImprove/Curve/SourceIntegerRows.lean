/- The pinned fixed-generator row builder using literal integer modular
Jacobian addition. Its complete 960-point output is cast to the previously
proved source rows, with canonical ranges and nonzero Z derived rather
than supplied. Batch inversion and slicing are separate subsequent steps. -/
import PQSBImprove.Curve.SourceIntegerArithmetic
import PQSBImprove.Curve.SourceGeneratorTable

namespace PQSBImprove.Curve.SourceIntegerRows
open SourceIntegerArithmetic

def walk (base current : Coordinates) : Nat → List Coordinates × Coordinates
  | 0 => ([], current)
  | count + 1 =>
      let rest := walk base (add current base) count
      (current :: rest.1, rest.2)

theorem walk_canonical (base current : Coordinates) (count : Nat)
    (baseValid : Canonical base) (currentValid : Canonical current) :
    (∀ point ∈ (walk base current count).1, Canonical point) ∧
      Canonical (walk base current count).2 := by
  induction count generalizing current with
  | zero => exact ⟨by simp [walk], currentValid⟩
  | succ count ih =>
      have rest := ih (add current base) (add_canonical current base currentValid baseValid)
      refine ⟨?_, rest.2⟩
      intro point present
      simp only [walk, List.mem_cons] at present
      rcases present with rfl | present
      · exact currentValid
      · exact rest.1 point present

theorem walk_cast (base current : Coordinates) (count : Nat)
    (baseValid : Canonical base) (currentValid : Canonical current) :
    ((walk base current count).1.map cast, cast (walk base current count).2) =
      SourceGeneratorRows.walk (cast base) (cast current) count := by
  induction count generalizing current with
  | zero => rfl
  | succ count ih =>
      have rest := ih (add current base) (add_canonical current base currentValid baseValid)
      have lifted := congrArg (fun result : List SourceJacobian.Coordinates × SourceJacobian.Coordinates =>
        (cast current :: result.1, result.2)) rest
      simpa only [walk, SourceGeneratorRows.walk, List.map_cons,
        add_cast _ _ currentValid baseValid] using lifted

def buildRows : Nat → Coordinates → List (List Coordinates)
  | 0, _ => []
  | count + 1, base =>
      let row := walk base base 15
      row.1 :: buildRows count row.2

theorem buildRows_canonical (count : Nat) (base : Coordinates) (valid : Canonical base) :
    ∀ row ∈ buildRows count base, ∀ point ∈ row, Canonical point := by
  induction count generalizing base with
  | zero => simp [buildRows]
  | succ count ih =>
      have row := walk_canonical base base 15 valid valid
      intro part present point member
      simp only [buildRows, List.mem_cons] at present
      rcases present with rfl | present
      · exact row.1 point member
      · exact ih _ row.2 part present point member

theorem buildRows_cast (count : Nat) (base : Coordinates) (valid : Canonical base) :
    (buildRows count base).map (List.map cast) = SourceGeneratorRows.buildRows count (cast base) := by
  induction count generalizing base with
  | zero => rfl
  | succ count ih =>
      have row := walk_cast base base 15 valid valid
      have first := congrArg Prod.fst row
      have last := congrArg Prod.snd row
      dsimp only at first last
      rw [buildRows, List.map_cons, first,
        ih _ (walk_canonical base base 15 valid valid).2, last]
      rfl

def initial : Coordinates := ![(generatorX : Int), (generatorY : Int), 1]

theorem initial_canonical : Canonical initial := by
  unfold Canonical initial
  decide +kernel

theorem initial_cast : cast initial = SourceGeneratorRows.initial := by
  funext index
  fin_cases index <;> simp [SourceIntegerArithmetic.cast, initial, SourceGeneratorRows.initial]

def generated : List (List Coordinates) := buildRows 64 initial

theorem generated_canonical : ∀ row ∈ generated, ∀ point ∈ row, Canonical point :=
  buildRows_canonical 64 initial initial_canonical

theorem generated_cast : generated.map (List.map cast) = SourceGeneratorRows.generated := by
  rw [generated, buildRows_cast _ _ initial_canonical, initial_cast]
  rfl

theorem generated_flat_cast : generated.flatten.map cast = SourceGeneratorRows.generated.flatten := by
  rw [List.map_flatten, generated_cast]

theorem generated_flat_canonical (point : Coordinates) (present : point ∈ generated.flatten) : Canonical point := by
  obtain ⟨row, member, inner⟩ := List.mem_flatten.mp present
  exact generated_canonical row member point inner

theorem generated_flat_length : generated.flatten.length = 960 := by
  have mapped := congrArg List.length generated_flat_cast
  simpa only [List.length_map, SourceGeneratorRows.generated_flat_length] using mapped

/-- Every inverse input is a canonical nonzero integer and a nonzero
field element, derived from the actual generated row and group order. -/
theorem generated_z_nonzero (point : Coordinates) (present : point ∈ generated.flatten) :
    point 2 ≠ 0 ∧ (cast point) 2 ≠ 0 := by
  have member : cast point ∈ SourceGeneratorRows.generated.flatten := by
    rw [← generated_flat_cast]
    exact List.mem_map.mpr ⟨point, present, rfl⟩
  have nonzero := SourceGeneratorTable.generated_z_nonzero (cast point) member
  refine ⟨?_, nonzero⟩
  intro zero
  exact nonzero (by simp [SourceIntegerArithmetic.cast, zero])

theorem generated_valid (point : Coordinates) (present : point ∈ generated.flatten) :
    SourceJacobian.jacobian.Nonsingular (cast point) := by
  apply SourceGeneratorTable.generated_valid
  rw [← generated_flat_cast]
  exact List.mem_map.mpr ⟨point, present, rfl⟩

end PQSBImprove.Curve.SourceIntegerRows
