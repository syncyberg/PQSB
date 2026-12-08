/- Deterministic arithmetic of the pinned 113-cell SegWit key generator.
The formulas follow implementation-app/qsb2/p2wsh.py:47-57 and
qsb2/predicate.py:25-29 at upstream commit
3580b122962cca4089b92ae11cbd0ab1791682c5. The supported layouts have
maximum short-signature length 59. No Python/OS random-source property,
shuffle distribution, or conditioning on the commitment-collision check
is assumed by these arithmetic and finite-fiber theorems. -/
module
public import PQSBImprove.ECDSA.Scalars

@[expose] public section
namespace PQSBImprove.Generator.KeyMaterial
open Encoding Finset

/-- Upper endpoint returned by `predicate.bounds(59)`. -/
def radius : Nat := 2 ^ (8 * (59 - 28) - 1) - 1
def lower : Nat := radius + 1
def upper : Nat := (scalarOrder - 1) / 2 - radius
def width : Nat := (upper - lower + 1) / 113
def spread : Nat := width - 2 * radius - 1

abbrev Cell := Fin 113
abbrev Offset := Fin spread

/-- The generator draws one offset in each permuted cell. -/
def scalar (cell : Cell) (offset : Offset) : Nat :=
  lower + cell.val * width + offset.val

theorem radius_eq : radius = 2 ^ 247 - 1 := by decide +kernel
theorem radius_eq_Lmax : radius = PQSB.Lmax (59 - 28) := rfl
theorem lower_eq : lower = 2 ^ 247 := by decide +kernel
theorem lower_pos : 0 < lower := by decide +kernel
theorem width_partition : width = spread + 2 * radius + 1 := by decide +kernel
theorem width_budget : lower + 113 * width ≤ upper + 1 := by decide +kernel
theorem upper_gap : 2 * upper + 2 * radius < scalarOrder := by decide +kernel
theorem upper_lt_order : upper < scalarOrder := by decide +kernel
theorem spread_ge : 2 ^ 244 ≤ spread := by decide +kernel
theorem spread_lt : spread < 2 ^ 245 := by decide +kernel
theorem spread_pos : 0 < spread := by decide +kernel

theorem scalar_bounds (cell : Cell) (offset : Offset) :
    lower ≤ scalar cell offset ∧ scalar cell offset ≤ upper := by
  have cellBound : cell.val ≤ 112 := by omega
  have scaled := Nat.mul_le_mul_right width cellBound
  have budget := width_budget
  have partition := width_partition
  have offsetBound := offset.isLt
  simp only [scalar]
  omega

theorem scalar_range (cell : Cell) (offset : Offset) :
    0 < scalar cell offset ∧ scalar cell offset < scalarOrder := by
  have bounds := scalar_bounds cell offset
  have positive := lower_pos
  have upperBound := upper_lt_order
  omega

theorem scalar_low (cell : Cell) (offset : Offset) :
    scalar cell offset ≤ (scalarOrder - 1) / 2 :=
  (scalar_bounds cell offset).2.trans (Nat.sub_le _ _)

/-- Every generated scalar has exactly the same 32-byte positive DER payload,
including the leading-zero case at the bottom of the first cell. -/
theorem scalar_derLen (cell : Cell) (offset : Offset) : PQSB.derLen (scalar cell offset) = 32 := by
  apply (PQSB.derLen_eq_iff (scalar_range cell offset).1 (by decide)).mpr
  have minimum : PQSB.Lmax (32 - 1) < lower := by decide +kernel
  have maximum : upper ≤ PQSB.Lmax 32 := by decide +kernel
  exact ⟨minimum.trans_le (scalar_bounds cell offset).1, (scalar_bounds cell offset).2.trans maximum⟩

theorem opening_der_length (cell : Cell) (offset : Offset) :
    PQSB.derLen PQSB.secpR + PQSB.derLen (scalar cell offset) + 7 = 60 := by
  rw [PQSB.derLen_secpR, scalar_derLen]

/-- Different cells leave strictly more than twice the acceptance radius. -/
theorem scalar_ordered_gap {left right : Cell} (ordered : left.val < right.val)
    (a b : Offset) : scalar left a + 2 * radius < scalar right b := by
  have next : left.val + 1 ≤ right.val := ordered
  have scaled := Nat.mul_le_mul_right width next
  have partition := width_partition
  have offsetBound := a.isLt
  simp only [Nat.add_mul, Nat.one_mul] at scaled
  simp only [scalar]
  omega

theorem scalar_offset_injective (cell : Cell) : Function.Injective (scalar cell) := by
  intro left right same
  apply Fin.ext
  simp only [scalar] at same
  omega

theorem scalar_cell_ne {left right : Cell} (different : left ≠ right) (a b : Offset) :
    scalar left a ≠ scalar right b := by
  have values : left.val ≠ right.val := fun same => different (Fin.ext same)
  rcases lt_or_gt_of_ne values with ordered | ordered
  · have gap := scalar_ordered_gap ordered a b
    omega
  · have gap := scalar_ordered_gap ordered b a
    omega

/-- A permutation preserves the source's distinct-cell invariant for every
choice of offsets, without a distributional assumption on either input. -/
def generated (cells : Equiv.Perm Cell) (offsets : Cell → Offset) : Cell → Nat :=
  fun index => scalar (cells index) (offsets index)

theorem generated_injective (cells : Equiv.Perm Cell) (offsets : Cell → Offset) :
    Function.Injective (generated cells offsets) := by
  intro left right same
  by_contra different
  exact scalar_cell_ne (fun equal => different (cells.injective equal)) _ _ same

theorem generated_range (cells : Equiv.Perm Cell) (offsets : Cell → Offset) (index : Cell) :
    0 < generated cells offsets index ∧ generated cells offsets index < scalarOrder :=
  scalar_range _ _

/-- Both arcs between the two scalar representatives exceed twice the radius.
This stronger pairwise statement in particular covers adjacent sorted signed
scalars and the wraparound gap checked by the source's `check_setup`. -/
def CircularSeparated (left right : Nat) : Prop :=
  (left + 2 * radius < right ∧ right + 2 * radius < left + scalarOrder) ∨
    (right + 2 * radius < left ∧ left + 2 * radius < right + scalarOrder)

theorem CircularSeparated.symm {left right : Nat}
    (separated : CircularSeparated left right) : CircularSeparated right left := by
  rcases separated with forward | backward
  · exact Or.inr forward
  · exact Or.inl backward

theorem CircularSeparated.ne {left right : Nat}
    (separated : CircularSeparated left right) : left ≠ right := by
  rcases separated with ⟨forward, _⟩ | ⟨backward, _⟩ <;> omega

theorem CircularSeparated.neg {left right : Nat}
    (leftBound : left < scalarOrder) (rightBound : right < scalarOrder)
    (separated : CircularSeparated left right) :
    CircularSeparated (scalarOrder - left) (scalarOrder - right) := by
  rcases separated with ⟨forward, backward⟩ | ⟨backward, forward⟩
  · right
    constructor <;> omega
  · left
    constructor <;> omega

theorem scalar_circular_separated {left right : Cell} (different : left ≠ right) (a b : Offset) :
    CircularSeparated (scalar left a) (scalar right b) := by
  have leftBounds := scalar_bounds left a
  have rightBounds := scalar_bounds right b
  have middleGap := upper_gap
  have values : left.val ≠ right.val := fun same => different (Fin.ext same)
  rcases lt_or_gt_of_ne values with ordered | ordered
  · exact Or.inl ⟨scalar_ordered_gap ordered a b, by omega⟩
  · exact Or.inr ⟨scalar_ordered_gap ordered b a, by omega⟩

/-- A positive scalar is separated from every negative scalar, including its
own negative, both across the half-order boundary and across zero. -/
theorem scalar_neg_circular_separated (left right : Cell) (a b : Offset) :
    CircularSeparated (scalar left a) (scalarOrder - scalar right b) := by
  have leftBounds := scalar_bounds left a
  have rightBounds := scalar_bounds right b
  have middleGap := upper_gap
  have minimum : lower = radius + 1 := rfl
  left
  constructor <;> omega

/-- `false` selects s and `true` selects n-s, as in the source's signed table. -/
def signedGenerated (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    (index : Bool × Cell) : Nat :=
  if index.1 then scalarOrder - generated cells offsets index.2
  else generated cells offsets index.2

theorem signedGenerated_range (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    (index : Bool × Cell) :
    0 < signedGenerated cells offsets index ∧ signedGenerated cells offsets index < scalarOrder := by
  have range := generated_range cells offsets index.2
  unfold signedGenerated
  split <;> omega

attribute [local irreducible] scalar

theorem signedGenerated_separated (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    {left right : Bool × Cell} (different : left ≠ right) :
    CircularSeparated (signedGenerated cells offsets left) (signedGenerated cells offsets right) := by
  rcases left with ⟨leftSign, leftIndex⟩
  rcases right with ⟨rightSign, rightIndex⟩
  have sameSign (sign : Bool) (different : (sign, leftIndex) ≠ (sign, rightIndex)) :
      cells leftIndex ≠ cells rightIndex := by
    intro equalCells
    exact different (Prod.ext rfl (cells.injective equalCells))
  cases leftSign <;> cases rightSign <;>
    simp only [signedGenerated, generated, Bool.false_eq_true, ↓reduceIte]
  · exact scalar_circular_separated (sameSign false different)
      (offsets leftIndex) (offsets rightIndex)
  · exact scalar_neg_circular_separated (cells leftIndex) (cells rightIndex)
      (offsets leftIndex) (offsets rightIndex)
  · exact (scalar_neg_circular_separated (cells rightIndex) (cells leftIndex)
      (offsets rightIndex) (offsets leftIndex)).symm
  · exact CircularSeparated.neg
      (scalar_range (cells leftIndex) (offsets leftIndex)).2
      (scalar_range (cells rightIndex) (offsets rightIndex)).2
      (scalar_circular_separated (sameSign true different) (offsets leftIndex) (offsets rightIndex))

theorem signedGenerated_injective (cells : Equiv.Perm Cell) (offsets : Cell → Offset) :
    Function.Injective (signedGenerated cells offsets) := by
  intro left right same
  by_contra different
  exact (signedGenerated_separated cells offsets different).ne same

/-- The finite fiber for a fixed cell. Uniformity of actual `randbelow` calls
is not part of this definition or its cardinality theorem. -/
def fiber (cell : Cell) (value : Nat) : Finset Offset :=
  univ.filter fun offset => scalar cell offset = value

theorem fiber_card_le (cell : Cell) (value : Nat) : (fiber cell value).card ≤ 1 := by
  apply card_le_one.mpr
  intro left leftMember right rightMember
  exact scalar_offset_injective cell
    ((mem_filter.mp leftMember).2.trans (mem_filter.mp rightMember).2.symm)

/-- The point mass in the finite ideal experiment that samples a uniform
offset in a fixed cell. This does not model a successful returned Python key
conditioned on the separate HASH160-commitment collision check. -/
def idealPointMass (cell : Cell) (value : Nat) : ℚ :=
  (fiber cell value).card / (spread : ℚ)

theorem idealPointMass_le (cell : Cell) (value : Nat) :
    idealPointMass cell value ≤ 1 / (spread : ℚ) := by
  apply div_le_div_of_nonneg_right
  · exact_mod_cast fiber_card_le cell value
  · exact_mod_cast (Nat.le_of_lt spread_pos)

end PQSBImprove.Generator.KeyMaterial
