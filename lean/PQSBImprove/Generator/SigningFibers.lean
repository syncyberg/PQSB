/- Exact scalar signing fibers for eight fixed signed candidates. Nine
messages are reparameterized by one common translation and eight adjacent
doubled differences. The zero-key exclusions are counted jointly, without
assuming independence between the eight overlapping message pairs. These
finite counts are not a concrete SHA model or a first-success simulator. -/
module
public import PQSBImprove.Generator.SourceItems
public import PQSB.Counting
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.List.Enum

@[expose] public section
namespace PQSBImprove.Generator.SigningFibers
open KeyMaterial UniqueSigning SourceItems Encoding Finset

local instance : NeZero scalarOrder := ⟨by decide +kernel⟩
abbrev Block := Fin 9 → Scalar
abbrev Rows := Fin 8 → Scalar
abbrev Assignment := Fin 8 → Candidate

/-- Source offsets reconstructed by integrating the doubled differences. -/
def offsets (rows : Rows) : Block := Fin.partialSum (fun i => rows i * (2 : Scalar)⁻¹)
def reconstruct (base : Scalar) (rows : Rows) : Block := fun i => base + offsets rows i

theorem offsets_zero (rows : Rows) : offsets rows 0 = 0 := Fin.partialSum_zero _
theorem offsets_step (rows : Rows) (index : Fin 8) :
    offsets rows index.succ = offsets rows index.castSucc + rows index * (2 : Scalar)⁻¹ :=
  Fin.partialSum_succ _ _

theorem reconstruct_diffs (base : Scalar) (rows : Rows) : PQSB.diffs (reconstruct base rows) = (base, rows) := by
  apply Prod.ext
  · simp only [PQSB.diffs, reconstruct, offsets_zero, add_zero]
  · funext index
    simp only [PQSB.diffs, PQSB.dAt, reconstruct, offsets_step]
    have two : (2 : Scalar) ≠ 0 := by decide +kernel
    field_simp [two]
    ring

/-- The literal upstream adjacent-difference bijection with an explicit
finite-sum inverse, specialized to the nine messages used by this signer. -/
def coordinates : Block ≃ Scalar × Rows where
  toFun := PQSB.diffs
  invFun := fun pair => reconstruct pair.1 pair.2
  left_inv := by
    intro block
    apply PQSB.diffs_injective (q := scalarOrder) (show scalarOrder ≠ 2 from PQSB.secpQ_ne_two)
    exact reconstruct_diffs _ _
  right_inv := fun pair => reconstruct_diffs pair.1 pair.2

theorem reconstruct_coordinates (block : Block) : reconstruct (block 0) (PQSB.dAt block) = block :=
  coordinates.symm_apply_apply block

theorem scalarFold_min (value : Scalar) : scalarFold value = min value.val (-value).val := by
  by_cases zero : value = 0
  · simp only [zero, scalarFold, neg_zero, ZMod.val_zero, min_eq_left (Nat.zero_le _)]
  · rw [scalarFold, ZMod.neg_val, ite_eq_right zero]

theorem window_mem (limit : Nat) (small : 2 * limit < scalarOrder) (value : Scalar) :
    value ∈ PQSB.window scalarOrder limit ↔ 0 < scalarFold value ∧ scalarFold value ≤ limit := by
  rw [PQSB.mem_window_iff_val small, scalarFold_min]

def exactWindow (lower upper : Nat) : Finset Scalar :=
  PQSB.window scalarOrder upper \ PQSB.window scalarOrder (lower - 1)

theorem window_subset {lower upper : Nat} (ordered : lower ≤ upper) :
    PQSB.window scalarOrder lower ⊆ PQSB.window scalarOrder upper := by
  intro value member
  obtain ⟨i, positive, bounded, sign⟩ := PQSB.mem_window.mp member
  exact PQSB.mem_window.mpr ⟨i, positive, bounded.trans ordered, sign⟩

theorem mem_exactWindow {lower upper : Nat} (positive : 0 < lower) (ordered : lower ≤ upper)
    (small : 2 * upper < scalarOrder) (value : Scalar) :
    value ∈ exactWindow lower upper ↔ lower ≤ scalarFold value ∧ scalarFold value ≤ upper := by
  rw [exactWindow, mem_sdiff, window_mem _ small,
    window_mem _ (show 2 * (lower - 1) < scalarOrder by omega)]
  omega

theorem exactWindow_card {lower upper : Nat} (positive : 0 < lower) (ordered : lower ≤ upper)
    (small : 2 * upper < scalarOrder) :
    (exactWindow lower upper).card = 2 * (upper - lower + 1) := by
  rw [exactWindow, card_sdiff_of_subset (window_subset (show lower - 1 ≤ upper by omega)),
    PQSB.card_window small, PQSB.card_window (show 2 * (lower - 1) < scalarOrder by omega)]
  omega

theorem length_bounds {length : Nat} (valid : 30 ≤ length) (bounded : length ≤ 59) :
    0 < lowerBound length ∧ lowerBound length ≤ upperBound length ∧ 2 * upperBound length < scalarOrder := by
  interval_cases length <;> decide +kernel

/-- Differences accepted at one exact length, with the assignment's sign
fixed. This is one translated window, not the union over both signs. -/
def rowSet (length : Nat) (signed : Scalar) : Finset Scalar :=
  (exactWindow (lowerBound length) (upperBound length)).image (fun value => value - signed)

def rowSize (length : Nat) : Nat := 2 * (upperBound length - lowerBound length + 1)

theorem mem_rowSet {length : Nat} (valid : 30 ≤ length) (bounded : length ≤ 59)
    (signed difference : Scalar) :
    difference ∈ rowSet length signed ↔
      lowerBound length ≤ scalarFold (difference + signed) ∧ scalarFold (difference + signed) ≤ upperBound length := by
  have limits := length_bounds valid bounded
  rw [rowSet, mem_image]
  constructor
  · rintro ⟨value, member, rfl⟩
    rw [sub_add_cancel]
    exact (mem_exactWindow limits.1 limits.2.1 limits.2.2 value).mp member
  · intro member
    exact ⟨difference + signed, (mem_exactWindow limits.1 limits.2.1 limits.2.2 _).mpr member,
      add_sub_cancel_right _ _⟩

theorem rowSet_card {length : Nat} (valid : 30 ≤ length) (bounded : length ≤ 59) (signed : Scalar) :
    (rowSet length signed).card = rowSize length := by
  have limits := length_bounds valid bounded
  rw [rowSet, card_image_of_injective _ (show Function.Injective (fun value : Scalar => value - signed) from sub_left_injective),
    exactWindow_card limits.1 limits.2.1 limits.2.2]
  rfl

theorem rowSize_pos {length : Nat} (valid : 30 ≤ length) (bounded : length ≤ 59) : 0 < rowSize length := by
  have limits := length_bounds valid bounded
  unfold rowSize
  omega

def signedAt (cells : Equiv.Perm Cell) (noise : Cell → Offset) (assignment : Assignment) (index : Fin 8) : Scalar :=
  signedScalar (generated cells noise (assignment index).2) (assignment index).1

def rowVectors (cells : Equiv.Perm Cell) (noise : Cell → Offset) (lengths : Fin 8 → Nat)
    (assignment : Assignment) : Finset Rows :=
  Fintype.piFinset (fun index => rowSet (lengths index) (signedAt cells noise assignment index))

def BlocksPass (cells : Equiv.Perm Cell) (noise : Cell → Offset) (lengths : Fin 8 → Nat)
    (assignment : Assignment) (block : Block) : Prop :=
  ∀ index : Fin 8, SourcePass cells noise (lengths index) (block index.succ).val (block index.castSucc).val (assignment index)

instance (cells : Equiv.Perm Cell) (noise : Cell → Offset) (lengths : Fin 8 → Nat)
    (assignment : Assignment) (block : Block) : Decidable (BlocksPass cells noise lengths assignment block) := by
  unfold BlocksPass SourcePass
  infer_instance

def blocks (cells : Equiv.Perm Cell) (noise : Cell → Offset) (lengths : Fin 8 → Nat)
    (assignment : Assignment) : Finset Block := univ.filter (BlocksPass cells noise lengths assignment)

theorem blocksPass_rows (cells : Equiv.Perm Cell) (noise : Cell → Offset) (lengths : Fin 8 → Nat)
    (assignment : Assignment) (valid : ∀ index, 30 ≤ lengths index) (bounded : ∀ index, lengths index ≤ 59)
    (block : Block) : BlocksPass cells noise lengths assignment block ↔
      PQSB.dAt block ∈ rowVectors cells noise lengths assignment := by
  simp only [BlocksPass, rowVectors, Fintype.mem_piFinset, mem_rowSet (valid _) (bounded _),
    SourcePass, valid, true_and, folded_eq, difference, ZMod.natCast_zmod_val, signedAt, PQSB.dAt]
  have commute (a b : Scalar) : (a - b) * 2 = 2 * (a - b) := mul_comm _ _
  simp only [commute]

theorem rowVectors_card (cells : Equiv.Perm Cell) (noise : Cell → Offset) (lengths : Fin 8 → Nat)
    (assignment : Assignment) (valid : ∀ index, 30 ≤ lengths index) (bounded : ∀ index, lengths index ≤ 59) :
    (rowVectors cells noise lengths assignment).card = ∏ index, rowSize (lengths index) := by
  rw [rowVectors, Fintype.card_piFinset]
  apply prod_congr rfl
  intro index _
  exact rowSet_card (valid index) (bounded index) _

/-- The exact count before items_ok is identical for every fixed signed
assignment, with no pairwise-independence premise. -/
theorem blocks_card (cells : Equiv.Perm Cell) (noise : Cell → Offset) (lengths : Fin 8 → Nat)
    (assignment : Assignment) (valid : ∀ index, 30 ≤ lengths index) (bounded : ∀ index, lengths index ≤ 59) :
    (blocks cells noise lengths assignment).card = scalarOrder * ∏ index, rowSize (lengths index) := by
  unfold blocks
  simp_rw [blocksPass_rows cells noise lengths assignment valid bounded]
  rw [PQSB.card_dAt_mem (q := scalarOrder) (show scalarOrder ≠ 2 from PQSB.secpQ_ne_two), rowVectors_card cells noise lengths assignment valid bounded]

def centerAt (cells : Equiv.Perm Cell) (noise : Cell → Offset) (assignment : Assignment) (index : Fin 8) : Scalar :=
  center (generated cells noise (assignment index).2) (assignment index).1

/-- Each gate excludes at most two values of the same base coordinate.
The other eight coordinates move by fixed offsets determined by the rows. -/
def badAt (cells : Equiv.Perm Cell) (noise : Cell → Offset) (assignment : Assignment)
    (rows : Rows) (index : Fin 8) : Finset Scalar :=
  {centerAt cells noise assignment index - offsets rows index.castSucc,
    -centerAt cells noise assignment index - offsets rows index.succ}

def badBases (cells : Equiv.Perm Cell) (noise : Cell → Offset) (assignment : Assignment)
    (rows : Rows) : Finset Scalar := univ.biUnion (badAt cells noise assignment rows)

def goodBases (cells : Equiv.Perm Cell) (noise : Cell → Offset) (assignment : Assignment)
    (rows : Rows) : Finset Scalar := univ \ badBases cells noise assignment rows

def ItemsPass (cells : Equiv.Perm Cell) (noise : Cell → Offset) (assignment : Assignment) (block : Block) : Prop :=
  ∀ index : Fin 8,
    (items (block index.succ).val (block index.castSucc).val
      (generated cells noise (assignment index).2) (assignment index).1).isSome = true

instance (cells : Equiv.Perm Cell) (noise : Cell → Offset) (assignment : Assignment) (block : Block) :
    Decidable (ItemsPass cells noise assignment block) := by
  unfold ItemsPass
  infer_instance

theorem mem_badAt (cells : Equiv.Perm Cell) (noise : Cell → Offset) (assignment : Assignment)
    (rows : Rows) (index : Fin 8) (base : Scalar) :
    base ∈ badAt cells noise assignment rows index ↔
      base + offsets rows index.castSucc = centerAt cells noise assignment index ∨
      base + offsets rows index.succ = -centerAt cells noise assignment index := by
  simp only [badAt, mem_insert, mem_singleton, eq_sub_iff_add_eq]

theorem mem_goodBases (cells : Equiv.Perm Cell) (noise : Cell → Offset) (assignment : Assignment)
    (rows : Rows) (base : Scalar) :
    base ∈ goodBases cells noise assignment rows ↔ ItemsPass cells noise assignment (reconstruct base rows) := by
  simp only [goodBases, mem_sdiff, mem_univ, true_and, badBases, mem_biUnion,
    mem_univ, true_and, mem_badAt, not_exists, not_or, ItemsPass, items_isSome_iff,
    reconstruct, ZMod.natCast_zmod_val, centerAt]

theorem badAt_card_le (cells : Equiv.Perm Cell) (noise : Cell → Offset) (assignment : Assignment)
    (rows : Rows) (index : Fin 8) : (badAt cells noise assignment rows index).card ≤ 2 := card_le_two

/-- A union bound on the common base coordinate; the eight exclusions need
not be disjoint or independent, and may refer to adjacent shared digests. -/
theorem badBases_card_le (cells : Equiv.Perm Cell) (noise : Cell → Offset) (assignment : Assignment)
    (rows : Rows) : (badBases cells noise assignment rows).card ≤ 16 := by
  calc
    _ ≤ ∑ index : Fin 8, (badAt cells noise assignment rows index).card := card_biUnion_le
    _ ≤ ∑ _index : Fin 8, 2 := sum_le_sum (fun index _ => badAt_card_le cells noise assignment rows index)
    _ = 16 := by simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

theorem goodBases_card (cells : Equiv.Perm Cell) (noise : Cell → Offset) (assignment : Assignment)
    (rows : Rows) :
    (goodBases cells noise assignment rows).card = scalarOrder - (badBases cells noise assignment rows).card := by
  rw [goodBases, card_sdiff_of_subset (subset_univ _), card_univ, ZMod.card]

theorem goodBases_card_ge (cells : Equiv.Perm Cell) (noise : Cell → Offset) (assignment : Assignment)
    (rows : Rows) : scalarOrder - 16 ≤ (goodBases cells noise assignment rows).card := by
  rw [goodBases_card]
  exact Nat.sub_le_sub_left (badBases_card_le cells noise assignment rows) scalarOrder

def acceptedBlocks (cells : Equiv.Perm Cell) (noise : Cell → Offset) (lengths : Fin 8 → Nat)
    (assignment : Assignment) : Finset Block :=
  (blocks cells noise lengths assignment).filter (ItemsPass cells noise assignment)

/-- Swap the constructive affine coordinates into a sigma type for exact
finite fiber summation. -/
def fiberCoordinates : Block ≃ (Σ _rows : Rows, Scalar) where
  toFun := fun block => ⟨PQSB.dAt block, block 0⟩
  invFun := fun pair => reconstruct pair.2 pair.1
  left_inv := reconstruct_coordinates
  right_inv := by
    rintro ⟨rows, base⟩
    have same := reconstruct_diffs base rows
    have rowEq := congrArg Prod.snd same
    have baseEq := congrArg Prod.fst same
    simp only [PQSB.diffs] at rowEq baseEq
    simp only [rowEq, baseEq]

theorem acceptedBlocks_card_sum (cells : Equiv.Perm Cell) (noise : Cell → Offset) (lengths : Fin 8 → Nat)
    (assignment : Assignment) (valid : ∀ index, 30 ≤ lengths index) (bounded : ∀ index, lengths index ≤ 59) :
    (acceptedBlocks cells noise lengths assignment).card =
      ∑ rows ∈ rowVectors cells noise lengths assignment, (goodBases cells noise assignment rows).card := by
  rw [← card_sigma]
  apply card_bijective fiberCoordinates fiberCoordinates.bijective
  intro block
  simp only [acceptedBlocks, mem_filter, blocks, mem_univ, true_and, mem_sigma, fiberCoordinates, Equiv.coe_fn_mk,
    blocksPass_rows cells noise lengths assignment valid bounded, mem_goodBases, reconstruct_coordinates]

/-- Joint lower count after all eight zero-key checks, preserving shared
message dependence and the exact-length constraints of the chosen signs. -/
theorem acceptedBlocks_card_lower (cells : Equiv.Perm Cell) (noise : Cell → Offset) (lengths : Fin 8 → Nat)
    (assignment : Assignment) (valid : ∀ index, 30 ≤ lengths index) (bounded : ∀ index, lengths index ≤ 59) :
    (scalarOrder - 16) * (∏ index, rowSize (lengths index)) ≤
      (acceptedBlocks cells noise lengths assignment).card := by
  rw [acceptedBlocks_card_sum cells noise lengths assignment valid bounded,
    ← rowVectors_card cells noise lengths assignment valid bounded]
  calc
    _ = ∑ _rows ∈ rowVectors cells noise lengths assignment, (scalarOrder - 16) := by
      simp only [sum_const, nsmul_eq_mul, Nat.cast_id, Nat.mul_comm]
    _ ≤ _ := sum_le_sum (fun rows _ => goodBases_card_ge cells noise assignment rows)

theorem acceptedBlocks_card_upper (cells : Equiv.Perm Cell) (noise : Cell → Offset) (lengths : Fin 8 → Nat)
    (assignment : Assignment) (valid : ∀ index, 30 ≤ lengths index) (bounded : ∀ index, lengths index ≤ 59) :
    (acceptedBlocks cells noise lengths assignment).card ≤ scalarOrder * (∏ index, rowSize (lengths index)) := by
  rw [← blocks_card cells noise lengths assignment valid bounded]
  exact card_le_card (filter_subset _ _)

theorem acceptedBlocks_card_pos (cells : Equiv.Perm Cell) (noise : Cell → Offset) (lengths : Fin 8 → Nat)
    (assignment : Assignment) (valid : ∀ index, 30 ≤ lengths index) (bounded : ∀ index, lengths index ≤ 59) :
    0 < (acceptedBlocks cells noise lengths assignment).card := by
  have rowPositive : 0 < ∏ index, rowSize (lengths index) :=
    prod_pos (fun index _ => rowSize_pos (valid index) (bounded index))
  have remaining : 0 < scalarOrder - 16 := by decide +kernel
  exact (Nat.mul_pos remaining rowPositive).trans_le
    (acceptedBlocks_card_lower cells noise lengths assignment valid bounded)

/-- A count-ratio correction for this filter alone. It is not an assertion
that the production signer or a first-plan simulator has Gamma equal to one. -/
def keyFilterFactor : ℚ := (scalarOrder : ℚ) / ((scalarOrder - 16 : Nat) : ℚ)

theorem conditioning_loss_le (cells : Equiv.Perm Cell) (noise : Cell → Offset) (lengths : Fin 8 → Nat)
    (assignment : Assignment) (valid : ∀ index, 30 ≤ lengths index) (bounded : ∀ index, lengths index ≤ 59) :
    ((blocks cells noise lengths assignment).card : ℚ) /
      (acceptedBlocks cells noise lengths assignment).card ≤ keyFilterFactor := by
  have positive : 0 < ((acceptedBlocks cells noise lengths assignment).card : ℚ) := by
    exact_mod_cast acceptedBlocks_card_pos cells noise lengths assignment valid bounded
  have remaining : 0 < ((scalarOrder - 16 : Nat) : ℚ) := by decide +kernel
  have lower : ((scalarOrder - 16 : Nat) : ℚ) * (∏ index, rowSize (lengths index) : Nat) ≤
      ((acceptedBlocks cells noise lengths assignment).card : ℚ) := by
    exact_mod_cast acceptedBlocks_card_lower cells noise lengths assignment valid bounded
  rw [keyFilterFactor, blocks_card cells noise lengths assignment valid bounded, Nat.cast_mul]
  apply (div_le_div_iff₀ positive remaining).mpr
  calc
    _ = (scalarOrder : ℚ) * (((scalarOrder - 16 : Nat) : ℚ) * (∏ index, rowSize (lengths index) : Nat)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left lower (by positivity)

theorem keyFilterFactor_lt : keyFilterFactor < 1 + 1 / (2 : ℚ) ^ 251 := by decide +kernel

/-- Every two fixed signed assignments have the same pre-filter count, so
their post-filter count ratio is controlled by the same joint correction. -/
theorem assignment_count_ratio_le (cells : Equiv.Perm Cell) (noise : Cell → Offset) (lengths : Fin 8 → Nat)
    (left right : Assignment) (valid : ∀ index, 30 ≤ lengths index) (bounded : ∀ index, lengths index ≤ 59) :
    ((acceptedBlocks cells noise lengths left).card : ℚ) /
      (acceptedBlocks cells noise lengths right).card ≤ keyFilterFactor := by
  have positive : 0 ≤ ((acceptedBlocks cells noise lengths right).card : ℚ) := by positivity
  calc
    _ ≤ ((blocks cells noise lengths right).card : ℚ) / (acceptedBlocks cells noise lengths right).card := by
      apply div_le_div_of_nonneg_right _ positive
      have upper := acceptedBlocks_card_upper cells noise lengths left valid bounded
      rw [← blocks_card cells noise lengths right valid bounded] at upper
      exact_mod_cast upper
    _ ≤ _ := conditioning_loss_le cells noise lengths right valid bounded

/-- The finite gate predicate is exactly the source's ordered items_ok list
filter. Original natural digest inputs may exceed n; only their proved
scalar interpretations are used by the zero-key arithmetic. -/
theorem itemsOk_iff_itemsPass (cells : Equiv.Perm Cell) (noise : Cell → Offset) (assignment : Assignment)
    (digests : Nat → Nat) (block : Block)
    (messages : ∀ index : Fin 9, (digests index.val : Scalar) = block index) :
    itemsOk digests (generated cells noise) (List.ofFn assignment) = true ↔
      ItemsPass cells noise assignment block := by
  simp only [itemsOk, List.all_eq_true, List.forall_mem_zipIdx', List.length_ofFn, List.getElem_ofFn,
    ItemsPass, items_isSome_iff, ZMod.natCast_zmod_val]
  constructor
  · intro source index
    have checked := source index.val index.isLt
    have before := messages index.castSucc
    have after := messages index.succ
    simp only [Fin.val_castSucc, Fin.val_succ] at before after
    simpa only [before, after] using checked
  · intro checked index bounded
    have accepted := checked ⟨index, bounded⟩
    have before := messages (⟨index, bounded⟩ : Fin 8).castSucc
    have after := messages (⟨index, bounded⟩ : Fin 8).succ
    simpa only [← before, ← after, Fin.val_castSucc, Fin.val_succ] using accepted

end PQSBImprove.Generator.SigningFibers
