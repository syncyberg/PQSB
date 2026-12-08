/- Exact word-lift weights for nine-message honest signing fibers. The
common-base calculation retains all coordinate dependence, rather than
conditioning a global total-variation bound on a rare acceptance event.
All probability ratios refer to finite uniform 256-bit word experiments.
Concrete SHA outputs and adaptive first-success search remain separate. -/
module
public import PQSBImprove.Generator.SigningFibers
public import PQSBImprove.Curve.DigestSampling

@[expose] public section
namespace PQSBImprove.Generator.SigningWordFibers
open KeyMaterial UniqueSigning SourceItems SigningFibers Encoding Finset
open Curve.DigestSampling

local instance : NeZero scalarOrder := ⟨by decide +kernel⟩
abbrev WordBlock := Fin 9 → Word

attribute [local irreducible] goodBases badBases blocks acceptedBlocks rowVectors

def multiplicity (block : Block) : Nat := ∏ index, if (block index).val < excess then 2 else 1

def wordFiber (block : Block) : Finset WordBlock := Fintype.piFinset (fun index => fiber (block index))

theorem mem_wordFiber (block : Block) (words : WordBlock) :
    words ∈ wordFiber block ↔ reduceVector words = block := by
  simp only [wordFiber, Fintype.mem_piFinset, Curve.DigestSampling.fiber, mem_filter, mem_univ, true_and]
  exact funext_iff.symm

theorem wordFiber_card (block : Block) : (wordFiber block).card = multiplicity block := by
  simp only [wordFiber, Fintype.card_piFinset, fiber_card, multiplicity]

attribute [local irreducible] wordFiber

/-- The exact nine-word preimage count, not just an upper estimate. -/
theorem eventWords_card_sum (event : Finset Block) :
    (eventWords event).card = ∑ block ∈ event, multiplicity block := by
  classical
  have union : eventWords event = event.biUnion wordFiber := by
    ext words
    simp only [eventWords, mem_filter, mem_univ, true_and, mem_biUnion, mem_wordFiber]
    exact ⟨fun member => ⟨reduceVector words, member, rfl⟩,
      fun ⟨block, member, same⟩ => same.symm ▸ member⟩
  rw [union, card_biUnion]
  · apply sum_congr rfl
    intro block _
    exact wordFiber_card block
  · intro left _ right _ different
    apply disjoint_left.mpr
    intro words first second
    have firstEqual : reduceVector words = left := (mem_wordFiber left words).mp first
    have secondEqual : reduceVector words = right := (mem_wordFiber right words).mp second
    exact different (firstEqual.symm.trans secondEqual)

theorem excess_lt_order : excess < scalarOrder := by
  have bound := wordCount_lt_twice_order
  have larger := order_lt_wordCount
  unfold excess
  omega

def lowScalars : Finset Scalar := (range excess).image (fun value : Nat => (value : Scalar))

theorem mem_lowScalars (value : Scalar) : value ∈ lowScalars ↔ value.val < excess := by
  rw [lowScalars, mem_image]
  constructor
  · rintro ⟨raw, member, rfl⟩
    have small := mem_range.mp member
    simpa only [ZMod.val_cast_of_lt (small.trans excess_lt_order)] using small
  · intro small
    exact ⟨value.val, mem_range.mpr small, ZMod.natCast_zmod_val value⟩

theorem lowScalars_card : lowScalars.card = excess := by
  rw [lowScalars, card_image_of_injOn, card_range]
  intro left leftMem right rightMem same
  have leftSmall := (mem_range.mp leftMem).trans excess_lt_order
  have rightSmall := (mem_range.mp rightMem).trans excess_lt_order
  simpa only [ZMod.val_cast_of_lt leftSmall, ZMod.val_cast_of_lt rightSmall] using congrArg ZMod.val same

def shiftedLow (offset : Scalar) : Finset Scalar := lowScalars.image (fun value => value - offset)

theorem mem_shiftedLow (offset base : Scalar) :
    base ∈ shiftedLow offset ↔ (base + offset).val < excess := by
  rw [shiftedLow, mem_image]
  constructor
  · rintro ⟨value, member, rfl⟩
    rw [sub_add_cancel]
    exact (mem_lowScalars value).mp member
  · intro small
    exact ⟨base + offset, (mem_lowScalars _).mpr small, add_sub_cancel_right _ _⟩

theorem shiftedLow_card (offset : Scalar) : (shiftedLow offset).card = excess := by
  rw [shiftedLow, card_image_of_injective _ (show Function.Injective (fun value : Scalar => value - offset)
    from sub_left_injective), lowScalars_card]

def indicator (offset base : Scalar) : Nat := if (base + offset).val < excess then 1 else 0

theorem indicator_sum (offset : Scalar) : ∑ base : Scalar, indicator offset base = excess := by
  have sets : (univ.filter fun base : Scalar => (base + offset).val < excess) = shiftedLow offset := by
    ext base
    simp only [mem_filter, mem_univ, true_and, mem_shiftedLow]
  simp only [indicator, sum_boole, sets, shiftedLow_card, Nat.cast_id]

theorem product_le_two_pow (offsets : Fin 9 → Scalar) (indices : Finset (Fin 9)) (base : Scalar) :
    (∏ index ∈ indices, (1 + indicator (offsets index) base)) ≤ 2 ^ indices.card := by
  calc
    _ ≤ ∏ _index ∈ indices, 2 := prod_le_prod (fun index _ => by
      unfold indicator
      split <;> decide)
    _ = _ := prod_const 2

/-- Adding one coordinate charges at most its low-set size times the
largest previous weight. The low sets may coincide completely. -/
theorem weighted_indicator_sum_le (offsets : Fin 9 → Scalar) (indices : Finset (Fin 9)) (index : Fin 9) :
    (∑ base : Scalar, indicator (offsets index) base *
      ∏ previous ∈ indices, (1 + indicator (offsets previous) base)) ≤ 2 ^ indices.card * excess := by
  calc
    _ ≤ ∑ base : Scalar, indicator (offsets index) base * 2 ^ indices.card :=
      sum_le_sum (fun base _ => Nat.mul_le_mul_left _ (product_le_two_pow offsets indices base))
    _ = _ := by rw [← sum_mul, indicator_sum, Nat.mul_comm]

/-- The expansion has at most 2^k-1 nonconstant intersection terms, each
bounded by excess. No independent-coordinate or independent-gate premise. -/
theorem translation_weight_sum_le (offsets : Fin 9 → Scalar) (indices : Finset (Fin 9)) :
    (∑ base : Scalar, ∏ index ∈ indices, (1 + indicator (offsets index) base)) ≤
      scalarOrder + (2 ^ indices.card - 1) * excess := by
  classical
  induction indices using Finset.induction_on with
  | empty => simp only [prod_empty, sum_const, card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_id,
      mul_one, card_empty, pow_zero, Nat.sub_self, zero_mul, add_zero]; exact le_rfl
  | @insert index indices fresh ih =>
    simp only [prod_insert fresh, card_insert_of_notMem fresh, add_mul, one_mul, sum_add_distrib]
    have bound := weighted_indicator_sum_le offsets indices index
    have powerPositive : 0 < 2 ^ indices.card := by positivity
    have factor : (2 ^ indices.card - 1) + 2 ^ indices.card = 2 ^ (indices.card + 1) - 1 := by
      rw [pow_succ]
      omega
    calc
      _ ≤ scalarOrder + (2 ^ indices.card - 1) * excess + 2 ^ indices.card * excess := Nat.add_le_add ih bound
      _ = scalarOrder + (2 ^ (indices.card + 1) - 1) * excess := by rw [add_assoc, ← add_mul, factor]

theorem multiplicity_reconstruct (base : Scalar) (rows : Rows) :
    multiplicity (reconstruct base rows) = ∏ index : Fin 9, (1 + indicator (offsets rows index) base) := by
  apply prod_congr rfl
  intro index _
  unfold reconstruct indicator
  split <;> decide

/-- The full common-base mass has only 511 excess-sized correction terms. -/
theorem nine_translation_weight_le (rows : Rows) :
    (∑ base : Scalar, multiplicity (reconstruct base rows)) ≤ scalarOrder + 511 * excess := by
  simp_rw [multiplicity_reconstruct]
  simpa only [card_univ, Fintype.card_fin, show (2 : Nat) ^ 9 - 1 = 511 by decide] using translation_weight_sum_le (offsets rows) univ

theorem multiplicity_pos (block : Block) : 0 < multiplicity block := by
  apply prod_pos
  intro index _
  split <;> decide

private theorem card_le_weight {α : Type*} (s : Finset α) (f : α → Nat)
    (positive : ∀ x ∈ s, 0 < f x) : s.card ≤ ∑ x ∈ s, f x := by
  rw [card_eq_sum_ones]
  exact sum_le_sum positive

theorem accepted_translation_weight_bounds (cells : Equiv.Perm Cell) (noise : Cell → Offset)
    (assignment : Assignment) (rows : Rows) :
    scalarOrder - 16 ≤ ∑ base ∈ goodBases cells noise assignment rows, multiplicity (reconstruct base rows) ∧
      (∑ base ∈ goodBases cells noise assignment rows, multiplicity (reconstruct base rows)) ≤
        scalarOrder + 511 * excess := by
  constructor
  · have lower := card_le_weight (goodBases cells noise assignment rows)
      (fun base => multiplicity (reconstruct base rows)) (fun base _ => multiplicity_pos (reconstruct base rows))
    exact (goodBases_card_ge cells noise assignment rows).trans lower
  · have upper : (∑ base ∈ goodBases cells noise assignment rows, multiplicity (reconstruct base rows)) ≤
        ∑ base : Scalar, multiplicity (reconstruct base rows) :=
      sum_le_sum_of_subset (s := goodBases cells noise assignment rows) (t := (univ : Finset Scalar))
        (f := fun base => multiplicity (reconstruct base rows)) (subset_univ _)
    exact upper.trans (nine_translation_weight_le rows)

noncomputable def assignmentWords (cells : Equiv.Perm Cell) (noise : Cell → Offset) (lengths : Fin 8 → Nat)
    (assignment : Assignment) : Finset WordBlock := eventWords (acceptedBlocks cells noise lengths assignment)

theorem mem_assignmentWords (cells : Equiv.Perm Cell) (noise : Cell → Offset) (lengths : Fin 8 → Nat)
    (assignment : Assignment) (words : WordBlock) :
    words ∈ assignmentWords cells noise lengths assignment ↔
      BlocksPass cells noise lengths assignment (reduceVector words) ∧
      ItemsPass cells noise assignment (reduceVector words) := by
  simp only [assignmentWords, eventWords, mem_filter, mem_univ, true_and, acceptedBlocks, blocks]

attribute [local irreducible] assignmentWords

theorem assignmentWords_card_sum (cells : Equiv.Perm Cell) (noise : Cell → Offset) (lengths : Fin 8 → Nat)
    (assignment : Assignment) (valid : ∀ index, 30 ≤ lengths index) (bounded : ∀ index, lengths index ≤ 59) :
    (assignmentWords cells noise lengths assignment).card =
      ∑ rows ∈ rowVectors cells noise lengths assignment,
        ∑ base ∈ goodBases cells noise assignment rows, multiplicity (reconstruct base rows) := by
  classical
  rw [assignmentWords, eventWords_card_sum]
  rw [← sum_sigma (rowVectors cells noise lengths assignment) (goodBases cells noise assignment)
    (fun pair : Σ _rows : Rows, Scalar => multiplicity (reconstruct pair.2 pair.1))]
  apply sum_equiv fiberCoordinates
  · intro block
    simp only [acceptedBlocks, mem_filter, blocks, mem_univ, true_and, mem_sigma, fiberCoordinates, Equiv.coe_fn_mk,
      blocksPass_rows cells noise lengths assignment valid bounded, mem_goodBases, reconstruct_coordinates]
  · intro block _
    simp only [fiberCoordinates, Equiv.coe_fn_mk, reconstruct_coordinates]

/-- Exact preimage weights combined with the common-base zero-key bound.
The row product is retained, however rare the exact-length event may be. -/
theorem assignmentWords_card_bounds (cells : Equiv.Perm Cell) (noise : Cell → Offset) (lengths : Fin 8 → Nat)
    (assignment : Assignment) (valid : ∀ index, 30 ≤ lengths index) (bounded : ∀ index, lengths index ≤ 59) :
    (scalarOrder - 16) * (∏ index, rowSize (lengths index)) ≤ (assignmentWords cells noise lengths assignment).card ∧
      (assignmentWords cells noise lengths assignment).card ≤
        (scalarOrder + 511 * excess) * (∏ index, rowSize (lengths index)) := by
  rw [assignmentWords_card_sum cells noise lengths assignment valid bounded,
    ← rowVectors_card cells noise lengths assignment valid bounded]
  constructor
  · calc
      _ = ∑ _rows ∈ rowVectors cells noise lengths assignment, (scalarOrder - 16) := by
        simp only [sum_const, nsmul_eq_mul, Nat.cast_id, Nat.mul_comm]
      _ ≤ _ := sum_le_sum (fun rows _ => (accepted_translation_weight_bounds cells noise assignment rows).1)
  · calc
      _ ≤ ∑ _rows ∈ rowVectors cells noise lengths assignment, (scalarOrder + 511 * excess) :=
        sum_le_sum (fun rows _ => (accepted_translation_weight_bounds cells noise assignment rows).2)
      _ = _ := by simp only [sum_const, nsmul_eq_mul, Nat.cast_id, Nat.mul_comm]

theorem assignmentWords_card_pos (cells : Equiv.Perm Cell) (noise : Cell → Offset) (lengths : Fin 8 → Nat)
    (assignment : Assignment) (valid : ∀ index, 30 ≤ lengths index) (bounded : ∀ index, lengths index ≤ 59) :
    0 < (assignmentWords cells noise lengths assignment).card := by
  have productPositive : 0 < ∏ index, rowSize (lengths index) :=
    prod_pos (fun index _ => rowSize_pos (valid index) (bounded index))
  exact (Nat.mul_pos (by decide +kernel : 0 < scalarOrder - 16) productPositive).trans_le
    (assignmentWords_card_bounds cells noise lengths assignment valid bounded).1

def wordFilterFactor : ℚ := ((scalarOrder + 511 * excess : Nat) : ℚ) / ((scalarOrder - 16 : Nat) : ℚ)

theorem wordFilterFactor_lt : wordFilterFactor < 1 + 1 / (2 : ℚ) ^ 117 := by decide +kernel

/-- Assignment weights under independent uniform 256-bit outputs differ by
at most this explicit factor. This alone does not identify the actual
first-success search distribution with a conditional fresh draw. -/
theorem assignment_count_ratio_le (cells : Equiv.Perm Cell) (noise : Cell → Offset) (lengths : Fin 8 → Nat)
    (left right : Assignment) (valid : ∀ index, 30 ≤ lengths index) (bounded : ∀ index, lengths index ≤ 59) :
    ((assignmentWords cells noise lengths left).card : ℚ) /
      (assignmentWords cells noise lengths right).card ≤ wordFilterFactor := by
  have positive : 0 < ((assignmentWords cells noise lengths right).card : ℚ) := by
    exact_mod_cast assignmentWords_card_pos cells noise lengths right valid bounded
  have remaining : 0 < ((scalarOrder - 16 : Nat) : ℚ) := by decide +kernel
  have lower : ((scalarOrder - 16 : Nat) : ℚ) * (∏ index, rowSize (lengths index) : Nat) ≤
      ((assignmentWords cells noise lengths right).card : ℚ) := by
    exact_mod_cast (assignmentWords_card_bounds cells noise lengths right valid bounded).1
  have upper : ((assignmentWords cells noise lengths left).card : ℚ) ≤
      ((scalarOrder + 511 * excess : Nat) : ℚ) * (∏ index, rowSize (lengths index) : Nat) := by
    exact_mod_cast (assignmentWords_card_bounds cells noise lengths left valid bounded).2
  rw [wordFilterFactor]
  apply (div_le_div_iff₀ positive remaining).mpr
  calc
    _ ≤ (((scalarOrder + 511 * excess : Nat) : ℚ) * (∏ index, rowSize (lengths index) : Nat)) *
        ((scalarOrder - 16 : Nat) : ℚ) := mul_le_mul_of_nonneg_right upper remaining.le
    _ = ((scalarOrder + 511 * excess : Nat) : ℚ) *
        (((scalarOrder - 16 : Nat) : ℚ) * (∏ index, rowSize (lengths index) : Nat)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left lower (by positivity)

/-- Different signed assignments cannot accept the same word block: this
uses generated signed separation, not an assumed simulator partition. -/
theorem assignmentWords_disjoint (cells : Equiv.Perm Cell) (noise : Cell → Offset) (lengths : Fin 8 → Nat)
    (bounded : ∀ index, lengths index ≤ 59) {left right : Assignment} (different : left ≠ right) :
    Disjoint (assignmentWords cells noise lengths left) (assignmentWords cells noise lengths right) := by
  classical
  apply disjoint_left.mpr
  intro words first second
  have firstPass : BlocksPass cells noise lengths left (reduceVector words) :=
    ((mem_assignmentWords cells noise lengths left words).mp first).1
  have secondPass : BlocksPass cells noise lengths right (reduceVector words) :=
    ((mem_assignmentWords cells noise lengths right words).mp second).1
  apply different
  funext index
  exact sourcePass_unique cells noise (bounded index) (firstPass index) (secondPass index)

noncomputable def acceptedFor (cells : Equiv.Perm Cell) (noise : Cell → Offset) (lengths : Fin 8 → Nat)
    (choices : Finset Assignment) : Finset WordBlock := by
  classical
  exact choices.biUnion (assignmentWords cells noise lengths)

theorem acceptedFor_card (cells : Equiv.Perm Cell) (noise : Cell → Offset) (lengths : Fin 8 → Nat)
    (choices : Finset Assignment) (bounded : ∀ index, lengths index ≤ 59) :
    (acceptedFor cells noise lengths choices).card =
      ∑ assignment ∈ choices, (assignmentWords cells noise lengths assignment).card := by
  classical
  apply card_biUnion
  intro left _ right _ different
  exact assignmentWords_disjoint cells noise lengths bounded different

theorem acceptedFor_card_lower (cells : Equiv.Perm Cell) (noise : Cell → Offset) (lengths : Fin 8 → Nat)
    (choices : Finset Assignment) (valid : ∀ index, 30 ≤ lengths index) (bounded : ∀ index, lengths index ≤ 59) :
    choices.card * ((scalarOrder - 16) * (∏ index, rowSize (lengths index))) ≤
      (acceptedFor cells noise lengths choices).card := by
  rw [acceptedFor_card cells noise lengths choices bounded]
  calc
    _ = ∑ _assignment ∈ choices, ((scalarOrder - 16) * (∏ index, rowSize (lengths index))) := by
      simp only [sum_const, nsmul_eq_mul, Nat.cast_id]
    _ ≤ _ := sum_le_sum (fun assignment _ => (assignmentWords_card_bounds cells noise lengths assignment valid bounded).1)

/-- Conditional assignment mass after a fresh uniform nine-word draw,
expressed as exact finite counts. Disjointness identifies each accepted
block's unique signed assignment before taking this conditional ratio. -/
theorem conditional_assignment_le (cells : Equiv.Perm Cell) (noise : Cell → Offset) (lengths : Fin 8 → Nat)
    (choices : Finset Assignment) {assignment : Assignment} (member : assignment ∈ choices)
    (valid : ∀ index, 30 ≤ lengths index) (bounded : ∀ index, lengths index ≤ 59) :
    ((assignmentWords cells noise lengths assignment).card : ℚ) /
      (acceptedFor cells noise lengths choices).card ≤ wordFilterFactor / (choices.card : ℚ) := by
  have choicePositive : 0 < choices.card := card_pos.mpr ⟨assignment, member⟩
  have productPositive : 0 < ∏ index, rowSize (lengths index) :=
    prod_pos (fun index _ => rowSize_pos (valid index) (bounded index))
  have remainingPositive : 0 < scalarOrder - 16 := by decide +kernel
  have totalPositive : 0 < (acceptedFor cells noise lengths choices).card :=
    (Nat.mul_pos choicePositive (Nat.mul_pos remainingPositive productPositive)).trans_le
      (acceptedFor_card_lower cells noise lengths choices valid bounded)
  have denominator : 0 < ((acceptedFor cells noise lengths choices).card : ℚ) := by exact_mod_cast totalPositive
  have comparison : 0 < ((scalarOrder - 16 : Nat) : ℚ) * (choices.card : ℚ) := by
    exact_mod_cast Nat.mul_pos remainingPositive choicePositive
  have upper : ((assignmentWords cells noise lengths assignment).card : ℚ) ≤
      ((scalarOrder + 511 * excess : Nat) : ℚ) * (∏ index, rowSize (lengths index) : Nat) := by
    exact_mod_cast (assignmentWords_card_bounds cells noise lengths assignment valid bounded).2
  have lower : (choices.card : ℚ) *
      (((scalarOrder - 16 : Nat) : ℚ) * (∏ index, rowSize (lengths index) : Nat)) ≤
      ((acceptedFor cells noise lengths choices).card : ℚ) := by
    exact_mod_cast acceptedFor_card_lower cells noise lengths choices valid bounded
  rw [wordFilterFactor, div_div]
  apply (div_le_div_iff₀ denominator comparison).mpr
  calc
    _ ≤ (((scalarOrder + 511 * excess : Nat) : ℚ) * (∏ index, rowSize (lengths index) : Nat)) *
        (((scalarOrder - 16 : Nat) : ℚ) * (choices.card : ℚ)) :=
      mul_le_mul_of_nonneg_right upper comparison.le
    _ = ((scalarOrder + 511 * excess : Nat) : ℚ) * ((choices.card : ℚ) *
        (((scalarOrder - 16 : Nat) : ℚ) * (∏ index, rowSize (lengths index) : Nat))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left lower (by positivity)

/-- A public plan/cap check is supplied as a fixed function of the entry
indices. It has no per-draw message, difference, or sign parameter. Applying
this wrapper to the production cap still uses its source-refinement proof. -/
def entryChoices (choices : Finset Assignment) (entryAllowed : (Fin 8 → Cell) → Bool) : Finset Assignment :=
  choices.filter (fun assignment => entryAllowed (fun index => (assignment index).2) = true)

theorem mem_entryChoices (choices : Finset Assignment) (entryAllowed : (Fin 8 → Cell) → Bool) (assignment : Assignment) :
    assignment ∈ entryChoices choices entryAllowed ↔
      assignment ∈ choices ∧ entryAllowed (fun index => (assignment index).2) = true := mem_filter

/-- Uniform-label simulation density for any fixed entry-gated family,
including a source-derived first-plan cap. The factor already includes
word reduction and joint zero-key filtering, without any rare-event loss. -/
theorem entry_conditional_assignment_le (cells : Equiv.Perm Cell) (noise : Cell → Offset) (lengths : Fin 8 → Nat)
    (choices : Finset Assignment) (entryAllowed : (Fin 8 → Cell) → Bool) {assignment : Assignment}
    (member : assignment ∈ choices) (allowed : entryAllowed (fun index => (assignment index).2) = true)
    (valid : ∀ index, 30 ≤ lengths index) (bounded : ∀ index, lengths index ≤ 59) :
    ((assignmentWords cells noise lengths assignment).card : ℚ) /
      (acceptedFor cells noise lengths (entryChoices choices entryAllowed)).card ≤
        wordFilterFactor / ((entryChoices choices entryAllowed).card : ℚ) :=
  conditional_assignment_le cells noise lengths (entryChoices choices entryAllowed)
    ((mem_entryChoices choices entryAllowed assignment).mpr ⟨member, allowed⟩) valid bounded

end PQSBImprove.Generator.SigningWordFibers
