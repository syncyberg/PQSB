/- Mathematical pool-hit probabilities before the tag-plan/cap and
zero-public-key filters. A hit requires eight distinct root indices whose
signed exact-length windows all pass on the same nine reduced words.
This is a mathematical predicate, not a refinement theorem for CUDA,
Metal, SIMD arithmetic, job decoding, worker coverage or report ordering.

The finite uniform-word bound uses a common translation coordinate and
its exact reduction multiplicity; adjacent gate inputs are not assumed
independent. Batch overflow requires a separate law for distinct nonce
cells and the native report-buffer execution. -/
import PQSBImprove.Security.GeneratedChargeCertificate

noncomputable section
namespace PQSBImprove.Generator.PoolHitRate
open KeyMaterial UniqueSigning SourceItems SigningFibers SigningWordFibers Encoding Finset
open Curve.DigestSampling
open Security
open scoped ENNReal

attribute [local irreducible] blocks rowVectors SigningSupport.choices
  SigningWordFibers.assignmentWords

/-- No tag plan, arrangement cap, or items_ok filter is part of this event. -/
def Hit (cells : Equiv.Perm Cell) (noise : Cell → Offset) (lengths : Fin 8 → Nat)
    (words : WordBlock) : Prop :=
  ∃ assignment : Assignment,
    ((List.ofFn assignment).map Prod.snd).Nodup ∧
      BlocksPass cells noise lengths assignment (reduceVector words)

def assignmentWords (cells : Equiv.Perm Cell) (noise : Cell → Offset) (lengths : Fin 8 → Nat)
    (assignment : Assignment) : Finset WordBlock :=
  eventWords (blocks cells noise lengths assignment)

theorem mem_assignmentWords (cells : Equiv.Perm Cell) (noise : Cell → Offset) (lengths : Fin 8 → Nat)
    (assignment : Assignment) (words : WordBlock) :
    words ∈ assignmentWords cells noise lengths assignment ↔
      BlocksPass cells noise lengths assignment (reduceVector words) := by
  simp only [assignmentWords, eventWords, blocks, mem_filter, mem_univ, true_and]

attribute [local irreducible] assignmentWords

/-- The entire common-base coordinate is retained, including translations
that the later zero-key filter would reject. -/
theorem assignment_card_sum (cells : Equiv.Perm Cell) (noise : Cell → Offset) (lengths : Fin 8 → Nat)
    (assignment : Assignment) (valid : ∀ index, 30 ≤ lengths index) (bounded : ∀ index, lengths index ≤ 59) :
    (assignmentWords cells noise lengths assignment).card =
      ∑ rows ∈ rowVectors cells noise lengths assignment,
        ∑ base : Scalar, SigningWordFibers.multiplicity (reconstruct base rows) := by
  classical
  rw [assignmentWords, eventWords_card_sum]
  rw [← sum_sigma (rowVectors cells noise lengths assignment) (fun _ => (univ : Finset Scalar))
    (fun pair : Σ _rows : Rows, Scalar => SigningWordFibers.multiplicity (reconstruct pair.2 pair.1))]
  apply sum_equiv fiberCoordinates
  · intro block
    simp only [blocks, mem_filter, mem_univ, true_and, mem_sigma, fiberCoordinates, Equiv.coe_fn_mk,
      blocksPass_rows cells noise lengths assignment valid bounded, and_true]
  · intro block _
    simp only [fiberCoordinates, Equiv.coe_fn_mk, reconstruct_coordinates]

theorem assignment_card_le (cells : Equiv.Perm Cell) (noise : Cell → Offset) (lengths : Fin 8 → Nat)
    (assignment : Assignment) (valid : ∀ index, 30 ≤ lengths index) (bounded : ∀ index, lengths index ≤ 59) :
    (assignmentWords cells noise lengths assignment).card ≤
      (scalarOrder + 511 * excess) * ∏ index, rowSize (lengths index) := by
  rw [assignment_card_sum cells noise lengths assignment valid bounded,
    ← rowVectors_card cells noise lengths assignment valid bounded]
  calc
    _ ≤ ∑ _rows ∈ rowVectors cells noise lengths assignment, (scalarOrder + 511 * excess) :=
      sum_le_sum (fun rows _ => nine_translation_weight_le rows)
    _ = _ := by simp only [sum_const, nsmul_eq_mul, Nat.cast_id, Nat.mul_comm]

def hitWords (cells : Equiv.Perm Cell) (noise : Cell → Offset) (lengths : Fin 8 → Nat) : Finset WordBlock :=
  letI := Classical.propDecidable
  univ.filter (Hit cells noise lengths)

theorem mem_hitWords (cells : Equiv.Perm Cell) (noise : Cell → Offset) (lengths : Fin 8 → Nat)
    (words : WordBlock) : words ∈ hitWords cells noise lengths ↔ Hit cells noise lengths words := by
  classical
  simp only [hitWords, mem_filter, mem_univ, true_and]

attribute [local irreducible] hitWords Hit

theorem assignments_card : Fintype.card Assignment = 226 ^ 8 := by
  simp only [Assignment, Fintype.card_fun, Candidate, Fintype.card_prod, Fintype.card_bool,
    Cell, Fintype.card_fin, Nat.reduceMul]

private theorem card_covered {Label Value : Type} [Fintype Label] [DecidableEq Value]
    (event : Finset Value) (family : Label → Finset Value)
    (covered : ∀ value ∈ event, ∃ label, value ∈ family label) :
    event.card ≤ ∑ label : Label, (family label).card := by
  classical
  have inclusion : event ⊆ univ.biUnion family := by
    intro value member
    obtain ⟨label, present⟩ := covered value member
    exact mem_biUnion.mpr ⟨label, mem_univ _, present⟩
  exact (card_le_card inclusion).trans card_biUnion_le

/-- Even dropping the distinct-entry restriction yields the public ambient
count226^8. No enumeration of the secret-dependent word sets is evaluated. -/
theorem hitWords_card_le (cells : Equiv.Perm Cell) (noise : Cell → Offset) (lengths : Fin 8 → Nat)
    (valid : ∀ index, 30 ≤ lengths index) (bounded : ∀ index, lengths index ≤ 59) :
    (hitWords cells noise lengths).card ≤
      226 ^ 8 * ((scalarOrder + 511 * excess) * ∏ index, rowSize (lengths index)) := by
  classical
  have cover : ∀ words ∈ hitWords cells noise lengths,
      ∃ assignment, words ∈ assignmentWords cells noise lengths assignment := by
    intro words member
    have hit := (mem_hitWords cells noise lengths words).mp member
    rw [Hit] at hit
    exact ⟨hit.choose, (mem_assignmentWords _ _ _ _ _).mpr hit.choose_spec.2⟩
  calc
    _ ≤ ∑ assignment : Assignment, (assignmentWords cells noise lengths assignment).card :=
      card_covered _ _ cover
    _ ≤ ∑ _assignment : Assignment, ((scalarOrder + 511 * excess) * ∏ index, rowSize (lengths index)) :=
      sum_le_sum (fun assignment _ => assignment_card_le cells noise lengths assignment valid bounded)
    _ = _ := by simp only [sum_const, card_univ, assignments_card, nsmul_eq_mul, Nat.cast_id]

/-- Every actual host-success block satisfies the wider mathematical pool
predicate. The converse is not asserted. -/
theorem host_success (cells : Equiv.Perm Cell) (noise : Cell → Offset) (lengths : Fin 8 → Nat)
    (bounded : ∀ index, lengths index ≤ 59) (words : WordBlock)
    (success : (NonceSearch.checkedAttempt cells noise lengths words).isSome) : Hit cells noise lengths words := by
  rw [Hit]
  obtain ⟨output, returned⟩ := Option.isSome_iff_exists.mp success
  obtain ⟨assignment, _, member, allowed⟩ :=
    SigningSupport.checkedAttempt_output cells noise lengths bounded words output returned
  exact ⟨assignment, ((SigningSupport.mem_choices assignment).mp allowed).1,
    ((SigningWordFibers.mem_assignmentWords cells noise lengths assignment words).mp member).1⟩

private theorem uniform_set_mass {Value : Type} [Fintype Value] (sampler : SampleableType Value)
    (accepted : Finset Value) :
    Pr{let value ← @uniformSample Value sampler}[value ∈ accepted] =
      (accepted.card : ℝ≥0∞) / Fintype.card Value := by
  classical
  let := sampler
  have filtered : Finset.univ.filter (fun value => value ∈ accepted) = accepted := by ext; simp
  rw [SampleableType.prEvent_uniformSample, filtered]

theorem mass (cells : Equiv.Perm Cell) (noise : Cell → Offset) (lengths : Fin 8 → Nat)
    (sampler : SampleableType WordBlock) :
    Pr{let words ← @uniformSample WordBlock sampler}[Hit cells noise lengths words] =
      ((hitWords cells noise lengths).card : ℝ≥0∞) / Fintype.card WordBlock := by
  rw [prEvent_congr _ _ _ (fun words => (mem_hitWords cells noise lengths words).symm)]
  exact uniform_set_mass sampler _

theorem probability_le (cells : Equiv.Perm Cell) (noise : Cell → Offset) (lengths : Fin 8 → Nat)
    (valid : ∀ index, 30 ≤ lengths index) (bounded : ∀ index, lengths index ≤ 59)
    (sampler : SampleableType WordBlock) :
    Pr{let words ← @uniformSample WordBlock sampler}[Hit cells noise lengths words] ≤
      (226 ^ 8 * ((scalarOrder + 511 * excess) * ∏ index, rowSize (lengths index)) : Nat) /
        (Fintype.card WordBlock : ℝ≥0∞) := by
  rw [mass cells noise lengths sampler]
  exact ENNReal.div_le_div_right (by exact_mod_cast hitWords_card_le cells noise lengths valid bounded) _

/-- These are pool-hit exponents, not curve-forgery security bits. Their
reuse is justified by the newly proved unfiltered word count. -/
theorem level_probability_le (cells : Equiv.Perm Cell) (noise : Cell → Offset)
    (level : SourceSimulation.Level) (sampler : SampleableType WordBlock) :
    Pr{let words ← @uniformSample WordBlock sampler}[Hit cells noise (SourceSimulation.lengths level) words] ≤
      1 / (2 : ℝ≥0∞) ^ GeneratedChargeCertificate.rateBits level := by
  have estimate := probability_le cells noise (SourceSimulation.lengths level)
    (SourceSimulation.lengths_valid level) (SourceSimulation.lengths_bounded level) sampler
  rw [GeneratedChargeCertificate.word_card] at estimate
  refine estimate.trans ?_
  change (GeneratedChargeCertificate.rateNumerator level : ℝ≥0∞) / ((2 ^ 256) ^ 9 : Nat) ≤ _
  rw [ENNReal.div_le_iff' (by norm_num) (ENNReal.natCast_ne_top _),
    one_div, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le
      (Or.inl (ENNReal.pow_ne_zero (by norm_num) _))
      (Or.inl (ENNReal.pow_ne_top (by norm_num)))]
  exact_mod_cast (GeneratedChargeCertificate.rate_certificate level).le

end PQSBImprove.Generator.PoolHitRate
