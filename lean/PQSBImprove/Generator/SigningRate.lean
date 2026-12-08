/- Public bounds on the actual one-draw source signing success mass.
The numerator uses the supported first-plan assignment family and the
proved common full-word fiber bounds. It depends on public lengths only,
not on the generated scalar offsets or cell permutation. These finite
ideal-word rates are prerequisites for fixed-schedule simulation. -/
import PQSBImprove.Generator.SigningSimulation
import PQSBImprove.Generator.SigningInhabited
import PQSBImprove.Security.FiberRate

namespace PQSBImprove.Generator.SigningRate
open KeyMaterial SigningFibers SigningWordFibers Encoding
open OracleComp OracleSpec
open scoped ENNReal

attribute [local irreducible] SigningSupport.choices assignmentWords acceptedFor

noncomputable def lowerCount (lengths : Fin 8 → Nat) : Nat :=
  SigningSupport.choices.card * ((scalarOrder - 16) * ∏ index, rowSize (lengths index))

noncomputable def upperCount (lengths : Fin 8 → Nat) : Nat :=
  SigningSupport.choices.card * ((scalarOrder + 511 * Curve.DigestSampling.excess) *
    ∏ index, rowSize (lengths index))

noncomputable def lowerRate (lengths : Fin 8 → Nat) : ℝ≥0∞ :=
  (lowerCount lengths : ℝ≥0∞) / Fintype.card WordBlock

noncomputable def upperRate (lengths : Fin 8 → Nat) : ℝ≥0∞ :=
  (upperCount lengths : ℝ≥0∞) / Fintype.card WordBlock

theorem accepted_card_upper (cells : Equiv.Perm Cell) (noise : Cell → Offset) (lengths : Fin 8 → Nat)
    (choices : Finset Assignment)
    (valid : ∀ index, 30 ≤ lengths index) (bounded : ∀ index, lengths index ≤ 59) :
    (acceptedFor cells noise lengths choices).card ≤
      choices.card * ((scalarOrder + 511 * Curve.DigestSampling.excess) * ∏ index, rowSize (lengths index)) := by
  rw [acceptedFor_card cells noise lengths choices bounded]
  calc
    _ ≤ ∑ _assignment ∈ choices,
        ((scalarOrder + 511 * Curve.DigestSampling.excess) * ∏ index, rowSize (lengths index)) :=
      Finset.sum_le_sum (fun assignment _ => (assignmentWords_card_bounds cells noise lengths assignment valid bounded).2)
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]

private theorem uniform_set_mass {Value : Type} [Fintype Value] (sampler : SampleableType Value)
    (accepted : Finset Value) :
    Pr{let value ← @uniformSample Value sampler}[value ∈ accepted] =
      (accepted.card : ℝ≥0∞) / Fintype.card Value := by
  classical
  let := sampler
  have filtered : Finset.univ.filter (fun value => value ∈ accepted) = accepted := by ext; simp
  rw [SampleableType.prEvent_uniformSample]
  rw [filtered]

/-- The source support theorem gives its exact success mass, preserving
the distinct-entry guard, first tag plan, signs and every word constraint. -/
theorem success_mass (cells : Equiv.Perm Cell) (noise : Cell → Offset) (lengths : Fin 8 → Nat)
    (bounded : ∀ index, lengths index ≤ 59) (sampler : SampleableType WordBlock) :
    Pr{let words ← @uniformSample WordBlock sampler}[(NonceSearch.checkedAttempt cells noise lengths words).isSome] =
      ((acceptedFor cells noise lengths SigningSupport.choices).card : ℝ≥0∞) / Fintype.card WordBlock := by
  rw [prEvent_congr _ _ _ (SigningSupport.checkedAttempt_isSome_iff cells noise lengths bounded)]
  exact uniform_set_mass sampler _

theorem success_bounds (cells : Equiv.Perm Cell) (noise : Cell → Offset) (lengths : Fin 8 → Nat)
    (valid : ∀ index, 30 ≤ lengths index) (bounded : ∀ index, lengths index ≤ 59)
    (sampler : SampleableType WordBlock) :
    lowerRate lengths ≤
        Pr{let words ← @uniformSample WordBlock sampler}[(NonceSearch.checkedAttempt cells noise lengths words).isSome] ∧
      Pr{let words ← @uniformSample WordBlock sampler}[(NonceSearch.checkedAttempt cells noise lengths words).isSome] ≤
        upperRate lengths := by
  rw [success_mass cells noise lengths bounded sampler]
  constructor
  · unfold lowerRate
    simp only [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast acceptedFor_card_lower cells noise lengths SigningSupport.choices valid bounded) zero_le
  · unfold upperRate
    simp only [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast accepted_card_upper cells noise lengths SigningSupport.choices valid bounded) zero_le

theorem lowerCount_pos (lengths : Fin 8 → Nat)
    (valid : ∀ index, 30 ≤ lengths index) (bounded : ∀ index, lengths index ≤ 59) :
    0 < lowerCount lengths :=
  Nat.mul_pos (Finset.card_pos.mpr SigningInhabited.choices_nonempty)
    (Nat.mul_pos (by decide +kernel)
      (Finset.prod_pos fun index _ => rowSize_pos (valid index) (bounded index)))

theorem lowerRate_pos (lengths : Fin 8 → Nat)
    (valid : ∀ index, 30 ≤ lengths index) (bounded : ∀ index, lengths index ≤ 59) :
    0 < lowerRate lengths := by
  apply ENNReal.div_pos
  · exact_mod_cast Nat.ne_of_gt (lowerCount_pos lengths valid bounded)
  · simp

theorem lowerRate_le_one (cells : Equiv.Perm Cell) (noise : Cell → Offset) (lengths : Fin 8 → Nat)
    (valid : ∀ index, 30 ≤ lengths index) (bounded : ∀ index, lengths index ≤ 59)
    (sampler : SampleableType WordBlock) : lowerRate lengths ≤ 1 :=
  (success_bounds cells noise lengths valid bounded sampler).1.trans (prEvent_le_one _)

/-- The public upper/lower ratio is exactly the previously certified joint
word-fiber factor; the common assignment and row counts cancel. -/
theorem upperRate_eq (lengths : Fin 8 → Nat) :
    upperRate lengths = SigningSimulation.factor * lowerRate lengths := by
  have nonzero : ((scalarOrder - 16 : Nat) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (show scalarOrder - 16 ≠ 0 by decide +kernel)
  have finite : ((scalarOrder - 16 : Nat) : ℝ≥0∞) ≠ ⊤ := by simp
  rw [SigningSimulation.factor_eq, lowerRate, upperRate, lowerCount, upperCount]
  simp only [Nat.cast_mul]
  symm
  calc
    _ = ((SigningSupport.choices.card : ℝ≥0∞) *
        ((scalarOrder + 511 * Curve.DigestSampling.excess : Nat) : ℝ≥0∞) *
        (∏ index, rowSize (lengths index) : Nat) / Fintype.card WordBlock) *
        (((scalarOrder - 16 : Nat) : ℝ≥0∞) * ((scalarOrder - 16 : Nat) : ℝ≥0∞)⁻¹) := by
      simp only [div_eq_mul_inv]
      ring
    _ = _ := by rw [ENNReal.mul_inv_cancel nonzero finite]; simp [mul_assoc]

/-- A public lower success rate and one copy of the common fiber factor
dominate every full source-output/word event. The rate is unconditioned,
and the simulator retains the source's exact ordered assignment and words. -/
theorem source_rate_le (cells : Equiv.Perm Cell) (noise : Cell → Offset) (lengths : Fin 8 → Nat)
    (present : SigningSupport.choices.Nonempty)
    (valid : ∀ index, 30 ≤ lengths index) (bounded : ∀ index, lengths index ≤ 59)
    (sampler : SampleableType WordBlock) (event : List UniqueSigning.Candidate → WordBlock → Prop) :
    Pr{let words ← @uniformSample WordBlock sampler}[SigningSimulation.Released cells noise lengths event words] ≤
      SigningSimulation.factor * lowerRate lengths *
        Pr{let result ← SigningSimulation.simulate cells noise lengths present valid bounded}[
          event (List.ofFn result.1.val) result.2.val] := by
  let := sampler
  let := SigningSimulation.supported_nonempty present
  let := SigningSimulation.fiber_nonempty cells noise lengths valid bounded
  have upper : ∀ assignment : SigningSimulation.Supported,
      Fintype.card (SigningSimulation.Fiber cells noise lengths assignment) ≤
        (scalarOrder + 511 * Curve.DigestSampling.excess) * ∏ index, rowSize (lengths index) := by
    intro assignment
    simpa only [Fintype.card_coe] using
      (assignmentWords_card_bounds cells noise lengths assignment.val valid bounded).2
  have density := Security.FiberRate.event_le _ upper
    (fun result : SigningSimulation.Accepted cells noise lengths => result.2.val)
    (fun result => event (List.ofFn result.1.val) result.2.val)
  have coefficient :
      ((Fintype.card SigningSimulation.Supported : ℝ≥0∞) *
        (((scalarOrder + 511 * Curve.DigestSampling.excess) * ∏ index, rowSize (lengths index) : Nat) : ℝ≥0∞) /
        Fintype.card WordBlock) = upperRate lengths := by
    simp only [SigningSimulation.Supported, Fintype.card_coe, upperRate, upperCount, Nat.cast_mul]
  rw [coefficient, upperRate_eq] at density
  refine le_trans (prEvent_mono _ _ _ ?_) density
  rintro words ⟨output, returned, occurs⟩
  obtain ⟨assignment, same, member, allowed⟩ :=
    SigningSupport.checkedAttempt_output cells noise lengths bounded words output returned
  refine ⟨⟨⟨assignment, allowed⟩, ⟨words, member⟩⟩, rfl, ?_⟩
  simpa only [same] using occurs

end PQSBImprove.Generator.SigningRate
