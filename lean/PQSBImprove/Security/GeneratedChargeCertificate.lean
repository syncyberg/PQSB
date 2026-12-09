/- Quantitative certificates for the final classical ideal-table charge.
Finite supported assignment families are bounded by their ambient function
space; no secret/word/table enumeration is evaluated. The public-budget
certificates are deliberately conservative and do not identify ideal hashes
with the deployed concrete algorithms. -/
import PQSBImprove.Security.GeneratedSoundnessCharge
import PQSBImprove.Security.ConcreteSimulation

noncomputable section
namespace PQSBImprove.Security.GeneratedChargeCertificate
open Generator Encoding SigningFibers SigningWordFibers
open scoped ENNReal NNReal

attribute [local irreducible] SigningSupport.choices KeyMaterial.spread SigningRate.upperRate

theorem word_card : Fintype.card WordBlock = (2 ^ 256) ^ 9 := by
  rw [← Nat.card_eq_fintype_card, Nat.card_fun]
  simp only [Curve.DigestSampling.Word, Nat.card_fin, Curve.DigestSampling.wordCount]


theorem choices_card_le : SigningSupport.choices.card ≤ 226 ^ 8 := by
  have all := Finset.card_le_card (Finset.subset_univ SigningSupport.choices)
  simpa only [Finset.card_univ, Assignment, Fintype.card_fun, UniqueSigning.Candidate,
    Fintype.card_prod, Fintype.card_bool, KeyMaterial.Cell, Fintype.card_fin, Nat.reduceMul] using all

/-- Public numerator bound using all 226 signed entries at every position;
actual distinct-entry and first-plan restrictions can only decrease it. -/
def rateNumerator (level : SourceSimulation.Level) : Nat :=
  226 ^ 8 * ((scalarOrder + 511 * Curve.DigestSampling.excess) *
    ∏ index, rowSize (SourceSimulation.lengths level index))

theorem upperCount_le (level : SourceSimulation.Level) :
    SigningRate.upperCount (SourceSimulation.lengths level) ≤ rateNumerator level :=
  Nat.mul_le_mul_right _ choices_card_le

/-- Coarse one-draw exponents for the four supported length schedules.
This bounds signing exposure, a different event from forged curve checks. -/
def rateBits (level : SourceSimulation.Level) : Nat := 33 - 8 * level.val

theorem rate_certificate (level : SourceSimulation.Level) :
    rateNumerator level * 2 ^ rateBits level < (2 ^ 256) ^ 9 := by
  fin_cases level <;> decide +kernel

/-- Every term in the final charge is finite at finite public budgets.
In particular no zero denominator is hidden in the finite-word rate. -/
theorem finite (bound attempts : Nat) (level : SourceSimulation.Level) (preQueries postQueries : Nat) :
    GeneratedSoundnessCharge.total bound attempts level preQueries postQueries < ∞ := by
  have spread : (KeyMaterial.spread : ℝ≥0∞) ≠ 0 := by exact_mod_cast Nat.ne_of_gt KeyMaterial.spread_pos
  have rate : SigningRate.upperRate (SourceSimulation.lengths level) < ∞ := by
    rw [SigningRate.upperRate, word_card]
    finiteness
  have inversePow (power : Nat) : ((2 : ℝ≥0∞) ^ power)⁻¹ < ∞ :=
    ENNReal.inv_lt_top.mpr (ENNReal.pow_pos (by norm_num) power)
  have bit256 := inversePow 256
  have bit160 := inversePow 160
  have denominator : (2 * (2 ^ 256 : ℝ≥0∞))⁻¹ < ∞ :=
    ENNReal.inv_lt_top.mpr (ENNReal.mul_pos (by norm_num) (ENNReal.pow_ne_zero (by norm_num) 256))
  have base (queries : Nat) : ByteChainSecurity.securityBound queries < ∞ := by
    rw [ByteChainSecurity.securityBound_eq]
    have inverse : (KeyMaterial.spread : ℝ≥0∞)⁻¹ < ∞ := ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr spread)
    exact ENNReal.add_lt_top.mpr ⟨
      ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (by norm_num))
        (ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨inverse, ENNReal.mul_lt_top (by norm_num) bit256⟩, bit160⟩),
      ENNReal.mul_lt_top (by norm_num) (ENNReal.add_lt_top.mpr ⟨bit256, bit160⟩)⟩
  have collision : GeneratedChain.collisionBound < ∞ := by
    unfold GeneratedChain.collisionBound
    exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (ENNReal.add_lt_top.mpr ⟨bit256, bit160⟩)
  have birthday (queries : Nat) : RawTableReduction.birthday queries < ∞ := by
    unfold RawTableReduction.birthday
    rw [div_eq_mul_inv]
    exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) denominator
  have causal (queries : Nat) : CausalBadBound.charge bound queries < ∞ := by
    unfold CausalBadBound.charge SelfEmbedding.charge
    simp only [div_eq_mul_inv]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (ENNReal.natCast_lt_top _)
      (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _)
        (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) bit256)),
      ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) denominator⟩
  have coefficient : 3 * (GeneratedSoundnessCharge.preWork preQueries : ℝ≥0∞) +
      (GeneratedSoundnessCharge.postWork postQueries : ℝ≥0∞) < ∞ :=
    ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by norm_num) (ENNReal.natCast_lt_top _), ENNReal.natCast_lt_top _⟩
  have retained : OfferedRetainedAverage.charge bound level attempts (113 + preQueries) postQueries < ∞ := by
    rw [GeneratedSoundnessCharge.retained_charge]
    simp only [div_eq_mul_inv]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top coefficient ENNReal.ofReal_lt_top,
      ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) bit256)⟩
  have factor : SigningSimulation.factor < ∞ := ENNReal.ofReal_lt_top
  have exposure : GeneratedSoundnessCharge.exposure level preQueries postQueries < ∞ :=
    ENNReal.mul_lt_top coefficient rate
  rw [GeneratedSoundnessCharge.total]
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨
    ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top factor (ENNReal.add_lt_top.mpr ⟨base _, retained⟩), base _⟩,
    exposure⟩, collision⟩, birthday _⟩, causal _⟩


/-- The real public exposure rate is bounded without counting the
first-plan support explicitly. -/
theorem upperRate_le (level : SourceSimulation.Level) :
    SigningRate.upperRate (SourceSimulation.lengths level) ≤ 1 / (2 : ℝ≥0∞) ^ rateBits level := by
  rw [SigningRate.upperRate, word_card]
  calc
    _ ≤ (rateNumerator level : ℝ≥0∞) / ((2 ^ 256) ^ 9 : Nat) :=
      ENNReal.div_le_div_right (by exact_mod_cast upperCount_le level) _
    _ ≤ 1 / (2 : ℝ≥0∞) ^ rateBits level := by
      rw [ENNReal.div_le_iff' (by norm_num) (ENNReal.natCast_ne_top _),
        one_div, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le
          (Or.inl (ENNReal.pow_ne_zero (by norm_num) _))
          (Or.inl (ENNReal.pow_ne_top (by norm_num)))]
      exact_mod_cast (rate_certificate level).le

noncomputable def baseUpper (queries : Nat) : ℝ≥0∞ :=
  ((queries + 1 : Nat) : ℝ≥0∞) * 113 *
    ((2 ^ 244 : ℝ≥0∞)⁻¹ + 2 * (2 ^ 256 : ℝ≥0∞)⁻¹ + (2 ^ 160 : ℝ≥0∞)⁻¹) +
    6328 * ((2 ^ 256 : ℝ≥0∞)⁻¹ + (2 ^ 160 : ℝ≥0∞)⁻¹)

theorem base_le (queries : Nat) : ByteChainSecurity.securityBound queries ≤ baseUpper queries := by
  rw [ByteChainSecurity.securityBound_eq, baseUpper]
  gcongr
  exact_mod_cast KeyMaterial.spread_ge

/-- An entirely explicit arithmetic majorant. The factor is rounded up to 2,
the two base bounds use spread ≥ 2^244, and source/curve events keep distinct
exponents. No claim is made that this coarse majorant is tight. -/
noncomputable def publicUpper (bound attempts : Nat) (level : SourceSimulation.Level)
    (preQueries postQueries : Nat) : ℝ≥0∞ :=
  let before := GeneratedSoundnessCharge.preWork preQueries
  let after := GeneratedSoundnessCharge.postWork postQueries
  let coefficient := 3 * (before : ℝ≥0∞) + (after : ℝ≥0∞)
  2 * (baseUpper (preQueries + postQueries + 34) +
    (coefficient * ConcreteSimulation.numericAlpha level +
      ((before + after : Nat) : ℝ≥0∞) *
        ((((20 * attempts + (before + after)) * (bound + 1 - 32) : Nat) : ℝ≥0∞) / (2 : ℝ≥0∞)^256))) +
    baseUpper (preQueries + postQueries + 23) + coefficient * (1 / (2 : ℝ≥0∞)^rateBits level) +
    GeneratedChain.collisionBound + RawTableReduction.birthday (GeneratedSoundnessCharge.rawQueries attempts preQueries postQueries) +
    CausalBadBound.charge bound (GeneratedSoundnessCharge.rawQueries attempts preQueries postQueries)

theorem total_le_publicUpper (bound attempts : Nat) (level : SourceSimulation.Level)
    (preQueries postQueries : Nat) :
    GeneratedSoundnessCharge.total bound attempts level preQueries postQueries ≤
      publicUpper bound attempts level preQueries postQueries := by
  have inverse : 1 / (2 : ℝ≥0∞)^117 ≤ 1 := by
    have small : ((2 : ℝ≥0∞)^117)⁻¹ ≤ (1 : ℝ≥0∞)⁻¹ :=
      ENNReal.inv_le_inv.mpr (one_le_pow₀ (by norm_num))
    simpa only [one_div, inv_one] using small
  have factor : SigningSimulation.factor ≤ 2 := calc
    _ ≤ 1 + 1 / (2 : ℝ≥0∞)^117 := SourceSimulation.factor_lt.le
    _ ≤ 1 + 1 := by gcongr
    _ = 2 := by norm_num
  have alpha := (ConcreteSimulation.alpha_lt level).le
  have rate := upperRate_le level
  rw [GeneratedSoundnessCharge.total, GeneratedSoundnessCharge.retained_charge,
    GeneratedSoundnessCharge.exposure, publicUpper]
  gcongr <;> exact base_le _

/-- A concrete nonvacuity example, not an advertised protocol security level:
Level 55, four-million-byte inputs, 2^32 signing attempts, and 2^20 calls in
each adversarial phase have this conservative total below 2^-10. -/
theorem example_nonvacuous :
    GeneratedSoundnessCharge.total 4000000 (2 ^ 32) 0 (2 ^ 20) (2 ^ 20) < 1 / (2 : ℝ≥0∞)^10 := by
  apply (total_le_publicUpper 4000000 (2 ^ 32) 0 (2 ^ 20) (2 ^ 20)).trans_lt
  have inverse (power : Nat) : ((2 : ℝ≥0∞)^power)⁻¹ = (((2 : ℝ≥0)^power)⁻¹ : ℝ≥0) := by
    rw [ENNReal.coe_inv (pow_ne_zero _ (by norm_num)), ENNReal.coe_pow, ENNReal.coe_ofNat]
  simp only [publicUpper, baseUpper, GeneratedSoundnessCharge.preWork, GeneratedSoundnessCharge.postWork,
    ConcreteSimulation.numericAlpha, ConcreteSimulation.certifiedBits, rateBits,
    GeneratedChain.collisionBound, RawTableReduction.birthday, CausalBadBound.charge,
    SelfEmbedding.charge, GeneratedSoundnessCharge.rawQueries,
    show (2 * (2 ^ 256 : ℝ≥0∞)) = 2 ^ 257 from (pow_succ' (2 : ℝ≥0∞) 256).symm,
    div_eq_mul_inv, inverse]
  norm_cast
  set_option exponentiation.threshold 257 in
    norm_num [Nat.choose]

end PQSBImprove.Security.GeneratedChargeCertificate
