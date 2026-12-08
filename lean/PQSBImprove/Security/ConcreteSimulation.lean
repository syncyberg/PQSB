/- Numeric parameters and literal fixed-oracle composition for the four
113-commitment source schedules. The checker permits arbitrary forged tags
and ECV data; its ForgerBound and the reply-only simulator are proved in
CurveForgerBound. The numeric certificates below are transported from the
pinned upstream vectors, with the 256-bit reduction error kept explicit.

The final theorem is the intermediate independent full-table challenge game
with independently uniform signing nonces. Its two base-game reduction
terms remain explicit. It does not identify this challenge game with shared
SHA/component-hash execution or the production deterministic nonce scan. -/
import PQSBImprove.Security.CurveForgerBound
import PQSBImprove.Generator.ArrangementCertificate
import Introspection.Script.Main

namespace PQSBImprove.Security.ConcreteSimulation
open OracleComp OracleSpec Introspection.Script TypedHashChain Generator
open SourceSimulation FixedQueries
open scoped ENNReal

attribute [local irreducible] PQSB.arrNum

/-- Strict integer exponents corresponding to first DER limits 55, 56, 57,
and 58. The upstream descriptive row names are 88, 80, 72, and 64. -/
def certifiedBits (level : Level) : Nat := 87 - 8 * level.val

theorem lengths_55 : lengths 0 = PQSB.pptD88 := by
  funext index
  fin_cases index <;> rfl

theorem lengths_56 : lengths 1 = PQSB.pptD80 := by
  funext index
  fin_cases index <;> rfl

theorem lengths_57 : lengths 2 = PQSB.tag113D72 := by
  funext index
  fin_cases index <;> rfl

theorem lengths_58 : lengths 3 = PQSB.tag113D64 := by
  funext index
  fin_cases index <;> rfl

/-- Reuse the four kernel-checked upstream arithmetic certificates after
proving the actual source schedule equalities. -/
theorem scalar_certificate (level : Level) :
    PQSB.arrNum 1 (lengths level) * 2 ^ certifiedBits level < Encoding.scalarOrder ^ 9 := by
  obtain ⟨at64, at72, at80, at88⟩ := ArrangementCertificate.one_arrangement_certificates
  fin_cases level
  · change PQSB.arrNum 1 (lengths 0) * 2 ^ 87 < Encoding.scalarOrder ^ 9
    rw [lengths_55]
    exact at88
  · change PQSB.arrNum 1 (lengths 1) * 2 ^ 79 < Encoding.scalarOrder ^ 9
    rw [lengths_56]
    exact at80
  · change PQSB.arrNum 1 (lengths 2) * 2 ^ 71 < Encoding.scalarOrder ^ 9
    rw [lengths_57]
    exact at72
  · change PQSB.arrNum 1 (lengths 3) * 2 ^ 63 < Encoding.scalarOrder ^ 9
    rw [lengths_58]
    exact at64

theorem rational_alpha_lt (level : Level) :
    CurveForgerBound.rationalAlpha (lengths level) <
      1 / (2 : ℚ) ^ certifiedBits level + 1 / (2 : ℚ) ^ 123 :=
  add_lt_add (Curve.WordCounting.scalar_bound_lt (scalar_certificate level))
    Curve.DigestSampling.nine_bias_lt

noncomputable def numericAlpha (level : Level) : ℝ≥0∞ :=
  1 / (2 : ℝ≥0∞) ^ certifiedBits level + 1 / (2 : ℝ≥0∞) ^ 123

private theorem ofReal_bit_sum (first second : Nat) :
    ENNReal.ofReal ((1 / (2 : ℚ) ^ first + 1 / (2 : ℚ) ^ second : ℚ) : ℝ) =
      1 / (2 : ℝ≥0∞) ^ first + 1 / (2 : ℝ≥0∞) ^ second := by
  simp only [Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat]
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1 <;>
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one,
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]

/-- The loss from reducing nine uniform words is added once to the union
event, rather than paid independently for each candidate arrangement. -/
theorem alpha_lt (level : Level) :
    CurveForgerBound.alpha (lengths level) < numericAlpha level := by
  have castBound : (CurveForgerBound.rationalAlpha (lengths level) : ℝ) <
      ((1 / (2 : ℚ) ^ certifiedBits level + 1 / (2 : ℚ) ^ 123 : ℚ) : ℝ) :=
    Rat.cast_lt.mpr (rational_alpha_lt level)
  have converted := (ENNReal.ofReal_lt_ofReal_iff
    (show (0 : ℝ) < ((1 / (2 : ℚ) ^ certifiedBits level + 1 / (2 : ℚ) ^ 123 : ℚ) : ℝ) by
      positivity)).mpr castBound
  rw [ofReal_bit_sum] at converted
  exact converted

theorem numericAlpha_levels :
    numericAlpha 0 = 1 / (2 : ℝ≥0∞) ^ 87 + 1 / (2 : ℝ≥0∞) ^ 123 ∧
    numericAlpha 1 = 1 / (2 : ℝ≥0∞) ^ 79 + 1 / (2 : ℝ≥0∞) ^ 123 ∧
    numericAlpha 2 = 1 / (2 : ℝ≥0∞) ^ 71 + 1 / (2 : ℝ≥0∞) ^ 123 ∧
    numericAlpha 3 = 1 / (2 : ℝ≥0∞) ^ 63 + 1 / (2 : ℝ≥0∞) ^ 123 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The same explicit bound applies to the full finite query-table event
for any fixed scalar family and any release passing the cap-one checker. -/
theorem prior_tableProbability_lt (level : Level)
    (openingS : Fin 113 → ZMod Encoding.scalarOrder)
    {openings : Fin 8 → Fin 113} {tags : Fin 3 → Fin 113}
    (checked : ArrangementCertificate.check openings tags = true) :
    tableProbability (fun alternative => Curve.PriorDigestSet (lengths level) openingS
      (alternativeAfter alternative) (alternativeBefore alternative)
      (Finset.univ.image openings) (Finset.univ.image tags)) <
      1 / (2 : ℚ) ^ certifiedBits level + 1 / (2 : ℚ) ^ 123 :=
  ArrangementCertificate.prior_tableProbability_lt (lengths level) (lengths_bounded level)
    openingS checked (certifiedBits level) (scalar_certificate level)

/-- Literal ForgerBound with all four numeric parameter choices. Reachable
source releases supply the setup guard and the actual first-plan check. -/
theorem forgerBound (secrets : ProbComp (Fin 113 → Item)) (level : Level) :
    (CurveForgerBound.construction secrets level).ForgerBound (numericAlpha level) := by
  intro oracle key released reachable
  exact (CurveForgerBound.forgerBound secrets level oracle key released reachable).trans
    (alpha_lt level).le

/-- The full-table checker and full-payload simulator satisfy the two
literal upstream hypotheses with a derived, strictly near-one factor. -/
theorem parameters (secrets : ProbComp (Fin 113 → Item)) (level : Level) :
    (CurveForgerBound.construction secrets level).ForgerBound (numericAlpha level) ∧
    (CurveForgerBound.construction secrets level).Simulatable
      (CurveForgerBound.simulator level) SigningSimulation.factor ∧
    SigningSimulation.factor < 1 + 1 / (2 : ℝ≥0∞) ^ 117 :=
  ⟨forgerBound secrets level, CurveForgerBound.simulatable secrets level, SourceSimulation.factor_lt⟩

variable {Message Nonce : Type} [Fintype Message] [Fintype Nonce]
  [DecidableEq Message] [DecidableEq Nonce] [SampleableType Nonce]

/-- The pinned three-step theorem now applies with no assumed ForgerBound
or simulation density. This fixed-H/key statement retains both reductions
and the independent random-nonce collision term exactly as upstream. -/
theorem fixed_bound (secrets : ProbComp (Fin 113 → Item)) (level : Level)
    (rounds queries : Nat) (oracle : UpstreamTable) (key : ConstructionRequests.Key)
    (adversary : Tree UpstreamInput Item Message Nonce Table GeneralPayload.Payload)
    (bounded : adversary.Within queries) :
    let construction := CurveForgerBound.construction secrets level
    Pr{let table ← $ᵗ (Message × Nonce → Table); let nonces ← $ᵗ (Fin rounds → Nonce)}[
      construction.wins oracle table key nonces adversary] ≤
      SigningSimulation.factor *
        Pr{let table ← $ᵗ (Message × Nonce → Table); let nonce ← $ᵗ Nonce; let simulated ← CurveForgerBound.simulator level (construction.base.pk key)}[
          Introspection.Malleable.wins construction.base oracle key
            (construction.simTree table nonce simulated adversary)] +
        Pr{let table ← $ᵗ (Message × Nonce → Table)}[
          Introspection.Malleable.wins construction.base oracle key (construction.botTree table adversary)] +
        (((queries * rounds + rounds * (rounds - 1) / 2 : Nat) : ℝ≥0∞) / Fintype.card Nonce +
          (queries + 1) * numericAlpha level) :=
  (CurveForgerBound.construction secrets level).fixed_bound (CurveForgerBound.simulator level)
    (numericAlpha level) SigningSimulation.factor (forgerBound secrets level)
    (CurveForgerBound.simulatable secrets level) rounds queries oracle key adversary bounded

end PQSBImprove.Security.ConcreteSimulation
