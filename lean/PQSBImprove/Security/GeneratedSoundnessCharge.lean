/- An explicit numerical ledger for the fixed generated construction.
This module defines the candidate final charge and expands its terms; the
definition alone is not a security theorem. All query counters are those
of the original execution or the proved erased public base programs. -/
import PQSBImprove.Security.GeneratedResidualBound

noncomputable section
namespace PQSBImprove.Security.GeneratedSoundnessCharge
open Generator
open scoped ENNReal

def preWork (preQueries : Nat) : Nat := 113 + preQueries + 4
def postWork (postQueries : Nat) : Nat := postQueries + 80068
def rawQueries (attempts preQueries postQueries : Nat) : Nat :=
  113 + (preQueries + 4 + 20 * attempts + postQueries) + 80068

theorem rawQueries_eq (attempts preQueries postQueries : Nat) :
    rawQueries attempts preQueries postQueries = preWork preQueries + 20 * attempts + postWork postQueries := by
  unfold rawQueries preWork postWork
  omega

def exposure (level : SourceSimulation.Level) (preQueries postQueries : Nat) : ℝ≥0∞ :=
  (3 * (preWork preQueries : ℝ≥0∞) + (postWork postQueries : ℝ≥0∞)) *
    SigningRate.upperRate (SourceSimulation.lengths level)

def total (bound attempts : Nat) (level : SourceSimulation.Level) (preQueries postQueries : Nat) : ℝ≥0∞ :=
  SigningSimulation.factor *
    (ByteChainSecurity.securityBound (preQueries + postQueries + 34) +
      OfferedRetainedAverage.charge bound level attempts (113 + preQueries) postQueries) +
  ByteChainSecurity.securityBound (preQueries + postQueries + 23) +
  exposure level preQueries postQueries + GeneratedChain.collisionBound +
  RawTableReduction.birthday (rawQueries attempts preQueries postQueries) +
  CausalBadBound.charge bound (rawQueries attempts preQueries postQueries)

/-- The two birthday terms have distinct origins: real/independent lazy
coupling and the original observed raw-collision event. Both are retained. -/
theorem raw_loss (bound attempts preQueries postQueries : Nat) :
    RawTableReduction.birthday (rawQueries attempts preQueries postQueries) +
      CausalBadBound.charge bound (rawQueries attempts preQueries postQueries) =
    let queries := rawQueries attempts preQueries postQueries
    (queries : ℝ≥0∞) * ((queries : ℝ≥0∞) * SelfEmbedding.charge bound) +
      2 * RawTableReduction.birthday queries := by
  simp only [CausalBadBound.charge, RawTableReduction.birthday]
  ring

/-- Readable retained curve/window accounting with all generated setup,
component preread and actual checker/completion queries included once. -/
theorem retained_charge (bound attempts preQueries postQueries : Nat) (level : SourceSimulation.Level) :
    OfferedRetainedAverage.charge bound level attempts (113 + preQueries) postQueries =
      (3 * (preWork preQueries : ℝ≥0∞) + (postWork postQueries : ℝ≥0∞)) *
        CurveForgerBound.alpha (SourceSimulation.lengths level) +
      ((preWork preQueries + postWork postQueries : Nat) : ℝ≥0∞) *
        ((((20 * attempts + (preWork preQueries + postWork postQueries)) * (bound + 1 - 32) : Nat) : ℝ≥0∞) /
          (2 : ℝ≥0∞)^256) := rfl

end PQSBImprove.Security.GeneratedSoundnessCharge
