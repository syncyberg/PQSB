/- The numerical ledger for the public guarded verifier reduction. Only
the raw coupling and causal exception terms use the proved 102-query
suffix. Retained-event and exposure accounting still use the original
completion budget until their separate transport proofs are available.
This ledger alone does not establish a security bound. -/
import PQSBImprove.Security.GeneratedSoundnessCharge

noncomputable section
namespace PQSBImprove.Security.GuardedSoundnessCharge
open Generator
open scoped ENNReal

def rawQueries (attempts preQueries postQueries : Nat) : Nat :=
  113 + (preQueries + 4 + 20 * attempts + postQueries) + 102

def total (bound attempts : Nat) (level : SourceSimulation.Level)
    (preQueries postQueries : Nat) : ℝ≥0∞ :=
  SigningSimulation.factor *
    (ByteChainSecurity.securityBound (preQueries + postQueries + 34) +
      OfferedRetainedAverage.charge bound level attempts (113 + preQueries) postQueries) +
  ByteChainSecurity.securityBound (preQueries + postQueries + 23) +
  GeneratedSoundnessCharge.exposure level preQueries postQueries + GeneratedChain.collisionBound +
  RawTableReduction.birthday (rawQueries attempts preQueries postQueries) +
  CausalBadBound.charge bound (rawQueries attempts preQueries postQueries)

theorem rawQueries_gap (attempts preQueries postQueries : Nat) :
    GeneratedSoundnessCharge.rawQueries attempts preQueries postQueries =
      rawQueries attempts preQueries postQueries + 79966 := by
  unfold GeneratedSoundnessCharge.rawQueries rawQueries
  omega

theorem rawQueries_le (attempts preQueries postQueries : Nat) :
    rawQueries attempts preQueries postQueries ≤
      GeneratedSoundnessCharge.rawQueries attempts preQueries postQueries := by
  rw [rawQueries_gap]
  omega

theorem birthday_mono : Monotone RawTableReduction.birthday := by
  intro small large bounded
  unfold RawTableReduction.birthday
  gcongr

theorem causal_mono (bound : Nat) : Monotone (CausalBadBound.charge bound) := by
  intro small large bounded
  unfold CausalBadBound.charge
  gcongr

/-- Both original raw exceptional costs remain; only their common query
budget decreases. No claim is made about the other accounting terms. -/
theorem raw_loss (bound attempts preQueries postQueries : Nat) :
    RawTableReduction.birthday (rawQueries attempts preQueries postQueries) +
      CausalBadBound.charge bound (rawQueries attempts preQueries postQueries) =
    let queries := rawQueries attempts preQueries postQueries
    (queries : ℝ≥0∞) * ((queries : ℝ≥0∞) * SelfEmbedding.charge bound) +
      2 * RawTableReduction.birthday queries := by
  simp only [CausalBadBound.charge, RawTableReduction.birthday]
  ring

theorem total_le (bound attempts preQueries postQueries : Nat) (level : SourceSimulation.Level) :
    total bound attempts level preQueries postQueries ≤
      GeneratedSoundnessCharge.total bound attempts level preQueries postQueries := by
  unfold total GeneratedSoundnessCharge.total
  exact add_le_add (add_le_add le_rfl (birthday_mono (rawQueries_le attempts preQueries postQueries)))
    (causal_mono bound (rawQueries_le attempts preQueries postQueries))

end PQSBImprove.Security.GuardedSoundnessCharge
