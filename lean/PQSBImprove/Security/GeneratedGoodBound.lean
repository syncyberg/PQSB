/- The original generated good branch has a fully numerical bound,
independent of how the preceding raw-oracle reduction reaches it. This
reuses the literal old completion and its exposure/retained-event budgets.
No new event implication, base-security premise or signer law is assumed. -/
import PQSBImprove.Security.GeneratedOfferedBound
import PQSBImprove.Security.GeneratedSoundnessCharge

noncomputable section
namespace PQSBImprove.Security.GeneratedGoodBound
open OracleComp OracleSpec Selection Segwit Transaction Sighash CanonicalFields
open TypedHashChain ByteDoubleHash Generator
open scoped ENNReal

variable {bound count : Nat} {Before After : Type}
    (large : 4000000 ≤ bound) (level : SourceSimulation.Level) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (fits : ∀ pool, blockBound pool (55 + level.val) pub ≤ bound)
    (contexts : Before → Context) (builders : ∀ before, GeneratedSourceExecution.Builder (contexts before))
    (publicPre : Bytecode.CommitmentPool → OracleComp (SharedBaseQueries.RawSpec bound) Before)
    (scheduleBound : count ≤ NonceSchedule.count)
    (publicPost : Bytecode.CommitmentPool → SourceExecution.Prior bound Before →
      SourceExecution.Release count GeneralPayload.Payload → OracleComp (SharedBaseQueries.RawSpec bound) After)
    (coins : UtxoSet) (raw : After → Bytes) (index : After → Nat)

local notation "nonces" => DeterministicSchedule.productionSchedule scheduleBound

/-- All offered and idle masses are discharged for the same original
joint experiment, retaining the actual freshness and cache/log guards. -/
theorem numerical_bound (permutations : ProbComp (Equiv.Perm KeyMaterial.Cell))
    (preQueries postQueries : Nat)
    (preBound : ∀ pool, IsTotalQueryBound (publicPre pool) preQueries)
    (postBound : ∀ pool prior released, IsTotalQueryBound (publicPost pool prior released) postQueries) :
    Pr{let result ← GeneratedVisibleReduction.originalJoint large level pub pubFits fits contexts builders
        publicPre scheduleBound publicPost coins raw index (GeneratedIdealSetup.sample permutations)}[
      GeneratedSetupCharge.Good (by omega) result.1 ∧
        (result.2.1.1.2.1 = true ∧ GeneratedPhysicalNovelty.Fresh contexts nonces
          coins raw index result.2.1.1.1.2) ∧
        ¬ CausalBadBound.Bad result.2.1.2 ∧ result.2.2.failed = false] ≤
      SigningSimulation.factor *
        (ByteChainSecurity.securityBound (preQueries + postQueries + 34) +
          OfferedRetainedAverage.charge bound level count (113 + preQueries) postQueries) +
      ByteChainSecurity.securityBound (preQueries + postQueries + 23) +
      GeneratedSoundnessCharge.exposure level preQueries postQueries := by
  have source := GeneratedFreshReduction.source_bound large (KeySampling.idealSecrets permutations) level pub pubFits fits
    contexts builders publicPre scheduleBound publicPost coins raw index (fun _ _ _ => true)
    (GeneratedIdealSetup.sample permutations) preQueries postQueries preBound postBound
  have offered := GeneratedOfferedReduction.offered_bound large (KeySampling.idealSecrets permutations) level pub pubFits fits
    contexts builders publicPre scheduleBound publicPost coins raw index (fun _ _ _ => true)
    (GeneratedIdealSetup.sample permutations) preQueries postQueries preBound postBound
  have base := GeneratedOfferedBound.base_bound large level pub pubFits fits contexts builders publicPre scheduleBound publicPost
    coins raw index (fun _ _ _ => true) permutations preQueries postQueries preBound postBound
  have idle := GeneratedIdleBound.idle_bound large level pub pubFits fits contexts builders publicPre scheduleBound publicPost
    coins raw index permutations preQueries postQueries preBound postBound
  have branches := add_le_add
    (mul_le_mul_of_nonneg_left (offered.trans (add_le_add base le_rfl))
      (show 0 ≤ SigningSimulation.factor from zero_le)) idle
  exact source.trans (add_le_add branches le_rfl)

end PQSBImprove.Security.GeneratedGoodBound
