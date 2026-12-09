/- The original accepted-and-fresh game with the smaller public guarded
raw reduction. The verifier's 102 external queries replace only the raw
coupling/causal budget. The unchanged original completion still supplies
all source, exposure, retained counting and offered/idle base bounds.

This is a classical finite ideal-table statement. Native execution,
concrete-hash security, solver scheduling, ledger authenticity and quantum
queries are not identified with that experiment. -/
import PQSBImprove.Security.GuardedGeneratedReduction
import PQSBImprove.Security.GeneratedGoodBound
import PQSBImprove.Security.GuardedSoundnessCharge
import PQSBImprove.Security.CanonicalDomainBound

noncomputable section
namespace PQSBImprove.Security.GuardedSoundness
open OracleComp OracleSpec Selection Segwit Transaction Sighash CanonicalFields
open TypedHashChain ByteDoubleHash Generator
open scoped ENNReal

variable {bound count : Nat} {Before After : Type}
    (large : 4000000 ≤ bound) (level : SourceSimulation.Level) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (contexts : Before → Context) (builders : ∀ before, GeneratedSourceExecution.Builder (contexts before))
    (publicPre : Bytecode.CommitmentPool → OracleComp (SharedBaseQueries.RawSpec bound) Before)
    (scheduleBound : count ≤ NonceSchedule.count)
    (publicPost : Bytecode.CommitmentPool → SourceExecution.Prior bound Before →
      SourceExecution.Release count GeneralPayload.Payload → OracleComp (SharedBaseQueries.RawSpec bound) After)
    (coins : UtxoSet) (raw : After → Bytes) (index : After → Nat)

local notation "fits" => CanonicalDomainBound.fits large (55 + level.val) pub pubFits
local notation "nonces" => DeterministicSchedule.productionSchedule scheduleBound

/-- Same original experiment and novelty event as GeneratedSoundness;
all semantic reductions and event masses are discharged. The exceptional
script branch is paid within the existing causal loss, not charged again. -/
theorem original_bound (permutations : ProbComp (Equiv.Perm KeyMaterial.Cell))
    (preQueries postQueries : Nat)
    (preBound : ∀ pool, IsTotalQueryBound (publicPre pool) preQueries)
    (postBound : ∀ pool prior released, IsTotalQueryBound (publicPost pool prior released) postQueries) :
    Pr{let result ← GeneratedPhysicalNovelty.original large level pub fits contexts
        (GeneratedSourceExecution.components (by omega) contexts builders) publicPre nonces publicPost coins raw index
        (GeneratedIdealSetup.sample permutations)}[
      result.2 = true ∧ GeneratedPhysicalNovelty.Fresh contexts nonces coins raw index result.1] ≤
      GuardedSoundnessCharge.total bound count level preQueries postQueries := by
  have initial := GuardedGeneratedReduction.guarded_bound large level pub fits contexts
    (GeneratedSourceExecution.components (by omega) contexts builders) publicPre nonces publicPost coins raw index
    pubFits (GeneratedIdealSetup.sample permutations) preQueries postQueries preBound postBound
  have remaining := GeneratedGoodBound.numerical_bound large level pub pubFits fits contexts builders
    publicPre scheduleBound publicPost coins raw index permutations preQueries postQueries preBound postBound
  simp only [GeneratedVisibleReduction.originalJoint, prEvent_norm] at remaining
  exact initial.trans (add_le_add (add_le_add (add_le_add remaining le_rfl) le_rfl) le_rfl)

end PQSBImprove.Security.GuardedSoundness
