/- Assemble all proved original-game charges and close the idle branch.
Only the explicitly guarded offered base mass remains symbolic. This is
not yet the complete numerical soundness theorem. -/
import PQSBImprove.Security.GeneratedIdleBound
import PQSBImprove.Security.GeneratedOfferedReduction

noncomputable section
namespace PQSBImprove.Security.GeneratedResidualBound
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
    (checker : (Fin 113 → Item) → SigningWordFibers.WordBlock → GeneralPayload.Payload → Bool)

/-- One signing factor multiplies the whole offered branch. The idle,
exposure, setup and original raw-oracle errors remain outside that factor.
The two birthday-shaped contributions have different proved origins and
are retained separately by the original coupling theorem. -/
theorem original_bound (permutations : ProbComp (Equiv.Perm KeyMaterial.Cell))
    (preQueries postQueries : Nat)
    (preBound : ∀ pool, IsTotalQueryBound (publicPre pool) preQueries)
    (postBound : ∀ pool prior released, IsTotalQueryBound (publicPost pool prior released) postQueries) :
    Pr{let result ← GeneratedPhysicalNovelty.original large level pub fits contexts
        (GeneratedSourceExecution.components (by omega) contexts builders) publicPre
        (DeterministicSchedule.productionSchedule scheduleBound) publicPost coins raw index
        (GeneratedIdealSetup.sample permutations)}[
      result.2 = true ∧ GeneratedPhysicalNovelty.Fresh contexts
        (DeterministicSchedule.productionSchedule scheduleBound) coins raw index result.1] ≤
      SigningSimulation.factor *
        (GeneratedOfferedReduction.baseMass large (KeySampling.idealSecrets permutations) level pub pubFits fits contexts builders
          publicPre scheduleBound publicPost coins raw index checker (GeneratedIdealSetup.sample permutations) +
          OfferedRetainedAverage.charge bound level count (113 + preQueries) postQueries) +
      ByteChainSecurity.securityBound (preQueries + postQueries + 23) +
      (3 * ((113 + preQueries + 4 : Nat) : ℝ≥0∞) + (postQueries + 80068 : Nat)) *
        SigningRate.upperRate (SourceSimulation.lengths level) +
      GeneratedChain.collisionBound + RawTableReduction.birthday (113 + (preQueries + 4 + 20 * count + postQueries) + 80068) +
      CausalBadBound.charge bound (113 + (preQueries + 4 + 20 * count + postQueries) + 80068) := by
  have original := GeneratedFreshReduction.original_bound large (KeySampling.idealSecrets permutations) level pub pubFits fits
    contexts builders publicPre scheduleBound publicPost coins raw index checker (GeneratedIdealSetup.sample permutations)
    preQueries postQueries preBound postBound
  have offered := GeneratedOfferedReduction.offered_bound large (KeySampling.idealSecrets permutations) level pub pubFits fits
    contexts builders publicPre scheduleBound publicPost coins raw index checker (GeneratedIdealSetup.sample permutations)
    preQueries postQueries preBound postBound
  have idle := GeneratedIdleBound.idle_bound large level pub pubFits fits contexts builders publicPre scheduleBound publicPost
    coins raw index permutations preQueries postQueries preBound postBound
  have branches := add_le_add (mul_le_mul_of_nonneg_left offered (show 0 ≤ SigningSimulation.factor from zero_le)) idle
  exact original.trans (add_le_add (add_le_add (add_le_add (add_le_add branches le_rfl) le_rfl) le_rfl) le_rfl)

end PQSBImprove.Security.GeneratedResidualBound
