/- Close the original guarded offered base mass with the numerical bound
for the complete public interpreter. Original source offers are sampled
before canonical answers; all execution qualifiers survive until the actual
whole-program event implication has been established. -/
import PQSBImprove.Security.GeneratedOfferedReduction
import PQSBImprove.Security.OfferedPublicMarginal
import PQSBImprove.Security.SourceOfferedBase

noncomputable section
namespace PQSBImprove.Security.GeneratedOfferedBound
open OracleComp OracleSpec Selection Segwit Transaction Sighash CanonicalFields
open TypedHashChain ByteDoubleHash Generator FirstSuccess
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

local notation "enough" => (Nat.le_trans (by decide : 520 ≤ 4000000) large)
local notation "nonces" => DeterministicSchedule.productionSchedule scheduleBound

private theorem average_bound (permutations : ProbComp (Equiv.Perm KeyMaterial.Cell))
    (cells : ∀ (background : GeneratedSourceAverage.Background large level pub fits)
      (choice : Option (Fin count × FixedScheduleSimulation.RequestTree)),
      choice ∈ support (FixedScheduleSimulation.simulator level (List.ofFn (id : Fin count → Fin count))
        (GeneratedSourceExecution.key enough background.1.2.1 background.1.2.2 background.1.1.cells background.1.1.noise).2) →
      ∀ answers : AdaptiveBlocks.Answers Fields,
      Picked (fun released => GeneratedOfferedReduction.baseEvent large (KeySampling.idealSecrets permutations)
        level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index background
        released.1 released.2.1 released.2.2 answers)
        (GeometricRequests.execute ((SourceSimulation.construction (KeySampling.idealSecrets permutations) level checker).simOut
          (GeneratedSourceExecution.oracle enough background.1.2.1 background.1.2.2)
          (GeneratedSourceExecution.key enough background.1.2.1 background.1.2.2 background.1.1.cells background.1.1.noise)) choice) →
      BaseClassifierOffered.Accepted enough (KeySampling.idealSecrets permutations) background.1.2.2
        (OfferedPublicMarginal.observed large level pub pubFits fits nonces coins raw index background answers
          (OfferedPublicMarginal.descriptor large contexts builders publicPre publicPost
            (GeneratedSourceExecution.key enough background.1.2.1 background.1.2.2 background.1.1.cells background.1.1.noise).2 choice)))
    (preQueries postQueries : Nat)
    (preBound : ∀ pool, IsTotalQueryBound (publicPre pool) preQueries)
    (postBound : ∀ pool prior released, IsTotalQueryBound (publicPost pool prior released) postQueries) :
    GeneratedOfferedReduction.baseMass large (KeySampling.idealSecrets permutations) level pub pubFits fits contexts builders
      publicPre scheduleBound publicPost coins raw index checker (GeneratedIdealSetup.sample permutations) ≤
      ByteChainSecurity.securityBound (preQueries + postQueries + 34) := by
  have bounded := OfferedPublicMarginal.probability_bound large level pub pubFits fits nonces coins raw index
    contexts builders publicPre publicPost permutations preQueries postQueries preBound postBound
  refine le_trans ?_ bounded
  unfold GeneratedOfferedReduction.baseMass GeneratedOfferedReduction.baseExperiment
    GeneratedOfferedProbability.experiment OfferedPublicMarginal.experiment
  simp only [prEvent_norm]
  apply prEvent_bind_mono_of_support
  intro background _
  apply prEvent_bind_mono_of_support
  intro choice present
  apply prEvent_mono
  intro answers occurs
  exact cells background choice present answers occurs

/-- The actual original residual has the public numerical base bound.
Its event implication is derived from the whole executed program, so the
only caller premises are the original public query limits. -/
theorem base_bound (permutations : ProbComp (Equiv.Perm KeyMaterial.Cell))
    (preQueries postQueries : Nat)
    (preBound : ∀ pool, IsTotalQueryBound (publicPre pool) preQueries)
    (postBound : ∀ pool prior released, IsTotalQueryBound (publicPost pool prior released) postQueries) :
    GeneratedOfferedReduction.baseMass large (KeySampling.idealSecrets permutations) level pub pubFits fits contexts builders
      publicPre scheduleBound publicPost coins raw index checker (GeneratedIdealSetup.sample permutations) ≤
      ByteChainSecurity.securityBound (preQueries + postQueries + 34) := by
  apply average_bound large level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index checker
    permutations _ preQueries postQueries preBound postBound
  intro background choice present answers occurs
  exact SourceOfferedBase.cell large level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index
    background answers (KeySampling.idealSecrets permutations) checker choice present occurs

end PQSBImprove.Security.GeneratedOfferedBound
