/- The literal idle residual event of the original fresh-spend reduction
implies the public idle base event in the same joint background. This is a
pointwise implication before averaging; no pool or cache is conditioned on. -/
import PQSBImprove.Security.IdleGeneratedAcceptance
import PQSBImprove.Security.GeneratedSourceEvents

noncomputable section
namespace PQSBImprove.Security.SourceIdleBase
open OracleComp OracleSpec Selection Segwit Transaction Sighash CanonicalFields
open TypedHashChain ByteOracleDomains ByteDoubleHash LazyDoubleHash Generator
open SigningWordFibers Introspection.Malleable WitnessBaseReduction

variable {bound count : Nat} {Before Value : Type}
    (large : 4000000 ≤ bound) (level : SourceSimulation.Level) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (fits : ∀ pool, blockBound pool (55 + level.val) pub ≤ bound)
    (contexts : Before → Context) (builders : ∀ before, GeneratedSourceExecution.Builder (contexts before))
    (publicPre : Bytecode.CommitmentPool → OracleComp (SharedBaseQueries.RawSpec bound) Before)
    (scheduleBound : count ≤ NonceSchedule.count)
    (publicPost : Bytecode.CommitmentPool → SourceExecution.Prior bound Before →
      SourceExecution.Release count GeneralPayload.Payload → OracleComp (SharedBaseQueries.RawSpec bound) Value)
    (coins : UtxoSet) (raw : Value → Bytes) (index : Value → Nat)
    (background : GeneratedSourceAverage.Background large level pub fits)
    (answers : AdaptiveBlocks.Answers Fields)

local notation "enough" => (Nat.le_trans (by decide : 520 ≤ 4000000) large)
local notation "components" => GeneratedSourceExecution.components enough contexts builders
local notation "nonces" => DeterministicSchedule.productionSchedule scheduleBound
local notation "clients" => GeneratedClientFamilies.client large contexts builders publicPre publicPost

/-- Every identity is supplied by actual source execution. The unused
novelty conjunct is retained in the premise, exactly as in the original
residual event, while no release means the base transcript is empty. -/
theorem cell (secrets : ProbComp (Fin 113 → Item))
    (occurs : GeneratedSourceEvents.idleCell large level pub pubFits fits contexts builders publicPre scheduleBound publicPost
      coins raw index background answers) :
    BaseClassifierOffered.Accepted enough secrets background.1.2.2
      (GeneratedBaseSampling.observed large level pub fits
        (fun setup terminal => GeneratedBaseBounds.idleProgram large level pub fits pubFits nonces coins raw index
          clients (GeneratedIdealSetup.roots setup) terminal) background answers) := by
  have guarded := (GeneratedSourceExecution.guard_iff enough background.1.2.1 background.1.2.2 background.1.1.cells background.1.1.noise).mpr occurs.1
  have checked := occurs.2.1
  have result := IdleGeneratedAcceptance.accepted large level pub pubFits fits contexts components publicPre nonces
    (fun pool prior => publicPost pool prior none) coins raw index background.1.2.1 background.2.1 background.1.2.2 background.1.1
    background.2.2 answers secrets guarded checked.2 checked.1
  have sameFamily : IdleGeneratedProgram.family enough (55 + level.val) pub fits contexts components publicPre nonces
      (fun pool prior => publicPost pool prior none)
      (fun pool (_ : SourceExecution.Prior bound Before) => RawWitnessAdapter.output pool coins
        (fun value => RawAcceptedPrefix.Candidate.mk (raw value) (index value)))
      (fun terminal pool (_ : SourceExecution.Prior bound Before) =>
        CheckedIdleTrees.suffix large (55 + level.val) pub pubFits coins raw index terminal pool)
      background.1.2.2 =
      (fun publicKey => CheckedIdleTrees.instrumented large (55 + level.val) pub pubFits fits nonces coins raw index
        background.1.2.2 publicKey (clients publicKey)) := by
    funext publicKey
    rfl
  rw [sameFamily] at result
  simpa only [GeneratedBaseSampling.observed, GeneratedBaseBounds.idleProgram,
    GeneratedIdealSetup.roots, SourceExecution.compileTyped] using result

end PQSBImprove.Security.SourceIdleBase
