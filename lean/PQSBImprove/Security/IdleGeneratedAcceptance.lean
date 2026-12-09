/- A visible accepted no-release source view implies the actual public
idle base event. Actual generated root-cache retention discharges the
recovered pool and public key; the public interpreter retains the exact
whole output and cache. No exhaustion probability is assumed. -/
import PQSBImprove.Security.IdleProgramAlignment
import PQSBImprove.Security.RecoveredOfferedRequests

noncomputable section
namespace PQSBImprove.Security.IdleGeneratedAcceptance
open OracleComp OracleSpec Selection Segwit Transaction Sighash CanonicalFields
open TypedHashChain ByteOracleDomains ByteDoubleHash LazyDoubleHash DeferredPrivateTables
open Generator SigningWordFibers Introspection.Malleable WitnessBaseReduction

private theorem tagged_accepted {bound : Nat} (enough : 520 ≤ bound)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (terminal : Input bound → Terminal) (secrets : ProbComp (Fin 113 → Item)) (key : ByteChainSecurity.Key)
    (program : OracleComp (SharedBaseQueries.RawSpec bound) HonestRequestGame.Result)
    (client : PublicOfferedWitness.PairProgram bound)
    (same : PrefixCounting.observation alpha beta flat (SourceExecution.compileTyped enough terminal program) (empty _ _) =
      PrefixCounting.observation alpha beta flat (SourceExecution.compileTyped enough terminal
        ((fun pair => (key, some (pair.1, pair.2, (Requests.empty : Transcript)))) <$> client)) (empty _ _))
    (good : (PrefixCounting.observation alpha beta flat (SourceExecution.compileTyped enough terminal client) (empty _ _)).2.failed = false)
    (wins : let result := PrefixCounting.observation alpha beta flat (SourceExecution.compileTyped enough terminal client) (empty _ _)
      BaseClassifier.accepted enough secrets (liftFull (CompletionExecution.byteSource (by omega) result.2, terminal))
        (key, some (result.1.1.1, result.1.1.2, Requests.empty))) :
    BaseClassifierOffered.Accepted enough secrets terminal
      (GeneratedSourceComparison.rawObservation (by omega : 32 ≤ bound)
        (PrefixCounting.observation alpha beta flat (SourceExecution.compileTyped enough terminal program) (empty _ _))) := by
  rw [same]
  have compiled : SourceExecution.compileTyped enough terminal
      ((fun pair => (key, some (pair.1, pair.2, (Requests.empty : Transcript)))) <$> client) =
      (fun pair => (key, some (pair.1, pair.2, (Requests.empty : Transcript)))) <$>
        SourceExecution.compileTyped enough terminal client := by
    simp only [SourceExecution.compileTyped, OracleScript.compile, ByteDoubleHash.compile, simulateQ_map]
  rw [compiled, GeneratedPhysicalCompletion.map_observation]
  exact ⟨wins, good⟩

variable {bound count : Nat} {Before Value : Type}
    (large : 4000000 ≤ bound) (level : SourceSimulation.Level) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (fits : ∀ pool, blockBound pool (55 + level.val) pub ≤ bound) (contexts : Before → Context)
    (components : ∀ before, FullChallengeProgram.ComponentFits bound (contexts before))
    (publicPre : Bytecode.CommitmentPool → OracleComp (SharedBaseQueries.RawSpec bound) Before)
    (nonces : Fin count → SourceByteBounds.Nonce)
    (publicPost : Bytecode.CommitmentPool → SourceExecution.Prior bound Before → OracleComp (SharedBaseQueries.RawSpec bound) Value)
    (coins : UtxoSet) (raw : Value → Bytes) (index : Value → Nat)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle)
    (terminal : Input bound → Terminal) (setup : GuardedSigning.Setup)

local notation "enough" => (Nat.le_trans (by decide : 520 ≤ 4000000) large)
local notation "first" => (55 + level.val)
local notation "pool" => GeneratedSourceExecution.pool enough alpha terminal setup.cells setup.noise
local notation "roots" => HonestOracleLocality.roots setup.cells setup.noise
local notation "key" => HonestOracleLocality.key enough alpha (GeneratedRecovered.terminalBytes terminal) setup.cells setup.noise
local notation "oracle" => liftTable (HonestOracleLocality.view enough alpha (GeneratedRecovered.terminalBytes terminal))
local notation "pre" => GeneratedSourcePrephase.generated (Nat.le_trans (by decide : 60 ≤ 4000000) large) setup.cells setup.noise terminal publicPre
local notation "post" => (fun prior (_ : SourceExecution.Release count GeneralPayload.Payload) =>
  publicPost pool (GeneratedSourcePrephase.publicPrior 113 prior))
local notation "checkedPost" => (fun prior release => SourcePostCompletion.checked large terminal pool first pub pubFits coins raw index (post prior release))

variable (outside : CanonicalBlocks.Other bound
    (GeneratedSourceExecution.pool (Nat.le_trans (by decide : 520 ≤ 4000000) large) alpha terminal setup.cells setup.noise)
    (55 + level.val) pub (fits _) → Curve.DigestSampling.Word)
    (answers : AdaptiveBlocks.Answers Fields)
local notation "flat" => PrefixCounting.flat bound pool first pub (fits pool) outside answers
local notation "visible" => IdlePhaseAlignment.view enough pool first pub (fits pool) alpha beta outside terminal contexts components pre nonces checkedPost oracle answers
local notation "after" => IdlePhaseAlignment.actual enough pool first pub (fits pool) alpha beta outside terminal contexts components pre nonces checkedPost answers
local notation "original" => IdlePhysicalExecution.physical enough pool first pub (fits pool) contexts components pre nonces post
local notation "whole" => SourceExecution.compileTyped enough terminal
  (SourcePostCompletion.checked large terminal pool first pub pubFits coins
    (raw ∘ (Prod.snd : SourceExecution.Prior bound Before × Value → Value)) (index ∘ Prod.snd) original)
local notation "actual" => PrefixCounting.observation alpha beta flat whole (empty _ _)
local notation "project" => (fun (selectedPool : Bytecode.CommitmentPool) (_ : SourceExecution.Prior bound Before) =>
  RawWitnessAdapter.output selectedPool coins (fun value => RawAcceptedPrefix.Candidate.mk (raw value) (index value)))
local notation "suffix" => (fun (selectedTerminal : Input bound → Terminal) (selectedPool : Bytecode.CommitmentPool)
  (_ : SourceExecution.Prior bound Before) => CheckedIdleTrees.suffix large first pub pubFits coins raw index selectedTerminal selectedPool)
local notation "family" => IdleGeneratedProgram.family enough first pub fits contexts components publicPre nonces publicPost project suffix terminal
local notation "program" => HonestRequestGame.program enough terminal roots family Requests.empty

attribute [local irreducible] PrefixCounting.observation SourceExecution.compileTyped
  GeneratedSourcePrephase.generated IdlePhysicalExecution.physical

/-- The only setup restriction is the actual generated commitment guard.
All source/pool/cache identities are derived from the executed prefix. -/
theorem accepted (secrets : ProbComp (Fin 113 → Item)) (guarded : GuardedSigning.Guard oracle key)
    (safe : SourceViewSafety.Safe enough pool first pub (fits pool) outside alpha contexts nonces visible)
    (verified : visible.2.2.1.1.2.1 = true) :
    BaseClassifierOffered.Accepted enough secrets terminal
      (GeneratedSourceComparison.rawObservation (Nat.le_trans (by decide : 32 ≤ 4000000) large)
        (PrefixCounting.observation alpha beta flat (SourceExecution.compileTyped enough terminal program) (empty _ _))) := by
  have phases := IdleSourceBase.phases large pool first pub pubFits (fits pool) alpha beta outside terminal contexts components pre nonces
    post coins raw index oracle answers safe.1
  have afterGood := (IdlePhaseAlignment.good_iff enough pool first pub (fits pool) alpha beta outside terminal contexts components pre nonces
    checkedPost oracle answers).mp safe.1
  have sourceRoots := IdleRecoveredRoots.recovered enough pool first pub (fits pool) setup.cells setup.noise alpha beta outside terminal
    contexts components publicPre pre nonces checkedPost answers rfl afterGood
  have rootsActual : ∀ position, CompletionExecution.byteSource (Nat.le_trans (by decide : 32 ≤ 4000000) large) actual.2
      (GeneratedPool.root (Nat.le_trans (by decide : 60 ≤ 4000000) large) setup.cells setup.noise position).val =
      GeneratedPool.tags (Nat.le_trans (by decide : 60 ≤ 4000000) large) setup.cells setup.noise alpha position := by
    intro position
    exact (congrArg (fun cache => CompletionExecution.byteSource
      (Nat.le_trans (by decide : 32 ≤ 4000000) large) cache
      (GeneratedPool.root (Nat.le_trans (by decide : 60 ≤ 4000000) large) setup.cells setup.noise position).val)
      (congrArg Prod.snd phases)).trans (sourceRoots position)
  have poolEq := (RecoveredOfferedRequests.source_pool enough setup.cells setup.noise alpha
    (CompletionExecution.byteSource (Nat.le_trans (by decide : 32 ≤ 4000000) large) actual.2) terminal rootsActual).symm
  have unique := (GeneratedSourceExecution.guard_iff enough alpha terminal setup.cells setup.noise).mp guarded
  have result := IdleSourceBase.accepted large pool first pub pubFits (fits pool) alpha beta outside terminal contexts components pre nonces
    post coins raw index oracle answers (ReferenceKeys.references setup.cells setup.noise) (OfferedRetainedProbability.first_supported level)
    secrets key safe verified poolEq rfl unique
  have aligned := IdleProgramAlignment.program_observation large first pub pubFits fits contexts components publicPre nonces
    publicPost coins raw index alpha beta flat terminal setup
  exact tagged_accepted enough alpha beta flat terminal secrets key program _ aligned result.2.1 result.2.2

end PQSBImprove.Security.IdleGeneratedAcceptance
