/- Normalize the exact remaining masses of the original fresh-spend
reduction into their executed phase views. No event is weakened, no source
draw is resampled, and the idle experiment remains unweighted. -/
import PQSBImprove.Security.GeneratedFreshReduction
import PQSBImprove.Security.GeneratedClientFamilies
import PQSBImprove.Security.OfferedRestoredExecution

noncomputable section
namespace PQSBImprove.Security.GeneratedSourceEvents
open OracleComp OracleSpec Selection Segwit Transaction Sighash CanonicalFields
open TypedHashChain ByteDoubleHash ByteOracleDomains Generator SigningWordFibers
open FirstSuccess Introspection.Script
open scoped ENNReal

local instance : DecidableEq Fields := Classical.decEq Fields

variable {bound count : Nat} {Before After : Type}
    (large : 4000000 ≤ bound) (secrets : ProbComp (Fin 113 → Item)) (level : SourceSimulation.Level)
    (pub : Bytes) (pubFits : pub.length ≤ 75)
    (fits : ∀ pool, blockBound pool (55 + level.val) pub ≤ bound)
    (contexts : Before → Context) (builders : ∀ before, GeneratedSourceExecution.Builder (contexts before))
    (publicPre : Bytecode.CommitmentPool → OracleComp (SharedBaseQueries.RawSpec bound) Before)
    (scheduleBound : count ≤ NonceSchedule.count)
    (publicPost : Bytecode.CommitmentPool → SourceExecution.Prior bound Before →
      SourceExecution.Release count GeneralPayload.Payload → OracleComp (SharedBaseQueries.RawSpec bound) After)
    (coins : UtxoSet) (raw : After → Bytes) (index : After → Nat)
    (background : GeneratedSourceAverage.Background large level pub fits)

local notation "enough" => (Nat.le_trans (by decide : 520 ≤ 4000000) large)
local notation "pool" => GeneratedSourceExecution.pool enough (Prod.fst (Prod.snd (Sigma.fst background))) (Prod.snd (Prod.snd (Sigma.fst background))) (GuardedSigning.Setup.cells (Prod.fst (Sigma.fst background))) (GuardedSigning.Setup.noise (Prod.fst (Sigma.fst background)))
local notation "components" => GeneratedSourceExecution.components enough contexts builders
local notation "pre" => GeneratedCompletedSource.pre large publicPre (Prod.snd (Prod.snd (Sigma.fst background))) (Prod.fst (Sigma.fst background))
local notation "post" => GeneratedCompletedSource.post large level pub pubFits publicPost coins raw index (Prod.fst (Prod.snd (Sigma.fst background))) (Prod.snd (Prod.snd (Sigma.fst background))) (Prod.fst (Sigma.fst background))
local notation "nonces" => DeterministicSchedule.productionSchedule scheduleBound
local notation "oracle" => GeneratedSourceExecution.oracle enough (Prod.fst (Prod.snd (Sigma.fst background))) (Prod.snd (Prod.snd (Sigma.fst background)))
local notation "key" => GeneratedSourceExecution.key enough (Prod.fst (Prod.snd (Sigma.fst background))) (Prod.snd (Prod.snd (Sigma.fst background))) (GuardedSigning.Setup.cells (Prod.fst (Sigma.fst background))) (GuardedSigning.Setup.noise (Prod.fst (Sigma.fst background)))
local notation "preStrategy" => SourceSigningPrephase.preStrategy enough pool (55 + level.val) pub (fits _) (Prod.fst (Prod.snd (Sigma.fst background))) (Prod.fst (Sigma.snd background)) (Prod.snd (Sigma.snd background)) (Prod.snd (Prod.snd (Sigma.fst background))) contexts components pre
local notation "indices" => SourceSigningPrephase.indices enough pool (55 + level.val) pub (fits _) (Prod.snd (Sigma.snd background)) contexts nonces
local notation "postStrategy" => SourceExecution.postStrategy enough pool (55 + level.val) pub (fits _) contexts nonces post (Prod.fst (Prod.snd (Sigma.fst background))) (Prod.fst (Sigma.snd background)) (Prod.snd (Sigma.snd background)) (Prod.snd (Prod.snd (Sigma.fst background)))

def offeredView (answers : AdaptiveBlocks.Answers Fields) (released : Fin count × GeneralPayload.Payload × WordBlock) :=
  OfferedRestoredExecution.view enough pool (55 + level.val) pub (fits _) background.1.2.1 background.2.1 background.2.2
    background.1.2.2 contexts components pre nonces post oracle answers released.1 released.2.1 released.2.2

def idleView (answers : AdaptiveBlocks.Answers Fields) :=
  IdlePhaseAlignment.view enough pool (55 + level.val) pub (fits _) background.1.2.1 background.2.1 background.2.2
    background.1.2.2 contexts components pre nonces post oracle answers

def uncached (answers : AdaptiveBlocks.Answers Fields) (released : Fin count × GeneralPayload.Payload × WordBlock) : Prop :=
  ¬ FreshReleasedLabel.Cached indices
    (IndexedOfferedSimulation.afterRelease oracle preStrategy indices postStrategy answers released)

def offeredCell (checker : (Fin 113 → Item) → WordBlock → GeneralPayload.Payload → Bool)
    (choice : Option (Fin count × FixedScheduleSimulation.RequestTree)) (answers : AdaptiveBlocks.Answers Fields) : Prop :=
  GeneratedSetupCharge.Good enough background.1 ∧
    Picked (fun released =>
      uncached large level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index background answers released ∧
      GeneratedFreshReduction.event large level pub fits contexts scheduleBound coins raw index background
        (offeredView large level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index background answers released))
      (GeometricRequests.execute ((SourceSimulation.construction secrets level checker).simOut oracle key) choice)

def idleCell (answers : AdaptiveBlocks.Answers Fields) : Prop :=
  GeneratedSetupCharge.Good enough background.1 ∧
    GeneratedFreshReduction.event large level pub fits contexts scheduleBound coins raw index background
      (idleView large level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index background answers)

/-- The left side is literally the mass remaining in original_bound. -/
theorem offered_mass (checker : (Fin 113 → Item) → WordBlock → GeneralPayload.Payload → Bool)
    (setups : ProbComp GuardedSigning.Setup) :
    GeneratedFreshReduction.offeredMass large secrets level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index checker setups =
    Pr{let background ← GeneratedSourceAverage.backgrounds (count := count) large level pub fits setups
       let choice ← FixedScheduleSimulation.simulator level (List.ofFn (id : Fin count → Fin count))
         (GeneratedSourceExecution.key enough background.1.2.1 background.1.2.2 background.1.1.cells background.1.1.noise).2
       let answers ← $ᵗ (AdaptiveBlocks.Answers Fields)}[
      offeredCell large secrets level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index background checker choice answers] := by
  simp only [GeneratedFreshReduction.offeredMass, GeneratedSourceAverage.offered, IndexedOfferedSimulation.offered,
    prEvent_norm]
  rfl

/-- This equality introduces no original-exhaustion probability factor. -/
theorem idle_mass (setups : ProbComp GuardedSigning.Setup) :
    GeneratedFreshReduction.idleMass large level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index setups =
    Pr{let background ← GeneratedSourceAverage.backgrounds (count := count) large level pub fits setups
       let answers ← $ᵗ (AdaptiveBlocks.Answers Fields)}[
      idleCell large level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index background answers] := by
  simp only [GeneratedFreshReduction.idleMass, GeneratedSourceAverage.idle, WholeSigningSimulation.idle,
    prEvent_norm]
  rfl

end PQSBImprove.Security.GeneratedSourceEvents
