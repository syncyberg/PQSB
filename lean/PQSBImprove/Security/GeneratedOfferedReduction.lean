/- The literal original offered mass is reduced to its guarded public
base event and the proved curve/window charge. Averaging retains the
original setup/background sampler and the exact independent offered draw;
no good-event conditioning, new source implication or numerical base
security premise is introduced here. -/
import PQSBImprove.Security.GeneratedSourceEvents
import PQSBImprove.Security.GeneratedOfferedProbability

noncomputable section
namespace PQSBImprove.Security.GeneratedOfferedReduction
open OracleComp OracleSpec Selection Segwit Transaction Sighash CanonicalFields
open TypedHashChain ByteDoubleHash ByteOracleDomains Generator SigningWordFibers
open FirstSuccess Introspection.Malleable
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

/-- The same public post sees only its own prior log. The actual generated
loader remains inside the adaptive prephase and the complete execution. -/
def postAt (prior : SourceExecution.Prior bound Before) (released : SourceExecution.Release count GeneralPayload.Payload) :=
  publicPost pool (GeneratedSourcePrephase.publicPrior 113 prior) released

local notation "publicAfter" => postAt large level pub fits publicPost background

/-- The actual source event, including its original full guard. -/
def qualified (selected : Fin count) (payload : GeneralPayload.Payload) (words : WordBlock)
    (answers : AdaptiveBlocks.Answers Fields) : Prop :=
  GeneratedOfferedProbability.Qualified large level pool pub pubFits background.1.1.cells background.1.1.noise
    background.1.2.1 background.2.1 background.1.2.2 (fits _) background.2.2 contexts builders pre nonces publicAfter
    coins raw index answers selected payload words

/-- Preserve every qualifier beside the phase-local public base win. -/
def baseEvent (selected : Fin count) (payload : GeneralPayload.Payload) (words : WordBlock)
    (answers : AdaptiveBlocks.Answers Fields) : Prop :=
  GeneratedOfferedProbability.BaseEvent large level pool pub pubFits background.1.1.cells background.1.1.noise
    background.1.2.1 background.2.1 background.1.2.2 (fits _) background.2.2 contexts builders pre nonces publicAfter
    coins raw index answers selected payload words secrets

variable (checker : (Fin 113 → Item) → WordBlock → GeneralPayload.Payload → Bool)

def qualifiedExperiment : ProbComp Prop :=
  GeneratedOfferedProbability.experiment level secrets checker
    (HonestOracleLocality.view enough background.1.2.1 (GeneratedRecovered.terminalBytes background.1.2.2)) key
    (qualified large level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index background)

def baseExperiment : ProbComp Prop :=
  GeneratedOfferedProbability.experiment level secrets checker
    (HonestOracleLocality.view enough background.1.2.1 (GeneratedRecovered.terminalBytes background.1.2.2)) key
    (baseEvent large secrets level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index background)

/-- The source comparison's event is literally the qualified event after
executing the same partial offer. Goodness is only moved inside Picked,
with absent and aborted offers still contributing zero. -/
theorem cell_iff (choice : Option (Fin count × FixedScheduleSimulation.RequestTree))
    (answers : AdaptiveBlocks.Answers Fields) :
    GeneratedSourceEvents.offeredCell large secrets level pub pubFits fits contexts builders publicPre scheduleBound publicPost
      coins raw index background checker choice answers ↔
    Picked (fun released => qualified large level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index
      background released.1 released.2.1 released.2.2 answers)
      (GeometricRequests.execute ((SourceSimulation.construction secrets level checker).simOut oracle key) choice) := by
  unfold GeneratedSourceEvents.offeredCell
  cases executed : GeometricRequests.execute ((SourceSimulation.construction secrets level checker).simOut oracle key) choice with
  | none => simp only [Picked, and_false]
  | some released =>
      rcases released with ⟨selected, payload, words⟩
      simp only [Picked]
      unfold qualified GeneratedOfferedProbability.Qualified
      have guarded : GeneratedSetupCharge.Good enough background.1 ↔ GuardedSigning.Guard oracle key :=
        (GeneratedSourceExecution.guard_iff enough background.1.2.1 background.1.2.2 background.1.1.cells background.1.1.noise).symm
      rw [guarded]
      rfl

/-- Actual generated queries and the already appended completion determine
the same per-background bound; there is no input probability hypothesis. -/
theorem background_bound (preQueries postQueries : Nat)
    (preBound : ∀ commitments, IsTotalQueryBound (publicPre commitments) preQueries)
    (postBound : ∀ commitments prior released, IsTotalQueryBound (publicPost commitments prior released) postQueries) :
    prEvent (qualifiedExperiment large secrets level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index background checker) ≤
    prEvent (baseExperiment large secrets level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index background checker) +
      OfferedRetainedAverage.charge bound level count (113 + preQueries) postQueries := by
  exact GeneratedOfferedProbability.generated_bound large level pool pub pubFits background.1.1.cells background.1.1.noise
    background.1.2.1 background.2.1 background.1.2.2 (fits _) background.2.2 contexts builders pre nonces publicAfter
    coins raw index rfl publicPre rfl secrets checker preQueries postQueries preBound (fun prior released => postBound _ _ _)

/-- The residual mass stays in the same original setup/background sampler.
Its base event retains actual visible goodness, novelty and cache exclusion. -/
def baseMass (setups : ProbComp GuardedSigning.Setup) : ℝ≥0∞ :=
  prEvent (GeneratedSourceAverage.backgrounds (count := count) large level pub fits setups >>=
    fun background => baseExperiment large secrets level pub pubFits fits contexts builders publicPre scheduleBound publicPost
      coins raw index background checker)

/-- Exact event normalization, including the original caller projection
and selected released context. No event is enlarged in this equality. -/
theorem offered_mass (setups : ProbComp GuardedSigning.Setup) :
    GeneratedFreshReduction.offeredMass large secrets level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index checker setups =
    prEvent (GeneratedSourceAverage.backgrounds (count := count) large level pub fits setups >>=
      fun background => qualifiedExperiment large secrets level pub pubFits fits contexts builders publicPre scheduleBound publicPost
        coins raw index background checker) := by
  rw [GeneratedSourceEvents.offered_mass]
  simp only [qualifiedExperiment, GeneratedOfferedProbability.experiment, prEvent_norm]
  apply congrArg prEvent
  apply bind_congr
  intro background
  apply bind_congr
  intro choice
  apply congrArg (fun event : AdaptiveBlocks.Answers Fields → Prop => event <$> ($ᵗ (AdaptiveBlocks.Answers Fields)))
  funext answers
  exact propext (cell_iff large secrets level pub pubFits fits contexts builders publicPre scheduleBound publicPost
    coins raw index background checker choice answers)

/-- Literal original offeredMass, not a replacement experiment, is bounded
by the guarded base residual and one curve/window charge. -/
theorem offered_bound (setups : ProbComp GuardedSigning.Setup) (preQueries postQueries : Nat)
    (preBound : ∀ commitments, IsTotalQueryBound (publicPre commitments) preQueries)
    (postBound : ∀ commitments prior released, IsTotalQueryBound (publicPost commitments prior released) postQueries) :
    GeneratedFreshReduction.offeredMass large secrets level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index checker setups ≤
      baseMass large secrets level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index checker setups +
      OfferedRetainedAverage.charge bound level count (113 + preQueries) postQueries := by
  rw [offered_mass large secrets level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index checker setups]
  have estimate := prEvent_bind_le_sum_add_of_support (ι := Unit)
    (GeneratedSourceAverage.backgrounds (count := count) large level pub fits setups)
    (fun background => qualifiedExperiment large secrets level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index background checker) id
    (fun _ background => baseExperiment large secrets level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index background checker)
    (OfferedRetainedAverage.charge bound level count (113 + preQueries) postQueries)
    (fun background _ => by
      simpa only [Fintype.sum_unique, id_eq, id_map] using background_bound large secrets level pub pubFits fits contexts builders publicPre
        scheduleBound publicPost coins raw index background checker preQueries postQueries preBound postBound)
  simpa only [Fintype.sum_unique, id_eq, id_map, baseMass] using estimate

end PQSBImprove.Security.GeneratedOfferedReduction
