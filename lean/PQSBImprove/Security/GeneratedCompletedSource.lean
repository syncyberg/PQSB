/- Apply the fresh-release source comparison to the actual generated
physical client with its verifier/completion inside the post phase. Setup
costs 113 prequeries, the component preread costs four, and verification
adds 80068 postqueries once. Events see only the resulting source view;
unobserved rejected scan replies are not made into event parameters.
This is an event comparison, not a negligible bound on bare acceptance:
legitimate released-target spending remains a separate later outcome. -/
import PQSBImprove.Security.GeneratedPhysicalCompletion

namespace PQSBImprove.Security.GeneratedCompletedSource
open OracleComp OracleSpec Selection Segwit Transaction Sighash CanonicalFields
open TypedHashChain ByteDoubleHash LazyDoubleHash GeneratedSourceExecution Generator
open scoped ENNReal

noncomputable local instance : DecidableEq Fields := Classical.decEq Fields

variable {bound count : Nat} {Before After : Type}
    (large : 4000000 ≤ bound) (secrets : ProbComp (Fin 113 → Item)) (level : SourceSimulation.Level)
    (pub : Bytes) (pubFits : pub.length ≤ 75)
    (fits : ∀ pool, blockBound pool (55 + level.val) pub ≤ bound)
    (contexts : Before → Context) (builders : ∀ before, Builder (contexts before))
    (publicPre : Bytecode.CommitmentPool → OracleComp (SharedBaseQueries.RawSpec bound) Before)
    (scheduleBound : count ≤ NonceSchedule.count)
    (publicPost : Bytecode.CommitmentPool → SourceExecution.Prior bound Before →
      SourceExecution.Release count GeneralPayload.Payload → OracleComp (SharedBaseQueries.RawSpec bound) After)
    (coins : UtxoSet) (raw : After → Bytes) (index : After → Nat)
    (alpha : Outside32 bound → Middle) (terminal : Input bound → Terminal) (setup : GuardedSigning.Setup)

def pre := GeneratedSourcePrephase.generated (Nat.le_trans (by decide : 60 ≤ 4000000) large) setup.cells setup.noise terminal publicPre

def post (prior : SourceExecution.Prior bound Before) (released : SourceExecution.Release count GeneralPayload.Payload) :=
  GeneratedPhysicalCompletion.checkedPost large level pub pubFits publicPost coins raw index terminal
    (pool (by omega) alpha terminal setup.cells setup.noise)
    (GeneratedSourcePrephase.publicPrior 113 prior) released

theorem post_eq : post large level pub pubFits publicPost coins raw index alpha terminal setup =
    fun prior released => GeneratedPhysicalCompletion.checkedPost large level pub pubFits publicPost coins raw index terminal
      (pool (by omega) alpha terminal setup.cells setup.noise)
      (GeneratedSourcePrephase.publicPrior 113 prior) released := rfl

abbrev View (bound count : Nat) (Before After : Type) (raw : After → Bytes) (index : After → Nat) (coins : UtxoSet) :=
  SourceExecution.View bound count Before (SourcePostCompletion.Checked bound After raw index coins) GeneralPayload.Payload

variable (beta : Middle → Middle)
    (outside : CanonicalBlocks.Other bound (pool (by omega) alpha terminal setup.cells setup.noise)
      (55 + level.val) pub (fits _) → Curve.DigestSampling.Word)

noncomputable def observed (answers : AdaptiveBlocks.Answers Fields) :=
  PrefixCounting.observation alpha beta
    (PrefixCounting.flat bound (pool (by omega) alpha terminal setup.cells setup.noise) (55 + level.val) pub (fits _) outside answers)
    (compile bound (by omega)
      (GeneratedPhysicalCompletion.completed large level pub pubFits fits contexts
        (components (by omega) contexts builders) publicPre (DeterministicSchedule.productionSchedule scheduleBound)
        publicPost coins raw index alpha terminal setup)) (empty _ _)

noncomputable def view (answers : AdaptiveBlocks.Answers Fields) : View bound count Before After raw index coins :=
  physical (by omega) secrets level alpha terminal setup.cells setup.noise pub (fits _) contexts builders
    (pre large publicPre terminal setup) scheduleBound
    (post large level pub pubFits publicPost coins raw index alpha terminal setup) beta outside answers

attribute [local irreducible] PrefixCounting.observation SourceExecution.compileTyped
  GeneratedSourcePrephase.generated GeneratedPhysicalCompletion.completed
  SourceExecution.beforePhase SourceExecution.scanPhase SourceExecution.postPhase

theorem absorbed_eq :
    GeneratedPhysicalExecution.absorbed (by omega) secrets level pub fits contexts
      (components (by omega) contexts builders) publicPre (DeterministicSchedule.productionSchedule scheduleBound)
      (GeneratedPhysicalCompletion.checkedPost large level pub pubFits publicPost coins raw index terminal)
      alpha terminal setup =
    SourceExecution.client (by omega) (pool (by omega) alpha terminal setup.cells setup.noise)
      (55 + level.val) pub (fits _) contexts (components (by omega) contexts builders)
      (pre large publicPre terminal setup) (attempt (by omega) secrets level alpha terminal setup.cells setup.noise)
      (DeterministicSchedule.productionSchedule scheduleBound)
      (post large level pub pubFits publicPost coins raw index alpha terminal setup) := by
  simp only [GeneratedPhysicalExecution.absorbed, pre, post_eq]

noncomputable def sourceObservation (answers : AdaptiveBlocks.Answers Fields) :=
  PrefixCounting.observation alpha beta
    (PrefixCounting.flat bound (pool (by omega) alpha terminal setup.cells setup.noise) (55 + level.val) pub (fits _) outside answers)
    (SourceExecution.compileTyped (by omega) terminal (SourceExecution.client (by omega)
      (pool (by omega) alpha terminal setup.cells setup.noise) (55 + level.val) pub (fits _) contexts
      (components (by omega) contexts builders) (pre large publicPre terminal setup)
      (attempt (by omega) secrets level alpha terminal setup.cells setup.noise)
      (DeterministicSchedule.productionSchedule scheduleBound)
      (post large level pub pubFits publicPost coins raw index alpha terminal setup))) (empty _ _)

theorem observed_eq (answers : AdaptiveBlocks.Answers Fields) :
    observed large level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index
      alpha terminal setup beta outside answers =
      let result := sourceObservation large secrets level pub pubFits fits contexts builders publicPre scheduleBound publicPost
        coins raw index alpha terminal setup beta outside answers
      ((GeneratedPhysicalCompletion.pack coins raw index (List.ofFn (GeneratedPool.tags (by omega) setup.cells setup.noise alpha))
        (GeneratedSourcePrephase.publicPrior 113 result.1.1.1, result.1.1.2), result.1.2), result.2) := by
  have same := GeneratedPhysicalCompletion.absorbed_observation large level pub pubFits fits contexts
    (components (by omega) contexts builders) publicPre (DeterministicSchedule.productionSchedule scheduleBound)
    publicPost coins raw index secrets alpha beta
    (PrefixCounting.flat bound (pool (by omega) alpha terminal setup.cells setup.noise) (55 + level.val) pub (fits _) outside answers)
    terminal setup (empty _ _) (DeferredPrivateTables.consistent_empty _ _ _)
  rw [GeneratedPhysicalCompletion.typed_map, GeneratedPhysicalCompletion.map_observation] at same
  rw [absorbed_eq large secrets level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index alpha terminal setup] at same
  exact same

private theorem mapped_flag {A B Log State : Type} (left : (B × Log) × State)
    (right : (A × Log) × State) (mapResult : A → B)
    (same : left = ((mapResult right.1.1, right.1.2), right.2)) (flag : State → Bool) :
    flag left.2 = flag right.2 := congrArg (fun result => flag result.2) same

/-- This is the actual completed physical cache flag, not a replacement
goodness hypothesis supplied for the source game. -/
theorem good_eq (answers : AdaptiveBlocks.Answers Fields) :
    (observed large level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index
      alpha terminal setup beta outside answers).2.failed = false ↔
      Good (by omega) secrets level alpha terminal setup.cells setup.noise pub (fits _) contexts builders
        (pre large publicPre terminal setup) scheduleBound
        (post large level pub pubFits publicPost coins raw index alpha terminal setup) beta outside answers := by
  have cacheEq := mapped_flag
    (observed large level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index alpha terminal setup beta outside answers)
    (sourceObservation large secrets level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index alpha terminal setup beta outside answers)
    (fun result => GeneratedPhysicalCompletion.pack coins raw index
      (List.ofFn (GeneratedPool.tags (by omega) setup.cells setup.noise alpha))
      (GeneratedSourcePrephase.publicPrior 113 result.1, result.2))
    (observed_eq large secrets level pub pubFits fits contexts builders publicPre scheduleBound
      publicPost coins raw index alpha terminal setup beta outside answers)
    (fun cache : Cache (Outside32 bound) Middle => cache.failed)
  simpa only [sourceObservation, Good] using (congrArg (fun flag => flag = false) cacheEq).to_iff

/-- The verifier Boolean inside the carried post result is the actual
Boolean of the completed original physical program. -/
theorem accepted_eq (answers : AdaptiveBlocks.Answers Fields) :
    (observed large level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index
      alpha terminal setup beta outside answers).1.1.2.1 =
      (view large secrets level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index
        alpha terminal setup beta outside answers).2.2.1.1.2.1 := by
  rw [observed_eq large secrets level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index
    alpha terminal setup beta outside answers]
  rw [sourceObservation, SourceExecution.client_phases]
  simp only [GeneratedPhysicalCompletion.pack, view, physical, SourceExecution.physicalView]

theorem source_bound (checker : (Fin 113 → Item) → Generator.SigningWordFibers.WordBlock → GeneralPayload.Payload → Bool)
    (distinct : Function.Injective (pool (by omega) alpha terminal setup.cells setup.noise))
    (preQueries postQueries : Nat)
    (preBound : ∀ pool, IsTotalQueryBound (publicPre pool) preQueries)
    (postBound : ∀ pool prior released, IsTotalQueryBound (publicPost pool prior released) postQueries)
    (event : View bound count Before After raw index coins → Prop) :
    Pr{let answers ← $ᵗ (AdaptiveBlocks.Answers Fields)}[
      (observed large level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index
        alpha terminal setup beta outside answers).2.failed = false ∧
      event (view large secrets level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index
        alpha terminal setup beta outside answers)] ≤
      SigningSimulation.factor * prEvent (IndexedOfferedSimulation.offered secrets level checker
        (oracle (by omega) alpha terminal) (key (by omega) alpha terminal setup.cells setup.noise)
        (preStrategy (by omega) level alpha terminal setup.cells setup.noise pub (fits _) contexts builders
          (pre large publicPre terminal setup) beta outside)
        (indices (by omega) level alpha terminal setup.cells setup.noise pub (fits _) contexts scheduleBound outside)
        (postStrategy (by omega) level alpha terminal setup.cells setup.noise pub (fits _) contexts scheduleBound
          (post large level pub pubFits publicPost coins raw index alpha terminal setup) beta outside)
        (fun result => ¬ FreshReleasedLabel.Cached
          (indices (by omega) level alpha terminal setup.cells setup.noise pub (fits _) contexts scheduleBound outside) result ∧
            event (result.1.1, result.2.1, result.2.2.1))) +
      prEvent (WholeSigningSimulation.idle (oracle (by omega) alpha terminal)
        (preStrategy (by omega) level alpha terminal setup.cells setup.noise pub (fits _) contexts builders
          (pre large publicPre terminal setup) beta outside)
        (postStrategy (by omega) level alpha terminal setup.cells setup.noise pub (fits _) contexts scheduleBound
          (post large level pub pubFits publicPost coins raw index alpha terminal setup) beta outside)
        (fun result => event (result.1.1, result.2.1, result.2.2.1))) +
      (3 * ((113 + preQueries + 4 : Nat) : ℝ≥0∞) + (postQueries + 80068 : Nat)) *
        Generator.SigningRate.upperRate (SourceSimulation.lengths level) := by
  simp only [good_eq large secrets level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index
    alpha terminal setup beta outside]
  exact GeneratedFreshExecution.source_bound (by omega) secrets level alpha terminal setup.cells setup.noise checker
    pub (fits _) contexts builders (pre large publicPre terminal setup) scheduleBound
    (post large level pub pubFits publicPost coins raw index alpha terminal setup) beta outside distinct
    (113 + preQueries) (postQueries + 80068)
    (GeneratedSourcePrephase.generated_bound (by omega) setup.cells setup.noise terminal publicPre preQueries preBound)
    (fun prior released => GeneratedPhysicalCompletion.checkedPost_bound large level pub pubFits publicPost coins raw index terminal
      postQueries postBound _ _ _) event

end PQSBImprove.Security.GeneratedCompletedSource
