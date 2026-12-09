/- Original accepted, good and causally safe physical executions yield a
pure source-visible event. The original hidden scan log is consumed only
in this implication. The event retains actual acceptance, reconstructible
goodness, visible collision safety and prediction-or-window decomposition. -/
import PQSBImprove.Security.GeneratedCompletedSource
import PQSBImprove.Security.SourceViewSafety

namespace PQSBImprove.Security.GeneratedCompletedVisible
open OracleComp OracleSpec Selection Segwit Transaction Sighash CanonicalFields
open TypedHashChain ByteDoubleHash LazyDoubleHash GeneratedSourceExecution Generator

theorem mapped_property {A B Log State : Type} (left : (B × Log) × State)
    (right : (A × Log) × State) (mapResult : A → B)
    (same : left = ((mapResult right.1.1, right.1.2), right.2))
    (property : Log → State → Prop) (holds : property left.1.2 left.2) :
    property right.1.2 right.2 := by
  rw [same] at holds
  exact holds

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
    (beta : Middle → Middle)
    (outside : CanonicalBlocks.Other bound (pool (by omega) alpha terminal setup.cells setup.noise)
      (55 + level.val) pub (fits _) → Curve.DigestSampling.Word)

/-- Every input is fixed background data or part of the actual source
view. No rejected scan reply array, beta table or canonical table is read. -/
noncomputable def Event
    (view : GeneratedCompletedSource.View bound count Before After raw index coins) : Prop :=
  view.2.2.1.1.2.1 = true ∧
    SourceViewSafety.Safe (by omega) (pool (by omega) alpha terminal setup.cells setup.noise) (55 + level.val) pub (fits _)
      outside alpha contexts (DeterministicSchedule.productionSchedule scheduleBound) view

attribute [local irreducible] GeneratedCompletedSource.observed GeneratedCompletedSource.view
  GeneratedCompletedSource.sourceObservation PrefixCounting.observation SourceExecution.compileTyped
  SourceExecution.client SourceExecution.physicalView SourceViewSafety.Safe

theorem original_event
    (checker : (Fin 113 → Item) → SigningWordFibers.WordBlock → GeneralPayload.Payload → Bool)
    (distinct : Function.Injective (pool (by omega) alpha terminal setup.cells setup.noise))
    (answers : AdaptiveBlocks.Answers Fields)
    (accepted : (GeneratedCompletedSource.observed large level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index
      alpha terminal setup beta outside answers).1.1.2.1 = true)
    (good : (GeneratedCompletedSource.observed large level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index
      alpha terminal setup beta outside answers).2.failed = false)
    (safe : ¬ CausalBadBound.Bad (CausalByteHistory.unlabel (by omega : 32 ≤ bound)
      (GeneratedCompletedSource.observed large level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index
        alpha terminal setup beta outside answers).1.2)) :
    Event large level pub fits contexts scheduleBound coins raw index alpha terminal setup outside
      (GeneratedCompletedSource.view large secrets level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index
        alpha terminal setup beta outside answers) := by
  constructor
  · exact (GeneratedCompletedSource.accepted_eq large secrets level pub pubFits fits contexts builders publicPre scheduleBound
      publicPost coins raw index alpha terminal setup beta outside answers).symm.trans accepted
  · have facts := mapped_property
      (GeneratedCompletedSource.observed large level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index
        alpha terminal setup beta outside answers)
      (GeneratedCompletedSource.sourceObservation large secrets level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index
        alpha terminal setup beta outside answers)
      (fun result => GeneratedPhysicalCompletion.pack coins raw index
        (List.ofFn (GeneratedPool.tags (by omega) setup.cells setup.noise alpha))
        (GeneratedSourcePrephase.publicPrior 113 result.1, result.2))
      (GeneratedCompletedSource.observed_eq large secrets level pub pubFits fits contexts builders publicPre scheduleBound
        publicPost coins raw index alpha terminal setup beta outside answers)
      (fun log cache => cache.failed = false ∧ ¬ CausalBadBound.Bad (CausalByteHistory.unlabel (by omega : 32 ≤ bound) log))
      ⟨good, safe⟩
    unfold GeneratedCompletedSource.sourceObservation at facts
    unfold GeneratedCompletedSource.view GeneratedSourceExecution.physical
    exact SourceViewSafety.physical_safe (by omega) (pool (by omega) alpha terminal setup.cells setup.noise)
      (55 + level.val) pub (fits _) outside alpha contexts (DeterministicSchedule.productionSchedule scheduleBound)
      (components (by omega) contexts builders) (GeneratedCompletedSource.pre large publicPre terminal setup)
      (attempt (by omega) secrets level alpha terminal setup.cells setup.noise)
      (GeneratedCompletedSource.post large level pub pubFits publicPost coins raw index alpha terminal setup)
      beta terminal answers (SourceSimulation.construction secrets level checker) (oracle (by omega) alpha terminal)
      (key (by omega) alpha terminal setup.cells setup.noise)
      (attempt_eq_search (by omega) secrets level alpha terminal setup.cells setup.noise checker distinct)
      (DeterministicSchedule.productionSchedule_injective scheduleBound) facts.1 facts.2

end PQSBImprove.Security.GeneratedCompletedVisible
