/- The actual caller value carried through raw-oracle accounting is exactly
the caller projected from the completed source view. Transaction novelty
therefore remains an observable condition through source simulation. -/
import PQSBImprove.Security.GeneratedCompletedVisible
import PQSBImprove.Security.GeneratedPhysicalNovelty

namespace PQSBImprove.Security.GeneratedCompletedNovelty
open OracleComp OracleSpec Selection Segwit Transaction Sighash CanonicalFields
open TypedHashChain ByteDoubleHash LazyDoubleHash GeneratedSourceExecution Generator

private theorem mapped_caller {A B Log State Caller : Type}
    (left : (B × Log) × State) (right : (A × Log) × State) (encode : A → B)
    (same : left = ((encode right.1.1, right.1.2), right.2))
    (project : B → Caller) (extract : A → Caller)
    (reduced : ∀ value, project (encode value) = extract value) :
    project left.1.1 = extract right.1.1 :=
  (congrArg (fun result => project result.1.1) same).trans (reduced right.1.1)

private theorem client_value {bound count : Nat} {Before After Payload PublicBefore PublicAfter : Type}
    (enough : 520 ≤ bound) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound) (contexts : Before → Context)
    (components : ∀ before, FullChallengeProgram.ComponentFits bound (contexts before))
    (pre : OracleComp (SharedBaseQueries.RawSpec bound) Before)
    (accept : FixedQueries.AllWords → Option Payload) (nonces : Fin count → SourceByteBounds.Nonce)
    (post : SourceExecution.Prior bound Before → SourceExecution.Release count Payload → OracleComp (SharedBaseQueries.RawSpec bound) After)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
    (terminal : Input bound → Terminal) (answers : AdaptiveBlocks.Answers Fields)
    (mapBefore : SourceExecution.Prior bound Before → PublicBefore) (mapAfter : After → PublicAfter) :
    (fun result => (mapBefore result.1, result.2.1, mapAfter result.2.2)) (PrefixCounting.observation alpha beta (PrefixCounting.flat bound pool first pub fits outside answers)
      (SourceExecution.compileTyped enough terminal
        (SourceExecution.client enough pool first pub fits contexts components pre accept nonces post)) (empty _ _)).1.1 =
      let view := SourceExecution.physicalView enough pool first pub fits contexts components pre accept nonces post
        alpha beta outside terminal answers
      (mapBefore view.1.1, view.2.1, mapAfter view.2.2.1.1) := by
  exact congrArg (fun result => (mapBefore result.1.1.1, result.1.1.2.1, mapAfter result.1.1.2.2)) (SourceExecution.client_phases enough pool first pub fits contexts components pre
    accept nonces post alpha beta outside terminal answers)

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

/-- Drop only the internal setup portion of the typed prelog, exactly as
in the actual public continuation. All caller data are retained. -/
def caller (view : GeneratedCompletedSource.View bound count Before After raw index coins) :
    GeneratedPhysicalAcceptance.Value bound count Before After :=
  (GeneratedSourcePrephase.publicPrior 113 view.1.1, view.2.1, view.2.2.1.1.1)

noncomputable def Event (view : GeneratedCompletedSource.View bound count Before After raw index coins) : Prop :=
  GeneratedCompletedVisible.Event large level pub fits contexts scheduleBound coins raw index alpha terminal setup outside view ∧
    GeneratedPhysicalNovelty.Fresh contexts (DeterministicSchedule.productionSchedule scheduleBound) coins raw index
      (caller coins raw index view)

attribute [local irreducible] GeneratedCompletedSource.observed GeneratedCompletedSource.view
  GeneratedCompletedSource.sourceObservation PrefixCounting.observation SourceExecution.compileTyped
  SourceExecution.client SourceExecution.physicalView GeneratedSourcePrephase.generated

theorem caller_eq (answers : AdaptiveBlocks.Answers Fields) :
    (GeneratedCompletedSource.observed large level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index
      alpha terminal setup beta outside answers).1.1.1.2 =
      caller coins raw index (GeneratedCompletedSource.view large secrets level pub pubFits fits contexts builders publicPre scheduleBound
        publicPost coins raw index alpha terminal setup beta outside answers) := by
  have packed := mapped_caller
    (GeneratedCompletedSource.observed large level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index
      alpha terminal setup beta outside answers)
    (GeneratedCompletedSource.sourceObservation large secrets level pub pubFits fits contexts builders publicPre scheduleBound publicPost
      coins raw index alpha terminal setup beta outside answers)
    (fun result => GeneratedPhysicalCompletion.pack coins raw index
      (List.ofFn (GeneratedPool.tags (by omega) setup.cells setup.noise alpha))
      (GeneratedSourcePrephase.publicPrior 113 result.1, result.2))
    (GeneratedCompletedSource.observed_eq large secrets level pub pubFits fits contexts builders publicPre scheduleBound
      publicPost coins raw index alpha terminal setup beta outside answers)
    (fun result => result.1.2)
    (fun result => (GeneratedSourcePrephase.publicPrior 113 result.1, result.2.1, result.2.2.1))
    (fun _ => rfl)
  have phases := client_value (by omega : 520 ≤ bound) (pool (by omega) alpha terminal setup.cells setup.noise)
    (55 + level.val) pub (fits _) contexts (components (by omega) contexts builders)
    (GeneratedCompletedSource.pre large publicPre terminal setup)
    (attempt (by omega) secrets level alpha terminal setup.cells setup.noise)
    (DeterministicSchedule.productionSchedule scheduleBound)
    (GeneratedCompletedSource.post large level pub pubFits publicPost coins raw index alpha terminal setup)
    alpha beta outside terminal answers (GeneratedSourcePrephase.publicPrior 113) Sigma.fst
  unfold GeneratedCompletedSource.sourceObservation at packed
  unfold caller GeneratedCompletedSource.view GeneratedSourceExecution.physical
  exact packed.trans phases

/-- Original freshness, acceptance and safety become one event on the
same source view. No novelty assumption is introduced after comparison. -/
theorem original_event
    (checker : (Fin 113 → Item) → SigningWordFibers.WordBlock → GeneralPayload.Payload → Bool)
    (distinct : Function.Injective (pool (by omega) alpha terminal setup.cells setup.noise))
    (answers : AdaptiveBlocks.Answers Fields)
    (accepted : (GeneratedCompletedSource.observed large level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index
      alpha terminal setup beta outside answers).1.1.2.1 = true)
    (fresh : GeneratedPhysicalNovelty.Fresh contexts (DeterministicSchedule.productionSchedule scheduleBound) coins raw index
      (GeneratedCompletedSource.observed large level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index
        alpha terminal setup beta outside answers).1.1.1.2)
    (good : (GeneratedCompletedSource.observed large level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index
      alpha terminal setup beta outside answers).2.failed = false)
    (safe : ¬ CausalBadBound.Bad (CausalByteHistory.unlabel (by omega : 32 ≤ bound)
      (GeneratedCompletedSource.observed large level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index
        alpha terminal setup beta outside answers).1.2)) :
    Event large level pub fits contexts scheduleBound coins raw index alpha terminal setup outside
      (GeneratedCompletedSource.view large secrets level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index
        alpha terminal setup beta outside answers) := by
  refine ⟨GeneratedCompletedVisible.original_event large secrets level pub pubFits fits contexts builders publicPre scheduleBound
    publicPost coins raw index alpha terminal setup beta outside checker distinct answers accepted good safe, ?_⟩
  rw [caller_eq large secrets level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index
    alpha terminal setup beta outside answers] at fresh
  exact fresh

end PQSBImprove.Security.GeneratedCompletedNovelty
