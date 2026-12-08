/- The retained visible prediction branch is either already present in the
same actual full source execution or is the observable coordinate-window
exception. The full no-prediction hypothesis is used only in this pointwise
implication; it is not an input to a source-visible probability event. -/
import PQSBImprove.Security.SourceRetainedHistory
import PQSBImprove.Security.ObservableCoordinateEvent

namespace PQSBImprove.Security.SourceVisiblePrediction
open OracleComp OracleSpec LazyDoubleHash DeferredPrivateTables PostRouting
open Selection Segwit Sighash Sighash.CanonicalFields TypedHashChain ByteDoubleHash CausalByteHistory CausalErasure

private theorem full_visible {A : Type} (log : List A) : full (ErasedPostRead.visible log) = log := by
  simp only [full, ErasedPostRead.visible, List.map_map]
  change List.map id log = log
  exact List.map_id log

private theorem full_append {A : Type} (left right : List (Bool × A)) :
    full (left ++ right) = full left ++ full right := List.map_append

variable {bound : Nat} {Before After Nonce : Type} [DecidableEq Nonce]
    (enough : 520 ≤ bound) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle)
    (contexts : Before → Context) (values : Before → Middle × Middle)
    (nonces : Before → Nonce → SourceByteBounds.Nonce) (attempted : Before → List Nonce)
    (selected : Before → Option Nonce) (words : Before → Generator.SigningWordFibers.WordBlock)
    (pre : OracleComp (splitSpec bound) Before) (post : Before → OracleComp (splitSpec bound) After)

noncomputable def prior (answers : AdaptiveBlocks.Answers Fields) :
    (Before × QueryLog (splitSpec bound)) × State (Outside32 bound) Middle :=
  RoutingPrefix.observe alpha beta (PrefixCounting.flat bound pool first pub fits outside answers) pre (state (empty _ _))

noncomputable def current (answers : AdaptiveBlocks.Answers Fields) : Outside32 bound → Middle :=
  let before := prior pool first pub fits outside alpha beta pre answers
  CoordinateWindowGame.patched
    (SourceErasureProbability.release enough pool first pub fits outside contexts values nonces selected words before.1.1)
    (PrefixCounting.flat bound pool first pub fits outside answers)

noncomputable def boundary (answers : AdaptiveBlocks.Answers Fields) : RoutingSafety.Shadow (Outside32 bound) Middle :=
  let before := prior pool first pub fits outside alpha beta pre answers
  RoutingSafety.replay alpha (RoutingSafety.capture (empty _ _))
    (before.1.2.map Sigma.fst ++ SourceErasureProbability.scanLabels enough pool first pub fits outside alpha contexts values nonces attempted before.1.1)

noncomputable def later (answers : AdaptiveBlocks.Answers Fields) :
    (After × QueryLog (splitSpec bound)) × State (Outside32 bound) Middle :=
  let before := prior pool first pub fits outside alpha beta pre answers
  RoutingPrefix.observe alpha beta (current enough pool first pub fits outside alpha beta contexts values nonces selected words pre answers)
    (post before.1.1) (replay alpha before.2
      (SourceErasureProbability.scanLabels enough pool first pub fits outside alpha contexts values nonces attempted before.1.1))

/-- The actual full scan log is used only for the causal implication. -/
noncomputable def fullLog (answers : AdaptiveBlocks.Answers Fields) : QueryLog (splitSpec bound) :=
  let before := prior pool first pub fits outside alpha beta pre answers
  let scanned := RoutingPrefix.observe alpha beta
    (current enough pool first pub fits outside alpha beta contexts values nonces selected words pre answers)
    (RoutingPrefix.scan (SourceErasureProbability.scanLabels enough pool first pub fits outside alpha contexts values nonces attempted before.1.1)) before.2
  before.1.2 ++ scanned.1.2 ++ (later enough pool first pub fits outside alpha beta contexts values nonces attempted selected words pre post answers).1.2

/-- A pure function of visible phase records and the fixed alpha/outside
parameters. No beta table, hidden reply or full source program is an input. -/
noncomputable def visibleHistory
    (before : (Before × QueryLog (splitSpec bound)) × State (Outside32 bound) Middle)
    (postLog : QueryLog (splitSpec bound)) : QueryLog (splitSpec bound) :=
  before.1.2 ++ SourceRetainedHistory.visibleScan enough pool first pub fits alpha outside
    (contexts before.1.1) (values before.1.1) (nonces before.1.1) (attempted before.1.1)
    (selected before.1.1) (words before.1.1) ++ postLog

/-- This retained log contains no rejected canonical second-layer value. -/
noncomputable def visibleLog (answers : AdaptiveBlocks.Answers Fields) : QueryLog (splitSpec bound) :=
  visibleHistory enough pool first pub fits outside alpha contexts values nonces attempted selected words
    (prior pool first pub fits outside alpha beta pre answers)
    (later enough pool first pub fits outside alpha beta contexts values nonces attempted selected words pre post answers).1.2

/-- All hidden-value witnesses and full-run cache facts are derived from
this exact restored execution. Only the final disjunct is carried as a
source-visible exception; original full-log absence is never so carried. -/
theorem visible_or_exception (injective : ∀ before, Function.Injective (nonces before))
    (answers : AdaptiveBlocks.Answers Fields)
    (unchanged : RoutingPrefix.observe alpha beta
      (current enough pool first pub fits outside alpha beta contexts values nonces selected words pre answers)
      pre (state (empty _ _)) = prior pool first pub fits outside alpha beta pre answers)
    (good : (PrefixCounting.observation alpha beta
      (current enough pool first pub fits outside alpha beta contexts values nonces selected words pre answers)
      (post (prior pool first pub fits outside alpha beta pre answers).1.1)
      (RestoredPostCache.restore alpha beta
        (current enough pool first pub fits outside alpha beta contexts values nonces selected words pre answers)
        (boundary enough pool first pub fits outside alpha beta contexts values nonces attempted pre answers))).2.failed = false)
    (noPrediction : ¬ PastInputPrediction.Prediction bytes (unlabel (by omega : 32 ≤ bound)
      (fullLog enough pool first pub fits outside alpha beta contexts values nonces attempted selected words pre post answers))) :
    (¬ PastInputPrediction.Prediction bytes (unlabel (by omega : 32 ≤ bound)
      (visibleLog enough pool first pub fits outside alpha beta contexts values nonces attempted selected words pre post answers))) ∨
    ObservableCoordinateEvent.sourceEvent enough pool first pub fits outside alpha contexts values nonces attempted selected words
      (prior pool first pub fits outside alpha beta pre answers)
      (later enough pool first pub fits outside alpha beta contexts values nonces attempted selected words pre post answers).1.2 := by
  let table := PrefixCounting.flat bound pool first pub fits outside answers
  let before := prior pool first pub fits outside alpha beta pre answers
  let flat := current enough pool first pub fits outside alpha beta contexts values nonces selected words pre answers
  let labels := SourceErasureProbability.scanLabels enough pool first pub fits outside alpha contexts values nonces attempted before.1.1
  let scanned := RoutingPrefix.observe alpha beta flat (RoutingPrefix.scan labels) before.2
  let after := later enough pool first pub fits outside alpha beta contexts values nonces attempted selected words pre post answers
  let hidden := fun index gate => flat (CanonicalBlocks.input bound pool first pub fits
    (SourceComponentLocality.label bound enough pool first pub fits outside (contexts before.1.1) (values before.1.1) (nonces before.1.1 index), gate))
  let marked := SourceErasureProbability.promoted enough pool first pub fits outside alpha contexts values nonces attempted selected before.1.1 hidden
  let entries := ErasedPostRead.visible before.1.2 ++ marked ++ ErasedPostRead.visible after.1.2
  obtain ⟨run, alphaEq, betaEq, flatEq, _, whole, labelsEq⟩ := SourceErasureExecution.full_run alpha beta table flat pre labels
    (post before.1.1) unchanged (boundary enough pool first pub fits outside alpha beta contexts values nonces attempted pre answers) rfl good
  change run.result.1.2 = before.1.2 ++ scanned.1.2 ++ after.1.2 at whole
  have included : scanned.1.2 ⊆ run.result.1.2 := by
    intro entry member
    rw [whole]
    exact List.mem_append_left _ (List.mem_append_right _ member)
  have runLabels : scanned.1.2.map Sigma.fst = (attempted before.1.1).flatMap (fun index =>
      SourceScanOrder.candidateLabels enough pool first pub fits run.alpha outside (contexts before.1.1) (values before.1.1) (nonces before.1.1 index)) := by
    rw [alphaEq]
    exact labelsEq
  have factored : run.flat = PrefixCounting.flat bound pool first pub fits outside
      (SourceErasureExecution.updated enough pool first pub fits outside contexts values nonces selected words answers before.1.1) :=
    flatEq.trans (SourceErasureExecution.release_flat enough pool first pub fits outside contexts values nonces selected words answers before.1.1)
  have annotated := FactoredScanAnnotations.scan enough pool first pub fits outside (contexts before.1.1) (values before.1.1)
    run _ factored (nonces before.1.1) (attempted before.1.1) scanned.1.2 included runLabels
  have hiddenEq (index : Nonce) : FactoredScanAnnotations.hidden enough pool first pub fits outside
      (contexts before.1.1) (values before.1.1) (nonces before.1.1 index) run = hidden index := by
    funext gate
    exact congrFun flatEq _
  have scanEq : scanned.1.2 = full (SourceErasureProbability.annotations enough pool first pub fits outside alpha
      contexts values nonces attempted before.1.1 hidden) := by
    simpa only [alphaEq, hiddenEq, SourceErasureProbability.annotations] using annotated
  have fullEq : full entries = run.result.1.2 := by
    rw [whole, scanEq]
    simp only [entries, full_append, full_visible]
    have promoted := ReleasedScanAnnotations.full_revealed (selected before.1.1) (attempted before.1.1)
      (fun index => MinimalScanAnnotations.candidate enough pool first pub fits alpha outside (contexts before.1.1) (values before.1.1)
        (nonces before.1.1 index) (hidden index))
    exact congrArg (fun middle => before.1.2 ++ middle ++ after.1.2) promoted
  have visibleEq : kept entries = visibleLog enough pool first pub fits outside alpha beta contexts values nonces attempted selected words pre post answers := by
    simp only [entries, kept_append, ErasedPostRead.kept_visible, visibleLog, visibleHistory]
    congr 1
    apply congrArg (List.append before.1.2)
    apply SourceRetainedHistory.visible_kept
    intro index visited chosen
    funext gate
    change flat _ = _
    rw [show flat = PrefixCounting.flat bound pool first pub fits outside
      (SourceErasureExecution.updated enough pool first pub fits outside contexts values nonces selected words answers before.1.1) from
        SourceErasureExecution.release_flat enough pool first pub fits outside contexts values nonces selected words answers before.1.1]
    rw [PrefixCounting.flat_at]
    simp only [SourceErasureExecution.updated, chosen, Function.update_self]
    rfl
  by_cases absent : ¬ PastInputPrediction.Prediction bytes (unlabel (by omega : 32 ≤ bound)
      (visibleLog enough pool first pub fits outside alpha beta contexts values nonces attempted selected words pre post answers))
  · exact Or.inl absent
  · right
    have predicted : PastInputPrediction.Prediction bytes (unlabel (by omega : 32 ≤ bound) (kept entries)) := by
      rw [visibleEq]
      exact Classical.not_not.mp absent
    have cached : ∀ entry ∈ full entries, run.result.2.raw entry.1 = some entry.2 := by
      rw [fullEq]
      exact CausalAliases.actual_cached run.flat run.client run.result run.supported run.good
    rcases SourceRetainedHistory.raw_prediction_or_hidden (by omega : 32 ≤ bound) entries run.result.2 cached predicted with original | erased
    · apply False.elim
      apply noPrediction
      change PastInputPrediction.Prediction bytes (unlabel (by omega : 32 ≤ bound) (before.1.2 ++ scanned.1.2 ++ after.1.2))
      rw [← whole, ← fullEq]
      exact original
    · have bad := SourceErasureExecution.source_bad enough pool first pub fits outside alpha beta contexts values nonces attempted selected words pre post
        answers (boundary enough pool first pub fits outside alpha beta contexts values nonces attempted pre answers) unchanged rfl good erased
      exact (ObservableCoordinateEvent.source_iff enough pool first pub fits outside alpha beta contexts values nonces attempted selected words pre post answers).mpr
        (SourceErasureProbability.event enough pool first pub fits outside alpha beta contexts values nonces attempted selected words pre post injective answers bad)

end PQSBImprove.Security.SourceVisiblePrediction
