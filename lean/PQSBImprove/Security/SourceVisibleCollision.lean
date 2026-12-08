/- Raw collision safety is observable after source comparison. The visible
history is derived from the same full execution by retaining actual receipts;
no assertion about deleted first-query prediction events is used. Its exact
retained execution and actual restored post inherit this safety. The full-log
hypothesis is used only in a pointwise implication, never as a source-visible
probability event. -/
import PQSBImprove.Security.SourceVisiblePrediction

namespace PQSBImprove.Security.SourceVisibleCollision
open OracleComp OracleSpec LazyDoubleHash DeferredPrivateTables PostRouting
open Selection Segwit Sighash Sighash.CanonicalFields TypedHashChain ByteDoubleHash CausalByteHistory CausalErasure
open SourceVisiblePrediction

section Generic
variable {bound : Nat}

theorem kept_subset {Entry : Type} (entries : List (Bool × Entry)) : kept entries ⊆ full entries := by
  intro entry member
  exact List.mem_map.mpr ⟨(true, entry), (kept_member entries entry).mp member, rfl⟩

theorem raw_collision_mono {left right : QueryLog (byteSpec bound)} (included : left ⊆ right) :
    ObservedCompletion.RawCollision left → ObservedCompletion.RawCollision right := by
  rintro ⟨first, second, value, firstMember, secondMember, different⟩
  exact ⟨first, second, value, included firstMember, included secondMember, different⟩

theorem unlabel_subset (enough : 32 ≤ bound) {left right : QueryLog (splitSpec bound)}
    (included : left ⊆ right) : unlabel enough left ⊆ unlabel enough right := by
  exact List.map_subset _ included

end Generic

variable {bound : Nat} {Before After Nonce : Type} [DecidableEq Nonce]
    (enough : 520 ≤ bound) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle)
    (contexts : Before → Context) (values : Before → Middle × Middle)
    (nonces : Before → Nonce → SourceByteBounds.Nonce) (attempted : Before → List Nonce)
    (selected : Before → Option Nonce) (words : Before → Generator.SigningWordFibers.WordBlock)
    (pre : OracleComp (splitSpec bound) Before) (post : Before → OracleComp (splitSpec bound) After)

/-- This predicate uses only visible phase records and the fixed public
parameters. In particular it does not read rejected canonical replies. -/
def Safe (before : (Before × QueryLog (splitSpec bound)) × State (Outside32 bound) Middle)
    (postLog : QueryLog (splitSpec bound)) : Prop :=
  ¬ ObservedCompletion.RawCollision (unlabel (by omega : 32 ≤ bound)
    (visibleHistory enough pool first pub fits outside alpha contexts values nonces attempted selected words before postLog))

/-- The hidden replies here are proof data obtained from the actual table;
only their retained projection will be exposed. -/
noncomputable def hidden (answers : AdaptiveBlocks.Answers Fields) : Nonce → Fin 9 → Middle :=
  let before := prior pool first pub fits outside alpha beta pre answers
  fun index gate => current enough pool first pub fits outside alpha beta contexts values nonces selected words pre answers
    (CanonicalBlocks.input bound pool first pub fits
      (SourceComponentLocality.label bound enough pool first pub fits outside (contexts before.1.1)
        (values before.1.1) (nonces before.1.1 index), gate))

/-- Actual full scan receipts and their promoted retained projection. Both
identities are proved from the same restored execution. -/
theorem scan_alignment (answers : AdaptiveBlocks.Answers Fields)
    (unchanged : RoutingPrefix.observe alpha beta
      (current enough pool first pub fits outside alpha beta contexts values nonces selected words pre answers)
      pre (state (empty _ _)) = prior pool first pub fits outside alpha beta pre answers)
    (good : (PrefixCounting.observation alpha beta
      (current enough pool first pub fits outside alpha beta contexts values nonces selected words pre answers)
      (post (prior pool first pub fits outside alpha beta pre answers).1.1)
      (RestoredPostCache.restore alpha beta
        (current enough pool first pub fits outside alpha beta contexts values nonces selected words pre answers)
        (boundary enough pool first pub fits outside alpha beta contexts values nonces attempted pre answers))).2.failed = false) :
    let before := prior pool first pub fits outside alpha beta pre answers
    let flat := current enough pool first pub fits outside alpha beta contexts values nonces selected words pre answers
    let replies := hidden enough pool first pub fits outside alpha beta contexts values nonces selected words pre answers
    (RoutingPrefix.observe alpha beta flat
      (RoutingPrefix.scan (SourceErasureProbability.scanLabels enough pool first pub fits outside alpha contexts values nonces attempted before.1.1)) before.2).1.2 =
        full (SourceErasureProbability.annotations enough pool first pub fits outside alpha contexts values nonces attempted before.1.1 replies) ∧
    kept (SourceErasureProbability.promoted enough pool first pub fits outside alpha contexts values nonces attempted selected before.1.1 replies) =
      SourceRetainedHistory.visibleScan enough pool first pub fits alpha outside (contexts before.1.1) (values before.1.1)
        (nonces before.1.1) (attempted before.1.1) (selected before.1.1) (words before.1.1) := by
  let table := PrefixCounting.flat bound pool first pub fits outside answers
  let before := prior pool first pub fits outside alpha beta pre answers
  let flat := current enough pool first pub fits outside alpha beta contexts values nonces selected words pre answers
  let labels := SourceErasureProbability.scanLabels enough pool first pub fits outside alpha contexts values nonces attempted before.1.1
  let scanned := RoutingPrefix.observe alpha beta flat (RoutingPrefix.scan labels) before.2
  let replies := hidden enough pool first pub fits outside alpha beta contexts values nonces selected words pre answers
  obtain ⟨run, alphaEq, betaEq, flatEq, _, whole, labelsEq⟩ := SourceErasureExecution.full_run alpha beta table flat pre labels
    (post before.1.1) unchanged (boundary enough pool first pub fits outside alpha beta contexts values nonces attempted pre answers) rfl good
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
  have repliesEq (index : Nonce) : FactoredScanAnnotations.hidden enough pool first pub fits outside
      (contexts before.1.1) (values before.1.1) (nonces before.1.1 index) run = replies index := by
    funext gate
    exact congrFun flatEq _
  constructor
  · simpa only [alphaEq, repliesEq, SourceErasureProbability.annotations] using annotated
  · apply SourceRetainedHistory.visible_kept
    intro index visited chosen
    funext gate
    change flat _ = _
    rw [show flat = PrefixCounting.flat bound pool first pub fits outside
      (SourceErasureExecution.updated enough pool first pub fits outside contexts values nonces selected words answers before.1.1) from
        SourceErasureExecution.release_flat enough pool first pub fits outside contexts values nonces selected words answers before.1.1]
    rw [PrefixCounting.flat_at]
    simp only [SourceErasureExecution.updated, before, chosen, Function.update_self]

/-- Every visible receipt occurs in the actual full execution; repeated
addresses and answers are retained literally. -/
theorem visible_subset (answers : AdaptiveBlocks.Answers Fields)
    (unchanged : RoutingPrefix.observe alpha beta
      (current enough pool first pub fits outside alpha beta contexts values nonces selected words pre answers)
      pre (state (empty _ _)) = prior pool first pub fits outside alpha beta pre answers)
    (good : (PrefixCounting.observation alpha beta
      (current enough pool first pub fits outside alpha beta contexts values nonces selected words pre answers)
      (post (prior pool first pub fits outside alpha beta pre answers).1.1)
      (RestoredPostCache.restore alpha beta
        (current enough pool first pub fits outside alpha beta contexts values nonces selected words pre answers)
        (boundary enough pool first pub fits outside alpha beta contexts values nonces attempted pre answers))).2.failed = false) :
    visibleLog enough pool first pub fits outside alpha beta contexts values nonces attempted selected words pre post answers ⊆
      fullLog enough pool first pub fits outside alpha beta contexts values nonces attempted selected words pre post answers := by
  obtain ⟨scanEq, visibleEq⟩ := scan_alignment enough pool first pub fits outside alpha beta contexts values nonces attempted selected words pre post answers unchanged good
  let before := prior pool first pub fits outside alpha beta pre answers
  let replies := hidden enough pool first pub fits outside alpha beta contexts values nonces selected words pre answers
  have promoted := ReleasedScanAnnotations.full_revealed (selected before.1.1) (attempted before.1.1)
    (fun index => MinimalScanAnnotations.candidate enough pool first pub fits alpha outside (contexts before.1.1) (values before.1.1)
      (nonces before.1.1 index) (replies index))
  have scanSubset : SourceRetainedHistory.visibleScan enough pool first pub fits alpha outside (contexts before.1.1) (values before.1.1)
      (nonces before.1.1) (attempted before.1.1) (selected before.1.1) (words before.1.1) ⊆
      (RoutingPrefix.observe alpha beta
        (current enough pool first pub fits outside alpha beta contexts values nonces selected words pre answers)
        (RoutingPrefix.scan (SourceErasureProbability.scanLabels enough pool first pub fits outside alpha contexts values nonces attempted before.1.1)) before.2).1.2 := by
    rw [← visibleEq, scanEq]
    have fullSame : full (SourceErasureProbability.promoted enough pool first pub fits outside alpha contexts values nonces attempted selected before.1.1 replies) =
        full (SourceErasureProbability.annotations enough pool first pub fits outside alpha contexts values nonces attempted before.1.1 replies) := promoted
    exact fun _ member => fullSame ▸ kept_subset _ member
  intro entry member
  rcases List.mem_append.mp member with earlier | later
  · rcases List.mem_append.mp earlier with original | retained
    · exact List.mem_append_left _ (List.mem_append_left _ original)
    · exact List.mem_append_left _ (List.mem_append_right _ (scanSubset retained))
  · exact List.mem_append_right _ later

/-- The initial full-log collision exclusion implies an observable safety
predicate, without a deletion exception or an unqueried witness. -/
theorem safe_of_full (answers : AdaptiveBlocks.Answers Fields)
    (unchanged : RoutingPrefix.observe alpha beta
      (current enough pool first pub fits outside alpha beta contexts values nonces selected words pre answers)
      pre (state (empty _ _)) = prior pool first pub fits outside alpha beta pre answers)
    (good : (PrefixCounting.observation alpha beta
      (current enough pool first pub fits outside alpha beta contexts values nonces selected words pre answers)
      (post (prior pool first pub fits outside alpha beta pre answers).1.1)
      (RestoredPostCache.restore alpha beta
        (current enough pool first pub fits outside alpha beta contexts values nonces selected words pre answers)
        (boundary enough pool first pub fits outside alpha beta contexts values nonces attempted pre answers))).2.failed = false)
    (absent : ¬ ObservedCompletion.RawCollision (unlabel (by omega : 32 ≤ bound)
      (fullLog enough pool first pub fits outside alpha beta contexts values nonces attempted selected words pre post answers))) :
    Safe enough pool first pub fits outside alpha contexts values nonces attempted selected words
      (prior pool first pub fits outside alpha beta pre answers)
      (later enough pool first pub fits outside alpha beta contexts values nonces attempted selected words pre post answers).1.2 := by
  exact fun collision => absent (raw_collision_mono (unlabel_subset (by omega)
    (visible_subset enough pool first pub fits outside alpha beta contexts values nonces attempted selected words pre post answers unchanged good)) collision)

/-- Visible safety includes the literal post receipts, independently of
any full-scan hidden values or no-prediction assertion. -/
theorem post_safe (before : (Before × QueryLog (splitSpec bound)) × State (Outside32 bound) Middle)
    (postLog : QueryLog (splitSpec bound))
    (safe : Safe enough pool first pub fits outside alpha contexts values nonces attempted selected words before postLog) :
    ¬ RawCollisionBound.Collision (unlabel (by omega : 32 ≤ bound) postLog) := by
  apply fun collision => safe (raw_collision_mono (unlabel_subset (by omega) ?_) collision)
  exact List.subset_append_right _ _

/-- The counting execution is the already defined retained client, with
its concrete source masks and original adaptive post continuation. -/
noncomputable def retainedClient (answers : AdaptiveBlocks.Answers Fields) : OracleComp (splitSpec bound) After :=
  RetainedCountingRun.client bound pool first pub fits alpha beta outside pre
    (fun before => SourceRetainedHistory.sourceMarks enough pool first pub fits alpha outside
      (contexts before.1.1) (values before.1.1) (nonces before.1.1) (attempted before.1.1) (selected before.1.1))
    (fun before => post before.1.1) answers

/-- Exact chronological alignment, derived from actual scan receipts and
retained execution semantics. This is not a supplied selector equality. -/
theorem retained_log (answers : AdaptiveBlocks.Answers Fields)
    (unchanged : RoutingPrefix.observe alpha beta
      (current enough pool first pub fits outside alpha beta contexts values nonces selected words pre answers)
      pre (state (empty _ _)) = prior pool first pub fits outside alpha beta pre answers)
    (good : (PrefixCounting.observation alpha beta
      (current enough pool first pub fits outside alpha beta contexts values nonces selected words pre answers)
      (post (prior pool first pub fits outside alpha beta pre answers).1.1)
      (RestoredPostCache.restore alpha beta
        (current enough pool first pub fits outside alpha beta contexts values nonces selected words pre answers)
        (boundary enough pool first pub fits outside alpha beta contexts values nonces attempted pre answers))).2.failed = false) :
    (PrefixCounting.observation alpha beta
      (current enough pool first pub fits outside alpha beta contexts values nonces selected words pre answers)
      (retainedClient enough pool first pub fits outside alpha beta contexts values nonces attempted selected pre post answers)
      (empty _ _)).1.2 =
      visibleLog enough pool first pub fits outside alpha beta contexts values nonces attempted selected words pre post answers := by
  let before := prior pool first pub fits outside alpha beta pre answers
  let flat := current enough pool first pub fits outside alpha beta contexts values nonces selected words pre answers
  let marks := SourceRetainedHistory.sourceMarks enough pool first pub fits alpha outside
    (contexts before.1.1) (values before.1.1) (nonces before.1.1) (attempted before.1.1) (selected before.1.1)
  let allMarks := ErasedPostRead.visible (before.1.2.map Sigma.fst) ++ marks
  have keeps : RetainedScanPrefix.KeepsOuter allMarks := by
    intro mark member outer equal
    rcases List.mem_append.mp member with earlier | later
    · obtain ⟨query, _, rfl⟩ := List.mem_map.mp earlier
      rfl
    · exact SourceRetainedHistory.source_keeps enough pool first pub fits alpha outside
        (contexts before.1.1) (values before.1.1) (nonces before.1.1) (attempted before.1.1) (selected before.1.1) mark later outer equal
  have actual := RetainedScanExecution.actual_retained alpha beta flat (post before.1.1) allMarks keeps
    (empty _ _) (consistent_empty alpha beta flat)
  have traced := RetainedCountingRun.observe_trace alpha beta flat pre (post before.1.1) marks (state (empty _ _))
  rw [unchanged] at traced
  obtain ⟨scanEq, visibleEq⟩ := scan_alignment enough pool first pub fits outside alpha beta contexts values nonces attempted selected words pre post answers unchanged good
  have observed := SourceRetainedHistory.source_observed enough pool first pub fits alpha outside
    (contexts before.1.1) (values before.1.1) beta flat (post before.1.1) before.2
    (nonces before.1.1) (attempted before.1.1) (selected before.1.1)
    (hidden enough pool first pub fits outside alpha beta contexts values nonces selected words pre answers) scanEq
  have logEq := congrArg (fun result => result.1.2) (actual.trans traced)
  dsimp only at logEq
  rw [observed] at logEq
  dsimp only at logEq
  have keptEq : kept ((attempted before.1.1).flatMap fun index => ReleasedScanAnnotations.reveal (selected before.1.1) index
      (MinimalScanAnnotations.candidate enough pool first pub fits alpha outside (contexts before.1.1) (values before.1.1)
        (nonces before.1.1 index) (hidden enough pool first pub fits outside alpha beta contexts values nonces selected words pre answers index))) =
      SourceRetainedHistory.visibleScan enough pool first pub fits alpha outside (contexts before.1.1) (values before.1.1)
        (nonces before.1.1) (attempted before.1.1) (selected before.1.1) (words before.1.1) := visibleEq
  rw [keptEq] at logEq
  rw [← List.append_assoc] at logEq
  exact logEq

omit [DecidableEq Nonce] in
/-- The actual restored post, including all its caller-visible receipts,
has the same log as the thin phase used by the observable event. -/
theorem restored_post_log (answers : AdaptiveBlocks.Answers Fields) :
    (PrefixCounting.observation alpha beta
      (current enough pool first pub fits outside alpha beta contexts values nonces selected words pre answers)
      (post (prior pool first pub fits outside alpha beta pre answers).1.1)
      (RestoredPostCache.restore alpha beta
        (current enough pool first pub fits outside alpha beta contexts values nonces selected words pre answers)
        (boundary enough pool first pub fits outside alpha beta contexts values nonces attempted pre answers))).1.2 =
      (later enough pool first pub fits outside alpha beta contexts values nonces attempted selected words pre post answers).1.2 := by
  let flat := current enough pool first pub fits outside alpha beta contexts values nonces selected words pre answers
  let before := prior pool first pub fits outside alpha beta pre answers
  have observed := RestoredPostCache.observations alpha beta flat
    (boundary enough pool first pub fits outside alpha beta contexts values nonces attempted pre answers) (post before.1.1)
  have routing := RetainedCountingRun.observed_routing alpha beta
    (PrefixCounting.flat bound pool first pub fits outside answers) pre (state (empty _ _))
  change before.2 = replay alpha (state (empty _ _)) (before.1.2.map Sigma.fst) at routing
  have boundaryEq : (boundary enough pool first pub fits outside alpha beta contexts values nonces attempted pre answers).routing =
      replay alpha before.2 (SourceErasureProbability.scanLabels enough pool first pub fits outside alpha contexts values nonces attempted before.1.1) := by
    unfold boundary
    rw [RetainedSelectorRun.replay_routing alpha beta flat, PostRouting.replay_append, ← routing]
  rw [boundaryEq] at observed
  exact (congrArg (fun result => result.1.2) observed).symm

/-- Source-visible safety removes both actual collision branches required
by the retained counting and charged raw-verification adapters. -/
theorem safety_transfer (answers : AdaptiveBlocks.Answers Fields)
    (unchanged : RoutingPrefix.observe alpha beta
      (current enough pool first pub fits outside alpha beta contexts values nonces selected words pre answers)
      pre (state (empty _ _)) = prior pool first pub fits outside alpha beta pre answers)
    (good : (PrefixCounting.observation alpha beta
      (current enough pool first pub fits outside alpha beta contexts values nonces selected words pre answers)
      (post (prior pool first pub fits outside alpha beta pre answers).1.1)
      (RestoredPostCache.restore alpha beta
        (current enough pool first pub fits outside alpha beta contexts values nonces selected words pre answers)
        (boundary enough pool first pub fits outside alpha beta contexts values nonces attempted pre answers))).2.failed = false)
    (safe : Safe enough pool first pub fits outside alpha contexts values nonces attempted selected words
      (prior pool first pub fits outside alpha beta pre answers)
      (later enough pool first pub fits outside alpha beta contexts values nonces attempted selected words pre post answers).1.2) :
    (¬ ObservedCompletion.RawCollision (unlabel (by omega : 32 ≤ bound)
      (PrefixCounting.observation alpha beta
        (current enough pool first pub fits outside alpha beta contexts values nonces selected words pre answers)
        (retainedClient enough pool first pub fits outside alpha beta contexts values nonces attempted selected pre post answers)
        (empty _ _)).1.2)) ∧
    (¬ RawCollisionBound.Collision (unlabel (by omega : 32 ≤ bound)
      (PrefixCounting.observation alpha beta
        (current enough pool first pub fits outside alpha beta contexts values nonces selected words pre answers)
        (post (prior pool first pub fits outside alpha beta pre answers).1.1)
        (RestoredPostCache.restore alpha beta
          (current enough pool first pub fits outside alpha beta contexts values nonces selected words pre answers)
          (boundary enough pool first pub fits outside alpha beta contexts values nonces attempted pre answers))).1.2)) := by
  constructor
  · rw [retained_log enough pool first pub fits outside alpha beta contexts values nonces attempted selected words pre post answers unchanged good]
    exact safe
  · rw [restored_post_log enough pool first pub fits outside alpha beta contexts values nonces attempted selected words pre post answers]
    exact post_safe enough pool first pub fits outside alpha contexts values nonces attempted selected words _ _ safe

end PQSBImprove.Security.SourceVisibleCollision
