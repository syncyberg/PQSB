/- Align the real retained execution with the finite counting prefix.
The release patch preserves the actual complete pre-observation, as proved
by the physical signing-prefix theorem. The marked scan and post then
have the exact log used by RetainedScanCounting, not an assumed selector
agreement. All returned post data and actual canonical membership persist. -/
import PQSBImprove.Security.RetainedAcceptance

namespace PQSBImprove.Security.RetainedCountingRun
open OracleComp OracleSpec LazyDoubleHash DeferredPrivateTables RoutingSafety

section Generic
variable {Outer Middle Before After : Type} [DecidableEq Outer] [DecidableEq Middle]

theorem observe_trace (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (pre : OracleComp (spec Outer Middle) Before) (post : OracleComp (spec Outer Middle) After)
    (marks : List (Bool × (Outer ⊕ Middle))) (routing : PostRouting.State Outer Middle) :
    let prior := RoutingPrefix.observe alpha beta flat pre routing
    let later := RetainedScanPrefix.observe alpha beta flat post marks prior.2
    RetainedScanPrefix.observe alpha beta flat post
      (ErasedPostRead.visible (prior.1.2.map Sigma.fst) ++ marks) routing =
      ((later.1.1, prior.1.2 ++ later.1.2), later.2) := by
  induction pre using OracleComp.inductionOn generalizing routing with
  | pure value => rfl
  | query_bind query next ih =>
    simp only [RoutingPrefix.observe_query, List.map_cons, ErasedPostRead.visible,
      List.map_cons, List.cons_append, RetainedScanPrefix.observe, ite_true] at ih ⊢
    rw [ih]

theorem observed_routing (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (pre : OracleComp (spec Outer Middle) Before) (routing : PostRouting.State Outer Middle) :
    let prior := RoutingPrefix.observe alpha beta flat pre routing
    prior.2 = PostRouting.replay alpha routing (prior.1.2.map Sigma.fst) := by
  induction pre using OracleComp.inductionOn generalizing routing with
  | pure value => rfl
  | query_bind query next ih =>
    rw [RoutingPrefix.observe_query]
    exact ih _ _

end Generic

open Selection Sighash.CanonicalFields TypedHashChain ByteDoubleHash
open Curve.DigestSampling FixedQueries VirtualScanPrefix
noncomputable local instance : DecidableEq Fields := Classical.decEq Fields

variable {Before After : Type} (bound : Nat) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Word)
    (pre : OracleComp (splitSpec bound) Before)
    (labels : Observation bound Before → List (Bool × (Outside32 bound ⊕ Middle)))
    (released : Observation bound Before → Fields)
    (post : Observation bound Before → OracleComp (splitSpec bound) After) (offered : AllWords)

noncomputable def marks (answers : AdaptiveBlocks.Answers Fields) : List (Bool × (Outside32 bound ⊕ Middle)) :=
  let prior := before bound pool first pub fits alpha beta outside pre answers
  ErasedPostRead.visible (prior.1.2.map Sigma.fst) ++ labels prior

noncomputable def shadow (answers : AdaptiveBlocks.Answers Fields) : Shadow (Outside32 bound) Middle :=
  replay alpha (capture (empty _ _)) ((marks bound pool first pub fits alpha beta outside pre labels answers).map Prod.snd)

noncomputable def client (answers : AdaptiveBlocks.Answers Fields) : OracleComp (splitSpec bound) After :=
  RoutingPrefix.scan (CausalErasure.kept (marks bound pool first pub fits alpha beta outside pre labels answers)) >>=
    fun _ => post (before bound pool first pub fits alpha beta outside pre answers)

theorem keeps (retained : ∀ prior, RetainedScanPrefix.KeepsOuter (labels prior))
    (answers : AdaptiveBlocks.Answers Fields) :
    RetainedScanPrefix.KeepsOuter (marks bound pool first pub fits alpha beta outside pre labels answers) := by
  intro mark member outer equal
  rcases List.mem_append.mp member with earlier | later
  · obtain ⟨query, _, rfl⟩ := List.mem_map.mp earlier
    rfl
  · exact retained _ mark later outer equal

theorem pre_patched (answers : AdaptiveBlocks.Answers Fields)
    (fresh : Fresh bound pool first pub fits alpha beta outside pre
      (released (before bound pool first pub fits alpha beta outside pre answers)) answers) :
    RoutingPrefix.observe alpha beta
      (PrefixCounting.flat bound pool first pub fits outside
        (patched bound pool first pub fits alpha beta outside pre released offered answers))
      pre (PostRouting.state (empty _ _)) = before bound pool first pub fits alpha beta outside pre answers :=
  before_update bound pool first pub fits alpha beta outside pre _ answers offered fresh

/-- Exact full value/log projection of the actual reduced cache run. -/
theorem observation (retained : ∀ prior, RetainedScanPrefix.KeepsOuter (labels prior))
    (answers : AdaptiveBlocks.Answers Fields)
    (unchanged : RoutingPrefix.observe alpha beta
      (PrefixCounting.flat bound pool first pub fits outside
        (patched bound pool first pub fits alpha beta outside pre released offered answers))
      pre (PostRouting.state (empty _ _)) = before bound pool first pub fits alpha beta outside pre answers) :
    let flat := PrefixCounting.flat bound pool first pub fits outside
      (patched bound pool first pub fits alpha beta outside pre released offered answers)
    let actual := PrefixCounting.observation alpha beta flat
      (client bound pool first pub fits alpha beta outside pre labels post answers) (empty _ _)
    let prior := before bound pool first pub fits alpha beta outside pre answers
    let later := RetainedScanCounting.retained bound pool first pub fits alpha beta outside pre labels released post offered answers
    (actual.1, PostRouting.state actual.2) = ((later.1.1, prior.1.2 ++ later.1.2), later.2) := by
  let flat := PrefixCounting.flat bound pool first pub fits outside
    (patched bound pool first pub fits alpha beta outside pre released offered answers)
  have same := unchanged
  have actual := RetainedScanExecution.actual_retained alpha beta flat
    (post (before bound pool first pub fits alpha beta outside pre answers))
    (marks bound pool first pub fits alpha beta outside pre labels answers)
    (keeps bound pool first pub fits alpha beta outside pre labels retained answers)
    (empty _ _) (consistent_empty alpha beta flat)
  have trace := observe_trace alpha beta flat pre
    (post (before bound pool first pub fits alpha beta outside pre answers))
    (labels (before bound pool first pub fits alpha beta outside pre answers)) (PostRouting.state (empty _ _))
  rw [same] at trace
  exact actual.trans trace

theorem shadow_routing (answers : AdaptiveBlocks.Answers Fields) :
    (shadow bound pool first pub fits alpha beta outside pre labels answers).routing =
      PostRouting.replay alpha (before bound pool first pub fits alpha beta outside pre answers).2
        ((labels (before bound pool first pub fits alpha beta outside pre answers)).map Prod.snd) := by
  let flat := PrefixCounting.flat bound pool first pub fits outside answers
  have traced := observed_routing alpha beta flat pre (PostRouting.state (empty _ _))
  change (before bound pool first pub fits alpha beta outside pre answers).2 =
    PostRouting.replay alpha (PostRouting.state (empty _ _))
      ((before bound pool first pub fits alpha beta outside pre answers).1.2.map Sigma.fst) at traced
  unfold shadow marks
  rw [RetainedSelectorRun.replay_routing alpha beta flat, List.map_append]
  have visible : (ErasedPostRead.visible
      ((before bound pool first pub fits alpha beta outside pre answers).1.2.map Sigma.fst)).map Prod.snd =
      (before bound pool first pub fits alpha beta outside pre answers).1.2.map Sigma.fst := by
    simp [ErasedPostRead.visible, Function.comp_def]
  rw [visible, PostRouting.replay_append, ← traced]

/-- The actual restored post has the same full return and raw log as the
counting tester's post phase; no rejected scan receipt is charged here. -/
theorem post_observation (answers : AdaptiveBlocks.Answers Fields) :
    let flat := PrefixCounting.flat bound pool first pub fits outside
      (patched bound pool first pub fits alpha beta outside pre released offered answers)
    let actual := PrefixCounting.observation alpha beta flat
      (post (before bound pool first pub fits alpha beta outside pre answers))
      (RestoredPostCache.restore alpha beta flat (shadow bound pool first pub fits alpha beta outside pre labels answers))
    (actual.1, PostRouting.state actual.2) =
      RetainedScanCounting.after bound pool first pub fits alpha beta outside pre labels released post offered answers := by
  have actual := RestoredPostCache.observations alpha beta
    (PrefixCounting.flat bound pool first pub fits outside
      (patched bound pool first pub fits alpha beta outside pre released offered answers))
    (shadow bound pool first pub fits alpha beta outside pre labels answers)
    (post (before bound pool first pub fits alpha beta outside pre answers))
  rw [shadow_routing] at actual
  exact actual.symm

/-- The actual restored post supplies the selector run and its exact counting
prefix. No equality of independently chosen context representatives is used. -/
theorem selector (retained : ∀ prior, RetainedScanPrefix.KeepsOuter (labels prior))
    (answers : AdaptiveBlocks.Answers Fields)
    (unchanged : RoutingPrefix.observe alpha beta
      (PrefixCounting.flat bound pool first pub fits outside
        (patched bound pool first pub fits alpha beta outside pre released offered answers))
      pre (PostRouting.state (empty _ _)) = before bound pool first pub fits alpha beta outside pre answers)
    (target : Fields)
    (good : (PrefixCounting.observation alpha beta
      (PrefixCounting.flat bound pool first pub fits outside
        (patched bound pool first pub fits alpha beta outside pre released offered answers))
      (post (before bound pool first pub fits alpha beta outside pre answers))
      (RestoredPostCache.restore alpha beta
        (PrefixCounting.flat bound pool first pub fits outside
          (patched bound pool first pub fits alpha beta outside pre released offered answers))
        (shadow bound pool first pub fits alpha beta outside pre labels answers))).2.failed = false)
    (present : ∃ gate value, (⟨Sum.inl (CanonicalBlocks.input bound pool first pub fits (target, gate)), value⟩ : Sigma (splitSpec bound)) ∈
      (RetainedScanCounting.after bound pool first pub fits alpha beta outside pre labels released post offered answers).1.2) :
    ∃ run : AllModeSelector.Run bound After,
      run.alpha = alpha ∧ run.beta = beta ∧
      run.flat = PrefixCounting.flat bound pool first pub fits outside
        (patched bound pool first pub fits alpha beta outside pre released offered answers) ∧
      run.client = client bound pool first pub fits alpha beta outside pre labels post answers ∧
      run.result = PrefixCounting.observation alpha beta
        (PrefixCounting.flat bound pool first pub fits outside
          (patched bound pool first pub fits alpha beta outside pre released offered answers))
        (client bound pool first pub fits alpha beta outside pre labels post answers) (empty _ _) ∧
      run.result.1.1 = (RetainedScanCounting.after bound pool first pub fits alpha beta outside pre labels released post offered answers).1.1 ∧
      run.before = RetainedScanCounting.prefixOf bound pool first pub fits alpha beta outside
        pre labels released post offered target answers ∧
      run.before = PrefixCounting.before
        (PrivateBlockPrefix.nineMask (AlternativeSelector.targets pool first pub fits target)) run.result.1.2 := by
  let flat := PrefixCounting.flat bound pool first pub fits outside
    (patched bound pool first pub fits alpha beta outside pre released offered answers)
  let prior := before bound pool first pub fits alpha beta outside pre answers
  have postEq := post_observation bound pool first pub fits alpha beta outside pre labels released post offered answers
  have actualPresent : ∃ gate value,
      (⟨Sum.inl (CanonicalBlocks.input bound pool first pub fits (target, gate)), value⟩ : Sigma (splitSpec bound)) ∈
        (PrefixCounting.observation alpha beta flat (post prior)
          (RestoredPostCache.restore alpha beta flat (shadow bound pool first pub fits alpha beta outside pre labels answers))).1.2 := by
    simpa only [← postEq] using present
  obtain ⟨run, a, b, f, c, r, value, cut, free⟩ := RetainedSelectorRun.selector alpha beta flat
    (marks bound pool first pub fits alpha beta outside pre labels answers)
    (keeps bound pool first pub fits alpha beta outside pre labels retained answers)
    (shadow bound pool first pub fits alpha beta outside pre labels answers) rfl
    (post prior) good (AlternativeSelector.targets pool first pub fits target) actualPresent
  have observed := observation bound pool first pub fits alpha beta outside pre labels released post offered retained answers unchanged
  have logEq := congrArg (fun result => result.1.2) observed
  have valueEq := congrArg (fun result => result.1.1) postEq
  refine ⟨run, a, b, f, c, r, value.trans valueEq, ?_, ?_⟩
  · rw [cut, ← AcceptedPrefix.before_cut, r]
    change PrefixCounting.before _
      (PrefixCounting.observation alpha beta flat
        (client bound pool first pub fits alpha beta outside pre labels post answers) (empty _ _)).1.2 = _
    dsimp only at logEq
    rw [logEq]
    rfl
  · exact cut.trans (AcceptedPrefix.before_cut _ _).symm

/-- Source consistency of the retained raw bytes is derived from the same
restored final cache, including receipts replayed from the retained prefix. -/
theorem source (enough : 32 ≤ bound)
    (retained : ∀ prior, RetainedScanPrefix.KeepsOuter (labels prior))
    (answers : AdaptiveBlocks.Answers Fields)
    (invariant : (RestoredPostCache.restore alpha beta
      (PrefixCounting.flat bound pool first pub fits outside
        (patched bound pool first pub fits alpha beta outside pre released offered answers))
      (shadow bound pool first pub fits alpha beta outside pre labels answers)).Invariant)
    (good : (PrefixCounting.observation alpha beta
      (PrefixCounting.flat bound pool first pub fits outside
        (patched bound pool first pub fits alpha beta outside pre released offered answers))
      (post (before bound pool first pub fits alpha beta outside pre answers))
      (RestoredPostCache.restore alpha beta
        (PrefixCounting.flat bound pool first pub fits outside
          (patched bound pool first pub fits alpha beta outside pre released offered answers))
        (shadow bound pool first pub fits alpha beta outside pre labels answers))).2.failed = false) :
    let flat := PrefixCounting.flat bound pool first pub fits outside
      (patched bound pool first pub fits alpha beta outside pre released offered answers)
    let actual := PrefixCounting.observation alpha beta flat
      (post (before bound pool first pub fits alpha beta outside pre answers))
      (RestoredPostCache.restore alpha beta flat (shadow bound pool first pub fits alpha beta outside pre labels answers))
    let reduced := PrefixCounting.observation alpha beta flat
      (client bound pool first pub fits alpha beta outside pre labels post answers) (empty _ _)
    ∀ entry ∈ CausalByteHistory.unlabel enough reduced.1.2,
      CompletionExecution.byteSource enough actual.2 entry.1 = entry.2 := by
  dsimp only
  intro entry member
  obtain ⟨original, originalMem, rfl⟩ := List.mem_map.mp member
  have stored := RetainedSelectorRun.retained_source alpha beta
    (PrefixCounting.flat bound pool first pub fits outside
      (patched bound pool first pub fits alpha beta outside pre released offered answers))
    (marks bound pool first pub fits alpha beta outside pre labels answers)
    (keeps bound pool first pub fits alpha beta outside pre labels retained answers)
    (shadow bound pool first pub fits alpha beta outside pre labels answers) rfl
    (post (before bound pool first pub fits alpha beta outside pre answers)) invariant Sighash.zeroHash good original originalMem
  simpa only [CompletionExecution.byteSource, Function.comp_apply, Equiv.apply_symm_apply] using stored

/-- The actual post transcript is a suffix of the retained execution.
This inclusion is derived from execution, preserving every repeated receipt. -/
theorem post_included (enough : 32 ≤ bound)
    (retained : ∀ prior, RetainedScanPrefix.KeepsOuter (labels prior))
    (answers : AdaptiveBlocks.Answers Fields) :
    let flat := PrefixCounting.flat bound pool first pub fits outside
      (patched bound pool first pub fits alpha beta outside pre released offered answers)
    let actual := PrefixCounting.observation alpha beta flat
      (post (before bound pool first pub fits alpha beta outside pre answers))
      (RestoredPostCache.restore alpha beta flat (shadow bound pool first pub fits alpha beta outside pre labels answers))
    let reduced := PrefixCounting.observation alpha beta flat
      (client bound pool first pub fits alpha beta outside pre labels post answers) (empty _ _)
    CausalByteHistory.unlabel enough actual.1.2 ⊆ CausalByteHistory.unlabel enough reduced.1.2 := by
  have split := RetainedSelectorRun.retained_post_split alpha beta
    (PrefixCounting.flat bound pool first pub fits outside
      (patched bound pool first pub fits alpha beta outside pre released offered answers))
    (marks bound pool first pub fits alpha beta outside pre labels answers)
    (keeps bound pool first pub fits alpha beta outside pre labels retained answers)
    (shadow bound pool first pub fits alpha beta outside pre labels answers) rfl
    (post (before bound pool first pub fits alpha beta outside pre answers))
  dsimp only
  rw [show (PrefixCounting.observation alpha beta _
    (client bound pool first pub fits alpha beta outside pre labels post answers) (empty _ _)).1.2 = _ from split]
  exact List.map_subset _ (List.subset_append_right _ _)

end PQSBImprove.Security.RetainedCountingRun
