/- Recover a genuine empty-cache retained execution from the actual
restored post boundary. Only chronological labels are replayed. The full
label replay is used to establish its failure flag; the retained replay
has the same post output and cannot introduce failure. This does not replay
the original unpatched prefix under a new source or infer any prediction
condition on a deleted transcript. -/
import PQSBImprove.Security.RetainedScanExecution
import PQSBImprove.Security.SourceExecution
import PQSBImprove.Security.SelectorRun
import PQSBImprove.Security.RestoredGeneratedSource

namespace PQSBImprove.Security.RetainedSelectorRun
open OracleComp OracleSpec LazyDoubleHash DeferredPrivateTables RoutingSafety

section Generic
variable {Outer Middle Result : Type} [DecidableEq Outer] [DecidableEq Middle]

/-- Consistent caches with the same presence/ownership shadow give the
same adaptive post observations and final shadow. Cached values are not
assumed equal outside the actual table interpretation. -/
theorem same_shadow (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (client : OracleComp (spec Outer Middle) Result) (left right : Cache Outer Middle)
    (leftValid : Consistent alpha beta flat left) (rightValid : Consistent alpha beta flat right)
    (same : capture left = capture right) :
    let one := PrefixCounting.observation alpha beta flat client left
    let two := PrefixCounting.observation alpha beta flat client right
    (one.1, capture one.2) = (two.1, capture two.2) := by
  have routing : PostRouting.state left = PostRouting.state right := congrArg Shadow.routing same
  have one := PostRouting.observations_eq alpha beta flat client left leftValid
  have two := PostRouting.observations_eq alpha beta flat client right rightValid
  rw [routing] at one
  have values := congrArg Prod.fst (one.symm.trans two)
  change (PrefixCounting.observation alpha beta flat client left).1 =
    (PrefixCounting.observation alpha beta flat client right).1 at values
  apply Prod.ext
  · exact values
  · rw [replay_observation, replay_observation, same, values]

theorem scan_shadow (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (labels : List (Outer ⊕ Middle)) :
    capture (PrefixCounting.observation alpha beta flat (RoutingPrefix.scan labels) (empty Outer Middle)).2 =
      replay alpha (capture (empty Outer Middle)) labels := by
  have projected := PostRouting.observations_eq alpha beta flat (RoutingPrefix.scan labels)
    (empty Outer Middle) (consistent_empty alpha beta flat)
  have labelsEq := congrArg (fun actual => actual.1.2.map Sigma.fst) projected
  change (RoutingPrefix.observe alpha beta flat (RoutingPrefix.scan labels)
    (PostRouting.state (empty Outer Middle))).1.2.map Sigma.fst = _ at labelsEq
  rw [RoutingPrefix.scan_labels] at labelsEq
  change labels = (PrefixCounting.observation alpha beta flat (RoutingPrefix.scan labels)
    (empty Outer Middle)).1.2.map Sigma.fst at labelsEq
  rw [replay_observation, ← labelsEq]

theorem replay_routing (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (labels : List (Outer ⊕ Middle)) :
    (replay alpha (capture (empty Outer Middle)) labels).routing =
      PostRouting.replay alpha (PostRouting.state (empty Outer Middle)) labels := by
  have shadow := congrArg Shadow.routing (scan_shadow alpha beta flat labels)
  have projected := PostRouting.observations_eq alpha beta flat (RoutingPrefix.scan labels)
    (empty Outer Middle) (consistent_empty alpha beta flat)
  have routing := congrArg Prod.snd projected
  change (RoutingPrefix.observe alpha beta flat (RoutingPrefix.scan labels)
    (PostRouting.state (empty Outer Middle))).2 = _ at routing
  rw [RoutingPrefix.scan_state] at routing
  exact shadow.symm.trans routing.symm

/-- The proof-only full scan reaches the same shadow as the actual restored
boundary, so its post phase has exactly the same original returned value,
raw post log, and final failure flag. -/
theorem full_from_restored (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (labels : List (Outer ⊕ Middle)) (shadow : Shadow Outer Middle)
    (located : shadow = replay alpha (capture (empty Outer Middle)) labels)
    (post : OracleComp (spec Outer Middle) Result) :
    let before := PrefixCounting.observation alpha beta flat (RoutingPrefix.scan labels) (empty Outer Middle)
    let actual := PrefixCounting.observation alpha beta flat post (RestoredPostCache.restore alpha beta flat shadow)
    let whole := PrefixCounting.observation alpha beta flat (RoutingPrefix.scan labels >>= fun _ => post) (empty Outer Middle)
    (whole.1, capture whole.2) = ((actual.1.1, before.1.2 ++ actual.1.2), capture actual.2) := by
  have equal := same_shadow alpha beta flat post
    (PrefixCounting.observation alpha beta flat (RoutingPrefix.scan labels) (empty Outer Middle)).2
    (RestoredPostCache.restore alpha beta flat shadow)
    (run_consistent alpha beta flat (RoutingPrefix.scan labels).withQueryLog _ (consistent_empty alpha beta flat))
    (RestoredPostCache.consistent alpha beta flat shadow)
    (by rw [RestoredPostCache.capture_restore, scan_shadow, located])
  dsimp only
  rw [SourceExecution.observation_bind]
  exact congrArg (fun actual => ((actual.1.1,
    (PrefixCounting.observation alpha beta flat (RoutingPrefix.scan labels) (empty Outer Middle)).1.2 ++ actual.1.2), actual.2)) equal

theorem full_good (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (labels : List (Outer ⊕ Middle)) (shadow : Shadow Outer Middle)
    (located : shadow = replay alpha (capture (empty Outer Middle)) labels)
    (post : OracleComp (spec Outer Middle) Result)
    (good : (PrefixCounting.observation alpha beta flat post (RestoredPostCache.restore alpha beta flat shadow)).2.failed = false) :
    (PrefixCounting.observation alpha beta flat (RoutingPrefix.scan labels >>= fun _ => post) (empty Outer Middle)).2.failed = false := by
  exact (congrArg (fun actual => actual.2.failed) (full_from_restored alpha beta flat labels shadow located post)).trans good

/-- The complete retained scan/post is an actual good empty-cache run,
derived from the real restored post's good branch and the exact label-only
boundary. No good virtual execution is a separate premise. -/
theorem retained_good (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (marks : List (Bool × (Outer ⊕ Middle))) (keeps : RetainedScanPrefix.KeepsOuter marks)
    (shadow : Shadow Outer Middle)
    (located : shadow = replay alpha (capture (empty Outer Middle)) (marks.map Prod.snd))
    (post : OracleComp (spec Outer Middle) Result)
    (good : (PrefixCounting.observation alpha beta flat post (RestoredPostCache.restore alpha beta flat shadow)).2.failed = false) :
    (PrefixCounting.observation alpha beta flat
      (RoutingPrefix.scan (CausalErasure.kept marks) >>= fun _ => post) (empty Outer Middle)).2.failed = false :=
  RetainedScanExecution.reduced_empty_good alpha beta flat post marks keeps
    (full_good alpha beta flat (marks.map Prod.snd) shadow located post good)

/-- The original full post output is retained in the real reduced run.
No query bound is assigned to the proof scan. -/
theorem retained_return (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (marks : List (Bool × (Outer ⊕ Middle))) (keeps : RetainedScanPrefix.KeepsOuter marks)
    (shadow : Shadow Outer Middle)
    (located : shadow = replay alpha (capture (empty Outer Middle)) (marks.map Prod.snd))
    (post : OracleComp (spec Outer Middle) Result) :
    (PrefixCounting.observation alpha beta flat
      (RoutingPrefix.scan (CausalErasure.kept marks) >>= fun _ => post) (empty Outer Middle)).1.1 =
      (PrefixCounting.observation alpha beta flat post (RestoredPostCache.restore alpha beta flat shadow)).1.1 := by
  have actual := RetainedScanExecution.actual_retained alpha beta flat post marks keeps
    (empty Outer Middle) (consistent_empty alpha beta flat)
  have retained := RetainedScanPrefix.result_state alpha beta flat post marks (PostRouting.state (empty Outer Middle))
  have physical := RestoredPostCache.observations alpha beta flat shadow post
  have routing := replay_routing alpha beta flat (marks.map Prod.snd)
  rw [← located] at routing
  change RoutingPrefix.observe alpha beta flat post shadow.routing = _ at physical
  rw [routing] at physical
  exact (congrArg (fun value => value.1.1) actual).trans
    ((congrArg Prod.fst retained).trans (congrArg (fun value => value.1.1) physical))

/-- All actual post receipts, including the completed witness/component
pairs, occur in the same reduced execution in their original order. -/
theorem retained_post_split (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (marks : List (Bool × (Outer ⊕ Middle))) (keeps : RetainedScanPrefix.KeepsOuter marks)
    (shadow : Shadow Outer Middle)
    (located : shadow = replay alpha (capture (empty Outer Middle)) (marks.map Prod.snd))
    (post : OracleComp (spec Outer Middle) Result) :
    let initial := PrefixCounting.observation alpha beta flat (RoutingPrefix.scan (CausalErasure.kept marks)) (empty Outer Middle)
    let physical := PrefixCounting.observation alpha beta flat post (RestoredPostCache.restore alpha beta flat shadow)
    (PrefixCounting.observation alpha beta flat
      (RoutingPrefix.scan (CausalErasure.kept marks) >>= fun _ => post) (empty Outer Middle)).1.2 =
      initial.1.2 ++ physical.1.2 := by
  let initial := PrefixCounting.observation alpha beta flat (RoutingPrefix.scan (CausalErasure.kept marks)) (empty Outer Middle)
  have state : PostRouting.state initial.2 = shadow.routing := by
    have one := congrArg Shadow.routing (scan_shadow alpha beta flat (CausalErasure.kept marks))
    rw [replay_routing alpha beta flat, RetainedScanExecution.routing_kept alpha marks keeps] at one
    rw [located, replay_routing alpha beta flat]
    exact one
  have small := PostRouting.observations_eq alpha beta flat post initial.2
    (run_consistent alpha beta flat (RoutingPrefix.scan (CausalErasure.kept marks)).withQueryLog
      (empty Outer Middle) (consistent_empty alpha beta flat))
  have large := RestoredPostCache.observations alpha beta flat shadow post
  rw [state] at small
  have postEq := congrArg (fun observed => observed.1.2) (small.symm.trans large)
  change (PrefixCounting.observation alpha beta flat post initial.2).1.2 = _ at postEq
  dsimp only
  rw [SourceExecution.observation_bind]
  exact congrArg (List.append initial.1.2) postEq

theorem scan_log_labels (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (labels : List (Outer ⊕ Middle)) :
    (PrefixCounting.observation alpha beta flat (RoutingPrefix.scan labels) (empty Outer Middle)).1.2.map Sigma.fst = labels := by
  have projected := PostRouting.observations_eq alpha beta flat (RoutingPrefix.scan labels)
    (empty Outer Middle) (consistent_empty alpha beta flat)
  have equal := congrArg (fun actual => actual.1.2.map Sigma.fst) projected
  change (RoutingPrefix.observe alpha beta flat (RoutingPrefix.scan labels)
    (PostRouting.state (empty Outer Middle))).1.2.map Sigma.fst = _ at equal
  rw [RoutingPrefix.scan_labels] at equal
  exact equal.symm

/-- The reduced final cache has the same owners and a subset of the
actual restored run's presence bits. No value comparison is hidden here. -/
theorem retained_below (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (marks : List (Bool × (Outer ⊕ Middle))) (keeps : RetainedScanPrefix.KeepsOuter marks)
    (shadow : Shadow Outer Middle)
    (located : shadow = replay alpha (capture (empty Outer Middle)) (marks.map Prod.snd))
    (post : OracleComp (spec Outer Middle) Result) :
    RetainedScanExecution.Below
      (capture (PrefixCounting.observation alpha beta flat
        (RoutingPrefix.scan (CausalErasure.kept marks) >>= fun _ => post) (empty Outer Middle)).2)
      (capture (PrefixCounting.observation alpha beta flat post (RestoredPostCache.restore alpha beta flat shadow)).2) := by
  let later := (PrefixCounting.observation alpha beta flat post
    (RestoredPostCache.restore alpha beta flat shadow)).1.2.map Sigma.fst
  have keptAll : RetainedScanPrefix.KeepsOuter (marks ++ ErasedPostRead.visible later) := by
    intro mark member outer equal
    rcases List.mem_append.mp member with earlier | newer
    · exact keeps mark earlier outer equal
    · obtain ⟨query, _, rfl⟩ := List.mem_map.mp newer
      rfl
  have ordered := RetainedScanExecution.replay_below alpha
    (capture (empty Outer Middle)) (capture (empty Outer Middle)) (RetainedScanExecution.Below.refl _)
    (RetainedScanExecution.valid_empty alpha) (RetainedScanExecution.valid_empty alpha)
    (marks ++ ErasedPostRead.visible later) keptAll
  rw [replay_observation, retained_post_split alpha beta flat marks keeps shadow located post,
    List.map_append, scan_log_labels, RestoredPostCache.full_shadow, located, ← replay_append]
  simp only [CausalErasure.kept_append, ErasedPostRead.kept_visible, List.map_append] at ordered
  have visibleLabels : (ErasedPostRead.visible later).map Prod.snd = later := by
    simp [ErasedPostRead.visible, Function.comp_def]
  rw [visibleLabels] at ordered
  dsimp only [later] at ordered
  rw [located] at ordered
  exact ordered

omit [DecidableEq Outer] [DecidableEq Middle] in
theorem raw_response (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (cache : Cache Outer Middle) (coherent : cache.Coherent) (consistent : Consistent alpha beta flat cache)
    (query : Outer ⊕ Middle) (value : Middle) (known : cache.raw query = some value) :
    PostRouting.response alpha beta flat (PostRouting.state cache) query = value := by
  cases query with
  | inl outer => exact consistent.first outer value known
  | inr middle =>
    cases owned : cache.owner middle with
    | none => simpa only [PostRouting.response, PostRouting.state, owned] using consistent.second middle value owned known
    | some outer =>
      have answer := consistent.flat outer value ((coherent.mirror middle outer owned).trans known)
      simpa only [PostRouting.response, PostRouting.state, owned] using answer

omit [DecidableEq Outer] [DecidableEq Middle] in
/-- Presence order and the two actual coherent table interpretations give
equality of cached replies; an unknown right-hand answer is not assumed. -/
theorem below_raw (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (left right : Cache Outer Middle) (leftCoherent : left.Coherent) (rightCoherent : right.Coherent)
    (leftValid : Consistent alpha beta flat left) (rightValid : Consistent alpha beta flat right)
    (below : RetainedScanExecution.Below (capture left) (capture right))
    (query : Outer ⊕ Middle) (value : Middle) (known : left.raw query = some value) :
    right.raw query = some value := by
  have present : (right.raw query).isSome = true := by
    cases query with
    | inl outer =>
      have seen := congrArg (fun routing => routing.seen outer) below.routing
      change (left.first outer).isSome = (right.first outer).isSome at seen
      change left.first outer = some value at known
      change (right.first outer).isSome = true
      simpa only [known, Option.isSome_some] using seen.symm
    | inr middle =>
      change left.second middle = some value at known
      exact below.second middle (by change (left.second middle).isSome = true; rw [known]; rfl)
  cases stored : right.raw query with
  | none => simp only [stored, Option.isSome_none, Bool.false_eq_true] at present
  | some answer =>
    have first := raw_response alpha beta flat left leftCoherent leftValid query value known
    have second := raw_response alpha beta flat right rightCoherent rightValid query answer stored
    have routing : PostRouting.state left = PostRouting.state right := below.routing
    rw [routing] at first
    have same : answer = value := second.symm.trans first
    exact congrArg some same

variable [SampleableType Middle]

/-- Every retained receipt is in the actual restored final cache. This
derives a common source for the retained scan and actual post; it makes no
claim about the erased original replies. -/
theorem retained_cached (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (marks : List (Bool × (Outer ⊕ Middle))) (keeps : RetainedScanPrefix.KeepsOuter marks)
    (shadow : Shadow Outer Middle)
    (located : shadow = replay alpha (capture (empty Outer Middle)) (marks.map Prod.snd))
    (post : OracleComp (spec Outer Middle) Result)
    (invariant : (RestoredPostCache.restore alpha beta flat shadow).Invariant)
    (good : (PrefixCounting.observation alpha beta flat post (RestoredPostCache.restore alpha beta flat shadow)).2.failed = false) :
    let reduced := PrefixCounting.observation alpha beta flat
      (RoutingPrefix.scan (CausalErasure.kept marks) >>= fun _ => post) (empty Outer Middle)
    let actual := PrefixCounting.observation alpha beta flat post (RestoredPostCache.restore alpha beta flat shadow)
    ∀ entry ∈ reduced.1.2, actual.2.raw entry.1 = some entry.2 := by
  let client := RoutingPrefix.scan (CausalErasure.kept marks) >>= fun _ => post
  have smallGood := retained_good alpha beta flat marks keeps shadow located post good
  have smallValid := run_consistent alpha beta flat client.withQueryLog (empty Outer Middle) (consistent_empty alpha beta flat)
  have largeValid := run_consistent alpha beta flat post.withQueryLog (RestoredPostCache.restore alpha beta flat shadow)
    (RestoredPostCache.consistent alpha beta flat shadow)
  have smallInvariant := RestoredGeneratedSource.observation_invariant alpha beta flat client (empty Outer Middle)
    (empty_invariant Outer Middle) (consistent_empty alpha beta flat).flat
  have largeInvariant := RestoredGeneratedSource.observation_invariant alpha beta flat post
    (RestoredPostCache.restore alpha beta flat shadow) invariant (RestoredPostCache.consistent alpha beta flat shadow).flat
  have stored := RestoredPostCache.logged_cached alpha beta flat client (empty Outer Middle)
    (empty_invariant Outer Middle) (consistent_empty alpha beta flat).flat smallGood
  dsimp only
  intro entry member
  exact below_raw alpha beta flat _ _ (smallInvariant smallGood) (largeInvariant good)
    smallValid largeValid (retained_below alpha beta flat marks keeps shadow located post) entry.1 entry.2 (stored entry member)

/-- The same post-only recovered source is now proved consistent on the
entire retained chronological log, including its prefix. -/
theorem retained_source (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (marks : List (Bool × (Outer ⊕ Middle))) (keeps : RetainedScanPrefix.KeepsOuter marks)
    (shadow : Shadow Outer Middle)
    (located : shadow = replay alpha (capture (empty Outer Middle)) (marks.map Prod.snd))
    (post : OracleComp (spec Outer Middle) Result)
    (invariant : (RestoredPostCache.restore alpha beta flat shadow).Invariant) (fallback : Middle)
    (good : (PrefixCounting.observation alpha beta flat post (RestoredPostCache.restore alpha beta flat shadow)).2.failed = false) :
    let actual := PrefixCounting.observation alpha beta flat post (RestoredPostCache.restore alpha beta flat shadow)
    ∀ entry ∈ (PrefixCounting.observation alpha beta flat
      (RoutingPrefix.scan (CausalErasure.kept marks) >>= fun _ => post) (empty Outer Middle)).1.2,
      CompletionExecution.recovered fallback actual.2 entry.1 = entry.2 := by
  dsimp only
  intro entry member
  change (_ : Option Middle).getD fallback = entry.2
  rw [retained_cached alpha beta flat marks keeps shadow located post invariant good entry member]
  rfl

end Generic

section Selector
open TypedHashChain ByteDoubleHash
variable {bound : Nat} {Result : Type}

/-- The actual post canonical receipt constructs the earliest retained cut.
Every execution field of Run is derived from the real reduced program;
neither a semantic prefix nor a good virtual run is assumed. -/
theorem selector (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (marks : List (Bool × (Outside32 bound ⊕ Middle))) (keeps : RetainedScanPrefix.KeepsOuter marks)
    (shadow : Shadow (Outside32 bound) Middle)
    (located : shadow = replay alpha (capture (empty (Outside32 bound) Middle)) (marks.map Prod.snd))
    (post : OracleComp (splitSpec bound) Result)
    (good : (PrefixCounting.observation alpha beta flat post (RestoredPostCache.restore alpha beta flat shadow)).2.failed = false)
    (targets : Fin 9 → Outside32 bound)
    (present : ∃ gate value, (⟨Sum.inl (targets gate), value⟩ : Sigma (splitSpec bound)) ∈
      (PrefixCounting.observation alpha beta flat post (RestoredPostCache.restore alpha beta flat shadow)).1.2) :
    ∃ run : AllModeSelector.Run bound Result,
      run.alpha = alpha ∧ run.beta = beta ∧ run.flat = flat ∧
      run.client = (RoutingPrefix.scan (CausalErasure.kept marks) >>= fun _ => post) ∧
      run.result = PrefixCounting.observation alpha beta flat
        (RoutingPrefix.scan (CausalErasure.kept marks) >>= fun _ => post) (empty _ _) ∧
      run.result.1.1 = (PrefixCounting.observation alpha beta flat post (RestoredPostCache.restore alpha beta flat shadow)).1.1 ∧
      run.before = CanonicalBoundary.cut targets run.result.1.2 ∧
      FirstCanonicalBlock.Free targets run.before := by
  let client := RoutingPrefix.scan (CausalErasure.kept marks) >>= fun _ => post
  let result := PrefixCounting.observation alpha beta flat client (empty (Outside32 bound) Middle)
  have goodReduced := retained_good alpha beta flat marks keeps shadow located post good
  have member : ∃ gate value, (⟨Sum.inl (targets gate), value⟩ : Sigma (splitSpec bound)) ∈ result.1.2 := by
    obtain ⟨gate, value, known⟩ := present
    refine ⟨gate, value, ?_⟩
    rw [show result.1.2 = _ from retained_post_split alpha beta flat marks keeps shadow located post]
    exact List.mem_append_right _ known
  obtain ⟨run, alphaEq, betaEq, flatEq, clientEq, resultEq, beforeEq, free⟩ :=
    SelectorRun.of_present alpha beta flat client result rfl goodReduced targets member
  refine ⟨run, alphaEq, betaEq, flatEq, clientEq, resultEq, ?_, ?_, free⟩
  · rw [resultEq]
    exact retained_return alpha beta flat marks keeps shadow located post
  · rw [resultEq]
    exact beforeEq

end Selector
end PQSBImprove.Security.RetainedSelectorRun
