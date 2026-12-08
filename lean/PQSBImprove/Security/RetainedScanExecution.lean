/- Erasing inner scan requests preserves thin routing and cannot create a
lazy-cache failure. The proof retains the chronological presence/ownership
state, rather than treating a sublist as a fresh oracle transcript. The
reduced scan produces exactly the retained receipts used by counting. -/
import PQSBImprove.Security.RetainedScanPrefix
import PQSBImprove.Security.RoutingSafety

namespace PQSBImprove.Security.RetainedScanExecution
open OracleComp OracleSpec LazyDoubleHash DeferredPrivateTables RoutingSafety

variable {Outer Middle Result : Type} [DecidableEq Outer] [DecidableEq Middle]

/-- Presence facts sufficient to normalize repeated inner transitions.
They hold for every label replay from empty, even after a failure. -/
structure Valid (alpha : Outer → Middle) (shadow : Shadow Outer Middle) : Prop where
  owner : ∀ middle outer, shadow.routing.owner middle = some outer →
    shadow.routing.seen outer = true ∧ alpha outer = middle
  flat : ∀ outer, shadow.flat outer = true →
    shadow.routing.seen outer = true ∧ shadow.second (alpha outer) = true

structure Below (left right : Shadow Outer Middle) : Prop where
  routing : left.routing = right.routing
  second : ∀ middle, left.second middle = true → right.second middle = true
  flat : ∀ outer, left.flat outer = true → right.flat outer = true
  failed : left.failed = true → right.failed = true

omit [DecidableEq Outer] [DecidableEq Middle] in
theorem Below.refl (shadow : Shadow Outer Middle) : Below shadow shadow :=
  ⟨rfl, fun _ value => value, fun _ value => value, fun value => value⟩

omit [DecidableEq Outer] [DecidableEq Middle] in
theorem Below.trans {left middle right : Shadow Outer Middle} (one : Below left middle) (two : Below middle right) :
    Below left right := ⟨one.routing.trans two.routing, fun input value => two.second input (one.second input value),
      fun input value => two.flat input (one.flat input value), fun value => two.failed (one.failed value)⟩

omit [DecidableEq Outer] [DecidableEq Middle] in
theorem valid_empty (alpha : Outer → Middle) : Valid alpha (capture (empty Outer Middle)) := by
  constructor <;> simp [capture, PostRouting.state, empty]

omit [DecidableEq Outer] [DecidableEq Middle] in
theorem valid_capture (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (cache : Cache Outer Middle) (coherent : cache.Coherent) (consistent : Consistent alpha beta flat cache) :
    Valid alpha (capture cache) := by
  constructor
  · intro middle outer owned
    have known := (coherent.inverse outer middle).mpr owned
    exact ⟨by simp [capture, PostRouting.state, known], consistent.first outer middle known⟩
  · intro outer present
    cases known : cache.first outer with
    | none =>
      have absent := coherent.unused outer known
      simp [capture, absent] at present
    | some middle =>
      have owned := (coherent.inverse outer middle).mp known
      have mirror := congrArg Option.isSome (coherent.mirror middle outer owned)
      have alphaEq := consistent.first outer middle known
      exact ⟨by simp [capture, PostRouting.state, known], by simpa only [capture, alphaEq] using mirror.symm.trans present⟩

theorem valid_first (alpha : Outer → Middle) (shadow : Shadow Outer Middle) (valid : Valid alpha shadow)
    (outer : Outer) : Valid alpha (first shadow outer (alpha outer)) := by
  constructor
  · intro middle target owned
    by_cases same : middle = alpha outer
    · have equal : outer = target := by simpa only [first, same, Function.update_self, Option.some.injEq] using owned
      subst target
      exact ⟨by simp [first], same.symm⟩
    · have old := valid.owner middle target (by simpa only [first, Function.update_of_ne same] using owned)
      exact ⟨by by_cases selected : target = outer <;> simp [first, selected, old.1], old.2⟩
  · intro target present
    have old := valid.flat target present
    exact ⟨by by_cases selected : target = outer <;> simp [first, selected, old.1], old.2⟩

theorem valid_second (alpha : Outer → Middle) (shadow : Shadow Outer Middle) (valid : Valid alpha shadow)
    (middle : Middle) : Valid alpha (second shadow middle) := by
  constructor
  · exact valid.owner
  · intro outer present
    cases owned : shadow.routing.owner middle with
    | none =>
      have old := valid.flat outer (by simpa only [second, owned] using present)
      refine ⟨old.1, ?_⟩
      by_cases same : alpha outer = middle <;> simp [second, same, old.2]
    | some target =>
      by_cases same : outer = target
      · subst outer
        have owner := valid.owner middle target owned
        exact ⟨owner.1, by simp [second, owner.2]⟩
      · have old := valid.flat outer (by simpa only [second, owned, Function.update_of_ne same] using present)
        refine ⟨old.1, ?_⟩
        by_cases sameMiddle : alpha outer = middle <;> simp [second, sameMiddle, old.2]

theorem advance_inner (alpha : Outer → Middle) (shadow : Shadow Outer Middle)
    (valid : Valid alpha shadow) (middle : Middle) :
    advance alpha shadow (.inr middle) = second shadow middle := by
  cases owned : shadow.routing.owner middle with
  | none =>
    simp only [advance, owned]
    split
    next known =>
      cases shadow
      dsimp only at owned known
      simp only [second, owned]
      congr 1
      exact (Function.update_eq_self_iff.mpr known.symm).symm
    next unknown => rfl
  | some outer =>
    simp only [advance, owned]
    split
    next known =>
      have secondKnown : shadow.second middle = true := by
        have present := (valid.flat outer known).2
        rw [(valid.owner middle outer owned).2] at present
        exact present
      cases shadow
      dsimp only at owned known
      simp only [second, owned]
      congr 1
      · exact (Function.update_eq_self_iff.mpr secondKnown.symm).symm
      · exact (Function.update_eq_self_iff.mpr known.symm).symm
    next unknown => rfl

theorem valid_advance (alpha : Outer → Middle) (shadow : Shadow Outer Middle) (valid : Valid alpha shadow)
    (query : Outer ⊕ Middle) : Valid alpha (advance alpha shadow query) := by
  cases query with
  | inl outer => simp only [advance]; split; exact valid; exact valid_first alpha shadow valid outer
  | inr middle => rw [advance_inner alpha shadow valid]; exact valid_second alpha shadow valid middle

theorem valid_replay (alpha : Outer → Middle) (shadow : Shadow Outer Middle) (valid : Valid alpha shadow)
    (labels : List (Outer ⊕ Middle)) : Valid alpha (replay alpha shadow labels) := by
  induction labels generalizing shadow with
  | nil => exact valid
  | cons query rest ih => exact ih _ (valid_advance alpha shadow valid query)

theorem below_first (left right : Shadow Outer Middle) (below : Below left right) (outer : Outer) (middle : Middle) :
    Below (first left outer middle) (first right outer middle) := by
  constructor
  · simp only [first, below.routing]
  · exact below.second
  · exact below.flat
  · intro failed
    simp only [first, Bool.or_eq_true] at failed ⊢
    rcases failed with (old | owned) | known
    · exact Or.inl (Or.inl (below.failed old))
    · exact Or.inl (Or.inr (by simpa only [below.routing] using owned))
    · exact Or.inr (below.second middle known)

theorem below_second (left right : Shadow Outer Middle) (below : Below left right) (middle : Middle) :
    Below (second left middle) (second right middle) := by
  constructor
  · exact below.routing
  · intro other present
    by_cases same : other = middle
    · simp [second, same]
    · simpa only [second, Function.update_of_ne same] using
        below.second other (by simpa only [second, Function.update_of_ne same] using present)
  · intro outer present
    simp only [second, below.routing] at present ⊢
    cases owned : right.routing.owner middle with
    | none => simpa only [owned] using below.flat outer (by simpa only [owned] using present)
    | some target =>
      simp only [owned] at present ⊢
      by_cases same : outer = target
      · simp [same]
      · simpa only [Function.update_of_ne same] using
          below.flat outer (by simpa only [Function.update_of_ne same] using present)
  · exact below.failed

theorem below_advance (alpha : Outer → Middle) (left right : Shadow Outer Middle)
    (below : Below left right) (leftValid : Valid alpha left) (rightValid : Valid alpha right)
    (query : Outer ⊕ Middle) : Below (advance alpha left query) (advance alpha right query) := by
  cases query with
  | inl outer =>
    simp only [advance, below.routing]
    split
    · exact below
    · exact below_first left right below outer (alpha outer)
  | inr middle =>
    rw [advance_inner alpha left leftValid, advance_inner alpha right rightValid]
    exact below_second left right below middle

theorem below_inner (alpha : Outer → Middle) (shadow : Shadow Outer Middle) (valid : Valid alpha shadow)
    (middle : Middle) : Below shadow (advance alpha shadow (.inr middle)) := by
  rw [advance_inner alpha shadow valid]
  constructor
  · rfl
  · intro other present
    by_cases same : other = middle <;> simp [second, same, present]
  · intro outer present
    simp only [second]
    cases shadow.routing.owner middle with
    | none => exact present
    | some target => by_cases same : outer = target <;> simp [same, present]
  · exact id

/-- Every dropped query is inner. Complete owner/first-seen routing remains
equal while second/flat presence and the failure flag can only decrease. -/
theorem replay_below (alpha : Outer → Middle) (left right : Shadow Outer Middle)
    (below : Below left right) (leftValid : Valid alpha left) (rightValid : Valid alpha right)
    (marks : List (Bool × (Outer ⊕ Middle))) (retained : RetainedScanPrefix.KeepsOuter marks) :
    Below (replay alpha left (CausalErasure.kept marks)) (replay alpha right (marks.map Prod.snd)) := by
  induction marks generalizing left right with
  | nil => exact below
  | cons mark marks ih =>
    rcases mark with ⟨keep, query⟩
    have tail : RetainedScanPrefix.KeepsOuter marks := fun mark member => retained mark (List.mem_cons_of_mem _ member)
    cases keep with
    | true =>
      exact ih _ _ (below_advance alpha left right below leftValid rightValid query)
        (valid_advance alpha left leftValid query) (valid_advance alpha right rightValid query) tail
    | false =>
      cases query with
      | inl outer => have impossible := retained _ List.mem_cons_self outer rfl; cases impossible
      | inr middle =>
        exact ih _ _ (below.trans (below_inner alpha right rightValid middle))
          leftValid (valid_advance alpha right rightValid (.inr middle)) tail

theorem replay_good (alpha : Outer → Middle) (shadow : Shadow Outer Middle) (valid : Valid alpha shadow)
    (marks : List (Bool × (Outer ⊕ Middle))) (retained : RetainedScanPrefix.KeepsOuter marks)
    (good : (replay alpha shadow (marks.map Prod.snd)).failed = false) :
    (replay alpha shadow (CausalErasure.kept marks)).failed = false := by
  apply Bool.eq_false_iff.mpr
  intro failed
  have impossible := (replay_below alpha shadow shadow (Below.refl shadow) valid valid marks retained).failed failed
  rw [good] at impossible
  cases impossible

/-- Omitting inner scan queries produces the same retained raw receipts,
the same adaptive post return, and the same final thin routing state. -/
theorem observe_reduced (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (post : OracleComp (spec Outer Middle) Result) (marks : List (Bool × (Outer ⊕ Middle)))
    (retained : RetainedScanPrefix.KeepsOuter marks) (routing : PostRouting.State Outer Middle) :
    RetainedScanPrefix.observe alpha beta flat post marks routing =
      RoutingPrefix.observe alpha beta flat (RoutingPrefix.scan (CausalErasure.kept marks) >>= fun _ => post) routing := by
  induction marks generalizing routing with
  | nil => simp only [CausalErasure.kept, RoutingPrefix.scan, pure_bind]; rfl
  | cons mark marks ih =>
    rcases mark with ⟨keep, query⟩
    have tail : RetainedScanPrefix.KeepsOuter marks := fun mark member => retained mark (List.mem_cons_of_mem _ member)
    cases keep with
    | true =>
      simp only [CausalErasure.kept, ite_true, RoutingPrefix.scan, bind_assoc,
        RetainedScanPrefix.observe, RoutingPrefix.observe_query]
      rw [ih tail]
    | false =>
      cases query with
      | inl outer => have impossible := retained _ List.mem_cons_self outer rfl; cases impossible
      | inr middle => exact ih tail routing

/-- The full and retained scan have identical owner/first-seen histories
at their endpoint, without inspecting either list of replies. -/
theorem routing_kept (alpha : Outer → Middle) (marks : List (Bool × (Outer ⊕ Middle)))
    (retained : RetainedScanPrefix.KeepsOuter marks) (routing : PostRouting.State Outer Middle) :
    PostRouting.replay alpha routing (CausalErasure.kept marks) =
      PostRouting.replay alpha routing (marks.map Prod.snd) := by
  induction marks generalizing routing with
  | nil => rfl
  | cons mark marks ih =>
    rcases mark with ⟨keep, query⟩
    have tail : RetainedScanPrefix.KeepsOuter marks := fun mark member => retained mark (List.mem_cons_of_mem _ member)
    cases keep with
    | true => exact ih tail _
    | false =>
      cases query with
      | inl outer => have impossible := retained _ List.mem_cons_self outer rfl; cases impossible
      | inr middle => exact ih tail routing

/-- The reduced program is a real deterministic oracle program. Its whole
returned value and raw receipt log agree with the marked selector history. -/
theorem actual_retained (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (post : OracleComp (spec Outer Middle) Result) (marks : List (Bool × (Outer ⊕ Middle)))
    (retained : RetainedScanPrefix.KeepsOuter marks) (cache : Cache Outer Middle)
    (consistent : Consistent alpha beta flat cache) :
    let actual := PrefixCounting.observation alpha beta flat
      (RoutingPrefix.scan (CausalErasure.kept marks) >>= fun _ => post) cache
    (actual.1, PostRouting.state actual.2) =
      RetainedScanPrefix.observe alpha beta flat post marks (PostRouting.state cache) := by
  exact (PostRouting.observations_eq alpha beta flat _ cache consistent).symm.trans
    (observe_reduced alpha beta flat post marks retained (PostRouting.state cache)).symm

/-- Replaying the labels of one actual adaptive execution recovers all
its receipts and the complete cache. Only its return is replaced by Unit;
the theorem has no good-run or cache-consistency premise. -/
theorem scan_trace (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (client : OracleComp (spec Outer Middle) Result) (cache : Cache Outer Middle) :
    let actual := PrefixCounting.observation alpha beta flat client cache
    PrefixCounting.observation alpha beta flat (RoutingPrefix.scan (actual.1.2.map Sigma.fst)) cache =
      (((), actual.1.2), actual.2) := by
  induction client using OracleComp.inductionOn generalizing cache with
  | pure value => rfl
  | query_bind query next ih =>
    rw [PrefixCounting.observation_query]
    dsimp only
    simp only [List.map_cons, RoutingPrefix.scan, PrefixCounting.observation_query]
    rw [ih]

theorem scan_post_labels (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (post : OracleComp (spec Outer Middle) Result) (labels : List (Outer ⊕ Middle))
    (cache : Cache Outer Middle) (consistent : Consistent alpha beta flat cache) :
    (PrefixCounting.observation alpha beta flat (RoutingPrefix.scan labels >>= fun _ => post) cache).1.2.map Sigma.fst =
      labels ++ (RoutingPrefix.observe alpha beta flat post (PostRouting.replay alpha (PostRouting.state cache) labels)).1.2.map Sigma.fst := by
  have observation := PostRouting.observations_eq alpha beta flat
    (RoutingPrefix.scan labels >>= fun _ => post) cache consistent
  have log := congrArg (fun actual => actual.1.2.map Sigma.fst) observation
  change (RoutingPrefix.observe alpha beta flat (RoutingPrefix.scan labels >>= fun _ => post)
    (PostRouting.state cache)).1.2.map Sigma.fst = _ at log
  rw [RoutingPrefix.scan_then, List.map_append, RoutingPrefix.scan_labels] at log
  exact log.symm

/-- Failure comparison is proved on the same complete chronological label
stream. It does not claim that a prediction event is sublist-monotone. -/
theorem reduced_good (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (post : OracleComp (spec Outer Middle) Result) (marks : List (Bool × (Outer ⊕ Middle)))
    (retained : RetainedScanPrefix.KeepsOuter marks) (cache : Cache Outer Middle)
    (consistent : Consistent alpha beta flat cache) (valid : Valid alpha (capture cache))
    (good : (PrefixCounting.observation alpha beta flat
      (RoutingPrefix.scan (marks.map Prod.snd) >>= fun _ => post) cache).2.failed = false) :
    (PrefixCounting.observation alpha beta flat
      (RoutingPrefix.scan (CausalErasure.kept marks) >>= fun _ => post) cache).2.failed = false := by
  let later := (RoutingPrefix.observe alpha beta flat post
    (PostRouting.replay alpha (PostRouting.state cache) (marks.map Prod.snd))).1.2.map Sigma.fst
  have complete : (replay alpha (capture cache) (marks.map Prod.snd ++ later)).failed = false := by
    rw [failure_observation, scan_post_labels alpha beta flat post _ cache consistent] at good
    exact good
  have allKept : RetainedScanPrefix.KeepsOuter (marks ++ ErasedPostRead.visible later) := by
    intro mark member outer equal
    rcases List.mem_append.mp member with original | extra
    · exact retained mark original outer equal
    · obtain ⟨query, _, rfl⟩ := List.mem_map.mp extra
      rfl
  have smaller := replay_good alpha (capture cache) valid (marks ++ ErasedPostRead.visible later) allKept
    (by simpa [ErasedPostRead.visible, Function.comp_def] using complete)
  rw [failure_observation, scan_post_labels alpha beta flat post _ cache consistent, routing_kept alpha marks retained]
  simpa only [CausalErasure.kept_append, ErasedPostRead.kept_visible] using smaller

/-- Empty-cache specialization supplies both structural invariants. The
only good-run premise describes the actual full-label execution. -/
theorem reduced_empty_good (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (post : OracleComp (spec Outer Middle) Result) (marks : List (Bool × (Outer ⊕ Middle)))
    (retained : RetainedScanPrefix.KeepsOuter marks)
    (good : (PrefixCounting.observation alpha beta flat
      (RoutingPrefix.scan (marks.map Prod.snd) >>= fun _ => post) (empty Outer Middle)).2.failed = false) :
    (PrefixCounting.observation alpha beta flat
      (RoutingPrefix.scan (CausalErasure.kept marks) >>= fun _ => post) (empty Outer Middle)).2.failed = false :=
  reduced_good alpha beta flat post marks retained _ (consistent_empty alpha beta flat) (valid_empty alpha) good

end PQSBImprove.Security.RetainedScanExecution
