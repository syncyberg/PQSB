/- Coordinate-window accounting for an adaptive raw prephase, a discarded
label-only scan, and a patched raw continuation. The window callback is
stable globally: targets read by the prephase or supplied by the release
cache receive no windows. Otherwise the entire pre-observation is invariant
under target resampling, fixing both scan inputs and the post continuation.
No conditional uniformity of an adaptively observed pre-return is assumed. -/
import PQSBImprove.Security.RoutingCoordinatePrefix
import PQSBImprove.Security.FreshCoordinateWindows

namespace PQSBImprove.Security.CoordinateWindowGame
open OracleComp OracleSpec LazyDoubleHash PostRouting RoutingCoordinatePrefix TypedHashChain Selection
open scoped ENNReal

variable {Outer Before After Value : Type} [DecidableEq Outer]

def patched (cache : Outer → Option Value) (table : Outer → Value) : Outer → Value :=
  fun query => (cache query).getD (table query)

omit [DecidableEq Outer] in
theorem patched_agree (cache : Outer → Option Value) (target : Outer) (left right : Outer → Value)
    (agree : ∀ query, query ≠ target → left query = right query) :
    ∀ query, query ≠ target → patched cache left query = patched cache right query := by
  intro query different
  simp only [patched, agree query different]

def patchRoute (cache : Outer → Option Value) : QueryImpl (Outer →ₒ Value) (OracleComp (Outer →ₒ Value)) :=
  ⟨fun query => match cache query with
    | some value => pure value
    | none => liftM ((Outer →ₒ Value).query query)⟩

def patchProgram (cache : Outer → Option Value) (client : OracleComp (Outer →ₒ Value) After) :
    OracleComp (Outer →ₒ Value) After := simulateQ (patchRoute cache) client

omit [DecidableEq Outer] in
theorem patch_eval (cache : Outer → Option Value) (client : OracleComp (Outer →ₒ Value) After) (table : Outer → Value) :
    evalWithAnswerFn (QueryImpl.ofFn table) (patchProgram cache client) =
      evalWithAnswerFn (QueryImpl.ofFn (patched cache table)) client := by
  induction client using OracleComp.inductionOn with
  | pure result => rfl
  | query_bind query next ih =>
    simp only [patchProgram, simulateQ_bind, simulateQ_spec_query, evalWithAnswerFn_bind,
      evalWithAnswerFn_liftM_query, QueryImpl.ofFn, patched]
    cases selected : cache query <;> simp only [patchRoute, selected, evalWithAnswerFn_pure,
      evalWithAnswerFn_liftM_query, Option.getD_none, Option.getD_some] <;> exact ih _

omit [DecidableEq Outer] in
theorem patch_bound (cache : Outer → Option Value) (client : OracleComp (Outer →ₒ Value) After)
    (queries : Nat) (bounded : IsTotalQueryBound client queries) :
    IsTotalQueryBound (patchProgram cache client) queries := by
  apply bounded.simulateQ_of_step
  intro query
  cases selected : cache query <;> simp [patchRoute, selected, IsTotalQueryBound]

omit [DecidableEq Outer] in
theorem patch_log_mem (cache : Outer → Option Value) (client : OracleComp (Outer →ₒ Value) After)
    (table : Outer → Value) (entry : Sigma (Outer →ₒ Value))
    (member : entry ∈ tableQueryLog client (patched cache table)) (fresh : cache entry.1 = none) :
    entry ∈ tableQueryLog (patchProgram cache client) table := by
  induction client using OracleComp.inductionOn with
  | pure result => cases member
  | query_bind query next ih =>
    rw [tableQueryLog_query_bind] at member
    rcases List.mem_cons.mp member with equal | later
    · subst entry
      simp only [patchProgram, simulateQ_bind, simulateQ_spec_query, tableQueryLog_bind]
      apply List.mem_append_left
      simp only [patchRoute, fresh, tableQueryLog_query, patched, Option.getD_none]
      exact List.mem_singleton_self _
    · simp only [patchProgram, simulateQ_bind, simulateQ_spec_query, tableQueryLog_bind]
      apply List.mem_append_right
      have reply : evalWithAnswerFn (QueryImpl.ofFn table) (patchRoute cache query) = patched cache table query := by
        cases selected : cache query <;> simp only [patchRoute, evalWithAnswerFn_pure,
          evalWithAnswerFn_liftM_query, QueryImpl.ofFn, patched, selected, Option.getD_none, Option.getD_some]
      rw [reply]
      exact ih _ later

variable (alpha : Outer → Middle) (beta : Middle → Middle)
    (pre : OracleComp (spec Outer Middle) Before) (initial : State Outer Middle)
    (scanLabels : Before → List (Outer ⊕ Middle)) (scanInputs : Before → List Bytes)
    (release : Before → Outer → Option Middle) (post : Before → OracleComp (spec Outer Middle) After)

def windows (inputBytes : Outer ⊕ Middle → Bytes) (target : Outer) (table : Outer → Middle) : List Bytes :=
  let before := RoutingPrefix.observe alpha beta table pre initial
  if accessed target alpha initial before.1.2 || (release before.1.1 target).isSome then [] else
    before.1.2.map (fun entry => inputBytes entry.1) ++ scanInputs before.1.1 ++
      (through target alpha (replay alpha before.2 (scanLabels before.1.1))
        (RoutingPrefix.observe alpha beta (patched (release before.1.1) table) (post before.1.1)
          (replay alpha before.2 (scanLabels before.1.1))).1.2).map inputBytes

/-- The actual adaptive pre-return fixes the scan only on targets that it
has not read. The guard is itself invariant, including on the other branch. -/
theorem windows_update (inputBytes : Outer ⊕ Middle → Bytes) (target : Outer)
    (table : Outer → Middle) (value : Middle) :
    windows alpha beta pre initial scanLabels scanInputs release post inputBytes target (Function.update table target value) =
      windows alpha beta pre initial scanLabels scanInputs release post inputBytes target table := by
  have agree : ∀ query, query ≠ target → table query = Function.update table target value query := by
    intro query different
    rw [Function.update_of_ne different]
  have accessedEq := accessed_same target alpha beta table (Function.update table target value) agree pre initial
  unfold windows
  by_cases seen : accessed target alpha initial (RoutingPrefix.observe alpha beta table pre initial).1.2 = true
  · simp only [← accessedEq, seen, Bool.true_or, ite_true]
  · have fresh := Bool.eq_false_iff.mpr seen
    have beforeEq := fresh_same target alpha beta table (Function.update table target value) agree pre initial fresh
    rw [← beforeEq]
    simp only [fresh, Bool.false_or]
    split
    · rfl
    · rw [← through_same target alpha beta (patched (release (RoutingPrefix.observe alpha beta table pre initial).1.1) table)
        (patched (release (RoutingPrefix.observe alpha beta table pre initial).1.1) (Function.update table target value))
        (patched_agree _ target table _ agree)]

theorem windows_capacity (inputBytes : Outer ⊕ Middle → Bytes) (byteBound scanCapacity preQueries postQueries : Nat)
    (lengths : ∀ query, (inputBytes query).length ≤ byteBound)
    (scanBound : ∀ before, FreshCoordinateWindows.capacity (scanInputs before) ≤ scanCapacity)
    (preBound : IsTotalQueryBound pre preQueries)
    (postBound : ∀ before, IsTotalQueryBound (post before) postQueries)
    (target : Outer) (table : Outer → Middle) :
    FreshCoordinateWindows.capacity
      (windows alpha beta pre initial scanLabels scanInputs release post inputBytes target table) ≤
        scanCapacity + (preQueries + postQueries) * (byteBound + 1 - 32) := by
  unfold windows
  dsimp only
  split
  · simp only [FreshCoordinateWindows.capacity, List.map_nil, List.sum_nil]; omega
  · rw [FreshCoordinateWindows.capacity_append, FreshCoordinateWindows.capacity_append]
    have preLength := observation_length alpha beta table pre initial preQueries preBound
    have postLength := observation_length alpha beta (patched (release (RoutingPrefix.observe alpha beta table pre initial).1.1) table)
      (post (RoutingPrefix.observe alpha beta table pre initial).1.1)
      (replay alpha (RoutingPrefix.observe alpha beta table pre initial).2
        (scanLabels (RoutingPrefix.observe alpha beta table pre initial).1.1)) postQueries (postBound _)
    have countPrefix := through_length target alpha
      (replay alpha (RoutingPrefix.observe alpha beta table pre initial).2
        (scanLabels (RoutingPrefix.observe alpha beta table pre initial).1.1))
      (RoutingPrefix.observe alpha beta (patched (release (RoutingPrefix.observe alpha beta table pre initial).1.1) table)
        (post (RoutingPrefix.observe alpha beta table pre initial).1.1)
        (replay alpha (RoutingPrefix.observe alpha beta table pre initial).2
          (scanLabels (RoutingPrefix.observe alpha beta table pre initial).1.1))).1.2
    have preCap := FreshCoordinateWindows.capacity_le
      ((RoutingPrefix.observe alpha beta table pre initial).1.2.map (fun entry => inputBytes entry.1)) byteBound
      (by intro bytes member; obtain ⟨entry, _, rfl⟩ := List.mem_map.mp member; exact lengths entry.1)
    have postCap := FreshCoordinateWindows.capacity_le
      ((through target alpha (replay alpha (RoutingPrefix.observe alpha beta table pre initial).2 (scanLabels (RoutingPrefix.observe alpha beta table pre initial).1.1)) (RoutingPrefix.observe alpha beta (patched (release (RoutingPrefix.observe alpha beta table pre initial).1.1) table)
        (post (RoutingPrefix.observe alpha beta table pre initial).1.1) (replay alpha (RoutingPrefix.observe alpha beta table pre initial).2 (scanLabels (RoutingPrefix.observe alpha beta table pre initial).1.1))).1.2).map inputBytes) byteBound
      (by intro bytes member; obtain ⟨query, _, rfl⟩ := List.mem_map.mp member; exact lengths query)
    simp only [List.length_map] at preCap postCap
    have first := preCap.trans (Nat.mul_le_mul_right _ preLength)
    have last := postCap.trans (Nat.mul_le_mul_right _ (countPrefix.trans postLength))
    have middle := scanBound (RoutingPrefix.observe alpha beta table pre initial).1.1
    rw [Nat.add_mul]
    omega

theorem compile_value (table : Outer → Middle) (client : OracleComp (spec Outer Middle) After)
    (routing : State Outer Middle) :
    evalWithAnswerFn (QueryImpl.ofFn table) (PostRouting.compile alpha beta client routing) =
      ((RoutingPrefix.observe alpha beta table client routing).1.1,
        (RoutingPrefix.observe alpha beta table client routing).2) := by
  induction client using OracleComp.inductionOn generalizing routing with
  | pure result => rfl
  | query_bind query next ih =>
    rw [compile_query, evalWithAnswerFn_bind, route_eval, RoutingPrefix.observe_query]
    exact ih _ _

/-- The scan changes only routing state by pure label replay. Logging may
be included inside either original client, and its full returned record is
then retained unchanged in Before or After. No scan value is queried here. -/
def program : OracleComp (Outer →ₒ Middle) ((Before × After) × State Outer Middle) := do
  let before ← PostRouting.compile alpha beta pre initial
  let after ← patchProgram (release before.1)
    (PostRouting.compile alpha beta (post before.1) (replay alpha before.2 (scanLabels before.1)))
  pure ((before.1, after.1), after.2)

theorem program_eval (table : Outer → Middle) :
    evalWithAnswerFn (QueryImpl.ofFn table) (program alpha beta pre initial scanLabels release post) =
      let before := RoutingPrefix.observe alpha beta table pre initial
      let after := RoutingPrefix.observe alpha beta (patched (release before.1.1) table) (post before.1.1)
        (replay alpha before.2 (scanLabels before.1.1))
      ((before.1.1, after.1.1), after.2) := by
  simp only [program, evalWithAnswerFn_bind, compile_value, patch_eval, evalWithAnswerFn_pure]

theorem program_bound (preQueries postQueries : Nat) (preBound : IsTotalQueryBound pre preQueries)
    (postBound : ∀ before, IsTotalQueryBound (post before) postQueries) :
    IsTotalQueryBound (program alpha beta pre initial scanLabels release post) (preQueries + postQueries) := by
  apply isTotalQueryBound_bind (PostRouting.query_bound alpha beta pre initial preQueries preBound)
  intro before
  apply isTotalQueryBound_bind (patch_bound (release before.1) _ postQueries
    (PostRouting.query_bound alpha beta (post before.1) _ postQueries (postBound before.1))) (n₂ := 0)
  intro after
  trivial

theorem post_queried (table : Outer → Middle) (target : Outer)
    (fresh : release (RoutingPrefix.observe alpha beta table pre initial).1.1 target = none)
    (present : accessed target alpha
      (replay alpha (RoutingPrefix.observe alpha beta table pre initial).2 (scanLabels (RoutingPrefix.observe alpha beta table pre initial).1.1))
      (RoutingPrefix.observe alpha beta (patched (release (RoutingPrefix.observe alpha beta table pre initial).1.1) table)
        (post (RoutingPrefix.observe alpha beta table pre initial).1.1)
        (replay alpha (RoutingPrefix.observe alpha beta table pre initial).2 (scanLabels (RoutingPrefix.observe alpha beta table pre initial).1.1))).1.2 = true) :
    ∃ value, (⟨target, value⟩ : Sigma (Outer →ₒ Middle)) ∈
      tableQueryLog (program alpha beta pre initial scanLabels release post) table := by
  obtain ⟨value, member⟩ := RoutingCoordinatePrefix.queried target alpha beta
    (patched (release (RoutingPrefix.observe alpha beta table pre initial).1.1) table)
    (post (RoutingPrefix.observe alpha beta table pre initial).1.1) _ present
  have retained := patch_log_mem _ _ table ⟨target, value⟩ member fresh
  refine ⟨value, ?_⟩
  simp only [program, tableQueryLog_bind, compile_value, tableQueryLog_pure, List.append_nil]
  exact List.mem_append_right _ retained

def PostHit (inputBytes : Outer ⊕ Middle → Bytes) (table : Outer → Middle) : Prop :=
  let before := RoutingPrefix.observe alpha beta table pre initial
  let start := replay alpha before.2 (scanLabels before.1.1)
  let after := RoutingPrefix.observe alpha beta (patched (release before.1.1) table) (post before.1.1) start
  ∃ target, accessed target alpha initial before.1.2 = false ∧ release before.1.1 target = none ∧
    accessed target alpha start after.1.2 = true ∧
    ∃ input ∈ before.1.2.map (fun entry => inputBytes entry.1) ++ scanInputs before.1.1 ++
      (through target alpha start after.1.2).map inputBytes, (List.ofFn (table target)).IsInfix input

theorem event_queried (inputBytes : Outer ⊕ Middle → Bytes) (table : Outer → Middle)
    (event : PostHit alpha beta pre initial scanLabels scanInputs release post inputBytes table) :
    ∃ query ∈ tableQueryLog (program alpha beta pre initial scanLabels release post) table,
      FreshCoordinateWindows.Hit [] (windows alpha beta pre initial scanLabels scanInputs release post inputBytes) query.1 table := by
  obtain ⟨target, preFresh, releasedFresh, seen, input, member, embedded⟩ := event
  obtain ⟨value, queried⟩ := post_queried alpha beta pre initial scanLabels release post table target releasedFresh seen
  refine ⟨⟨target, value⟩, queried, input, ?_, embedded⟩
  simpa only [FreshCoordinateWindows.Hit, windows, preFresh, releasedFresh, Option.isSome_none,
    Bool.false_or, Bool.false_eq_true, ite_false, List.nil_append] using member

variable [Fintype Outer]

/-- The actual pre/post compiler makes at most Qpre+Qpost coordinate calls.
Discarded scan windows increase only the explicit finite window capacity;
they do not incur fictitious oracle queries. -/
theorem probability_bound (inputBytes : Outer ⊕ Middle → Bytes) (byteBound scanCapacity preQueries postQueries : Nat)
    (lengths : ∀ query, (inputBytes query).length ≤ byteBound)
    (scanBound : ∀ before, FreshCoordinateWindows.capacity (scanInputs before) ≤ scanCapacity)
    (preBound : IsTotalQueryBound pre preQueries)
    (postBound : ∀ before, IsTotalQueryBound (post before) postQueries) :
    Pr{let table ← $ᵗ (Outer → Middle)}[
      PostHit alpha beta pre initial scanLabels scanInputs release post inputBytes table] ≤
      ((preQueries + postQueries : Nat) : ℝ≥0∞) *
        (((scanCapacity + (preQueries + postQueries) * (byteBound + 1 - 32) : Nat) : ℝ≥0∞) / (2 : ℝ≥0∞)^256) := by
  refine (prEvent_mono _ _ _ (event_queried alpha beta pre initial scanLabels scanInputs release post inputBytes)).trans ?_
  simpa only [FreshCoordinateWindows.capacity, List.map_nil, List.sum_nil, Nat.zero_add] using
    FreshCoordinateWindows.queried_bound []
      (windows alpha beta pre initial scanLabels scanInputs release post inputBytes)
      (windows_update alpha beta pre initial scanLabels scanInputs release post inputBytes)
      (scanCapacity + (preQueries + postQueries) * (byteBound + 1 - 32))
      (windows_capacity alpha beta pre initial scanLabels scanInputs release post inputBytes byteBound scanCapacity preQueries postQueries
        lengths scanBound preBound postBound)
      (program alpha beta pre initial scanLabels release post) (preQueries + postQueries)
      (program_bound alpha beta pre initial scanLabels release post preQueries postQueries preBound postBound)

end PQSBImprove.Security.CoordinateWindowGame
