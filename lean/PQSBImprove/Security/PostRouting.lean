/- A physical post-strategy needs the first-address/owner routing state,
not the cached rejected challenge values. This compiler retains that state
and reads an owned flat cell at most once per original raw request. It does
not rerun the signing scan. Complete client outputs and raw observations are
preserved under the actual deterministic private-table consistency invariant.

The erased second/flat caches and failure flag are not claimed equal. Bad-run
accounting continues to use the original execution. Recovering the initial
routing state from a released scan index is a separate deterministic source
obligation; the label-only replay theorem below supplies its generic part. -/
import PQSBImprove.Security.DeferredPrivateTables
import PQSBImprove.Security.PrefixCounting

namespace PQSBImprove.Security.PostRouting
open OracleComp OracleSpec LazyDoubleHash DeferredPrivateTables

variable {Outer Middle Result : Type} [DecidableEq Outer] [DecidableEq Middle]

structure State (Outer Middle : Type) where
  seen : Outer → Bool
  owner : Middle → Option Outer

def state (cache : Cache Outer Middle) : State Outer Middle :=
  ⟨fun outer => (cache.first outer).isSome, cache.owner⟩

def advance (alpha : Outer → Middle) (routing : State Outer Middle) : Outer ⊕ Middle → State Outer Middle
  | .inl outer => if routing.seen outer then routing else
      ⟨Function.update routing.seen outer true, Function.update routing.owner (alpha outer) (some outer)⟩
  | .inr _ => routing

def response (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (routing : State Outer Middle) : Outer ⊕ Middle → Middle
  | .inl outer => alpha outer
  | .inr middle => match routing.owner middle with
    | none => beta middle
    | some outer => flat outer

theorem state_first (cache : Cache Outer Middle) (outer : Outer) (middle : Middle) :
    state (recordFirst cache outer middle) =
      ⟨Function.update (state cache).seen outer true, Function.update (state cache).owner middle (some outer)⟩ := by
  apply congrArg₂ State.mk
  · funext query
    by_cases same : query = outer <;> simp [state, recordFirst, same]
  · rfl

theorem state_second (cache : Cache Outer Middle) (middle value : Middle) :
    state (recordSecond cache middle value) = state cache := rfl

/-- The routing-state update does not inspect the reply or the flat table. -/
theorem answer_state (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (query : Outer ⊕ Middle) (cache : Cache Outer Middle) :
    state ((answer alpha beta flat query).run cache).2 = advance alpha (state cache) query := by
  cases query with
  | inl outer =>
    cases known : cache.first outer with
    | none =>
      simpa only [answer, StateT.run, known, advance, state, Option.isSome_none, Bool.false_eq_true,
        ite_false] using state_first cache outer (alpha outer)
    | some value => simp [answer, StateT.run, known, advance, state]
  | inr middle =>
    cases owner : cache.owner middle with
    | none => cases known : cache.second middle <;> simp [answer, StateT.run, owner, known, advance, state_second]
    | some outer => cases known : cache.flat outer <;> simp [answer, StateT.run, owner, known, advance, state_second]

theorem answer_response (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (query : Outer ⊕ Middle) (cache : Cache Outer Middle) (valid : Consistent alpha beta flat cache) :
    ((answer alpha beta flat query).run cache).1 = response alpha beta flat (state cache) query :=
  answer_value alpha beta flat query cache valid

/-- An owned second-layer read is charged even when the original flat value
was cached during a rejected signing attempt. Other replies are fixed private
table reads. Thus no rejected-value cache is needed by this program. -/
def route (alpha : Outer → Middle) (beta : Middle → Middle) :
    QueryImpl (spec Outer Middle) (StateT (State Outer Middle) (OracleComp (Outer →ₒ Middle))) :=
  ⟨fun query routing => match query with
    | .inl outer => pure (alpha outer, advance alpha routing query)
    | .inr middle => match routing.owner middle with
      | none => pure (beta middle, routing)
      | some outer => (fun value => (value, routing)) <$> liftM ((Outer →ₒ Middle).query outer)⟩

def compile (alpha : Outer → Middle) (beta : Middle → Middle)
    (client : OracleComp (spec Outer Middle) Result) (routing : State Outer Middle) :
    OracleComp (Outer →ₒ Middle) (Result × State Outer Middle) :=
  (simulateQ (route alpha beta) client).run routing

theorem route_eval (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (query : Outer ⊕ Middle) (routing : State Outer Middle) :
    evalWithAnswerFn (QueryImpl.ofFn flat) ((route alpha beta query).run routing) =
      (response alpha beta flat routing query, advance alpha routing query) := by
  cases query with
  | inl outer => rfl
  | inr middle =>
    cases owner : routing.owner middle <;> simp [route, StateT.run, response, advance, owner]

theorem compile_query (alpha : Outer → Middle) (beta : Middle → Middle)
    (query : Outer ⊕ Middle) (next : Middle → OracleComp (spec Outer Middle) Result)
    (routing : State Outer Middle) :
    compile alpha beta (liftM ((spec Outer Middle).query query) >>= next) routing =
      ((route alpha beta query).run routing >>= fun replied => compile alpha beta (next replied.1) replied.2) := by
  simp only [compile, simulateQ_bind, simulateQ_spec_query, StateT.run_bind]

/-- Exact return and routing-state refinement for any adaptive raw client,
including after failed simulator paths. Consistency is an invariant proved
by the original deterministic handler, not a raw-oracle independence claim. -/
theorem run_eq (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (client : OracleComp (spec Outer Middle) Result) (cache : Cache Outer Middle)
    (valid : Consistent alpha beta flat cache) :
    evalWithAnswerFn (QueryImpl.ofFn flat) (compile alpha beta client (state cache)) =
      let actual := (simulateQ (answer alpha beta flat) client).run cache
      (actual.1, state actual.2) := by
  induction client using OracleComp.inductionOn generalizing cache with
  | pure result => rfl
  | query_bind query next ih =>
    rw [compile_query, evalWithAnswerFn_bind, route_eval]
    let actual := (answer alpha beta flat query).run cache
    have value : actual.1 = response alpha beta flat (state cache) query :=
      answer_response alpha beta flat query cache valid
    have nextState : state actual.2 = advance alpha (state cache) query := answer_state alpha beta flat query cache
    rw [← value, ← nextState]
    exact ih actual.1 actual.2 (answer_consistent alpha beta flat query cache valid)

/-- Logging inside the original client retains every original raw label and
reply, even when the cache-free compiler repeats a flat-table read. -/
theorem observations_eq (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (client : OracleComp (spec Outer Middle) Result) (cache : Cache Outer Middle)
    (valid : Consistent alpha beta flat cache) :
    evalWithAnswerFn (QueryImpl.ofFn flat) (compile alpha beta client.withQueryLog (state cache)) =
      let actual := (simulateQ (answer alpha beta flat) client.withQueryLog).run cache
      (actual.1, state actual.2) :=
  run_eq alpha beta flat client.withQueryLog cache valid

theorem route_bound (alpha : Outer → Middle) (beta : Middle → Middle)
    (query : Outer ⊕ Middle) (routing : State Outer Middle) :
    IsTotalQueryBound ((route alpha beta query).run routing) 1 := by
  cases query with
  | inl outer => trivial
  | inr middle => cases owner : routing.owner middle <;> simp [route, StateT.run, owner, IsTotalQueryBound]

theorem query_bound (alpha : Outer → Middle) (beta : Middle → Middle)
    (client : OracleComp (spec Outer Middle) Result) (routing : State Outer Middle)
    (queries : Nat) (bounded : IsTotalQueryBound client queries) :
    IsTotalQueryBound (compile alpha beta client routing) queries := by
  apply bounded.simulateQ_run_of_step
  exact route_bound alpha beta

/-- Replay requires only query labels, never rejected challenge values. -/
def replay (alpha : Outer → Middle) (routing : State Outer Middle) (queries : List (Outer ⊕ Middle)) : State Outer Middle :=
  queries.foldl (advance alpha) routing

theorem replay_append (alpha : Outer → Middle) (routing : State Outer Middle)
    (first rest : List (Outer ⊕ Middle)) :
    replay alpha routing (first ++ rest) = replay alpha (replay alpha routing first) rest := by
  exact List.foldl_append

/-- Actual chronological raw labels reconstruct the final routing state.
This theorem alone does not assert that those labels are independent of the
challenge table; the honest scan's address refinement must establish that. -/
theorem replay_observation (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (client : OracleComp (spec Outer Middle) Result) (cache : Cache Outer Middle) :
    let actual := PrefixCounting.observation alpha beta flat client cache
    state actual.2 = replay alpha (state cache) (actual.1.2.map Sigma.fst) := by
  induction client using OracleComp.inductionOn generalizing cache with
  | pure result => rfl
  | query_bind query next ih =>
    rw [PrefixCounting.observation_query]
    let actual := (answer alpha beta flat query).run cache
    change state (PrefixCounting.observation alpha beta flat (next actual.1) actual.2).2 =
      replay alpha (advance alpha (state cache) query)
        ((PrefixCounting.observation alpha beta flat (next actual.1) actual.2).1.2.map Sigma.fst)
    rw [← answer_state alpha beta flat query cache]
    exact ih actual.1 actual.2

end PQSBImprove.Security.PostRouting
