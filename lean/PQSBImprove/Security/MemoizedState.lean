/- Stateful interpretation of public memoization. A cache may cease to be
coherent after its failure flag is set; therefore failed-run return equality
is deliberately not asserted. Failure is absorbing, the flags agree, and
all original return/state data agree whenever execution remains good. -/
import PQSBImprove.Security.MemoizedQueries

namespace PQSBImprove.Security.MemoizedState
open OracleComp OracleSpec

variable {Input Value State Result : Type} [DecidableEq Input]

/-- Local operational laws of a deterministic lazy handler. These are
state-transition laws, not a security, acceptance, or distribution premise. -/
structure System (Input Value State : Type) where
  handler : QueryImpl (MemoizedQueries.Spec Input Value) (StateT State Id)
  valid : State → Prop
  failed : State → Bool
  recorded : State → Input → Option Value
  preserves : ∀ input state, valid state → valid ((handler input).run state).2
  absorbing : ∀ input state, failed state = true → failed ((handler input).run state).2 = true
  cached : ∀ input value state, valid state → failed state = false →
    recorded state input = some value → (handler input).run state = (value, state)
  old : ∀ input state, valid state → failed ((handler input).run state).2 = false →
    ∀ other value, recorded state other = some value →
      recorded ((handler input).run state).2 other = some value
  fresh : ∀ input state, valid state → failed ((handler input).run state).2 = false →
    recorded ((handler input).run state).2 input = some ((handler input).run state).1

variable (system : System Input Value State)

def Compatible (cache : MemoizedQueries.Cache Input Value) (state : State) : Prop :=
  ∀ input value, cache input = some value → system.recorded state input = some value

omit [DecidableEq Input] in
theorem compatible_empty (state : State) : Compatible system ∅ state := by
  intro input value known
  simp at known

omit [DecidableEq Input] in
theorem failed_run (client : OracleComp (MemoizedQueries.Spec Input Value) Result) (state : State)
    (failed : system.failed state = true) :
    system.failed ((simulateQ system.handler client).run state).2 = true := by
  induction client using OracleComp.inductionOn generalizing state with
  | pure value => exact failed
  | query_bind input next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    exact ih _ _ (system.absorbing input state failed)

theorem compatible_step (cache : MemoizedQueries.Cache Input Value) (state : State) (input : Input)
    (valid : system.valid state) (compatible : Compatible system cache state)
    (good : system.failed ((system.handler input).run state).2 = false) :
    Compatible system (cache.cacheQuery input ((system.handler input).run state).1)
      ((system.handler input).run state).2 := by
  intro other value known
  by_cases same : other = input
  · subst other
    have valueEq := Option.some.inj ((QueryCache.cacheQuery_self cache input _).symm.trans known)
    rw [← valueEq]
    exact system.fresh input state valid good
  · rw [QueryCache.cacheQuery_of_ne cache _ same] at known
    exact system.old input state valid good other value (compatible other value known)

/-- The comparison includes the whole physical state. A failed path may
continue differently, but its failure flag stays set on both executions. -/
theorem run_match (client : OracleComp (MemoizedQueries.Spec Input Value) Result)
    (cache : MemoizedQueries.Cache Input Value) (state : State)
    (valid : system.valid state) (compatible : Compatible system cache state) :
    let original := (simulateQ system.handler client).run state
    let memoized := (simulateQ system.handler (MemoizedQueries.run client cache)).run state
    system.failed original.2 = system.failed memoized.2 ∧
      (system.failed original.2 = false → original = (memoized.1.1, memoized.2)) := by
  induction client using OracleComp.inductionOn generalizing cache state with
  | pure value => exact ⟨rfl, fun _ => rfl⟩
  | query_bind input next ih =>
    dsimp only
    cases initially : system.failed state with
    | true =>
      have left := failed_run system (liftM ((MemoizedQueries.Spec Input Value).query input) >>= next) state initially
      have right := failed_run system (MemoizedQueries.run
        (liftM ((MemoizedQueries.Spec Input Value).query input) >>= next) cache) state initially
      exact ⟨left.trans right.symm, fun good => False.elim (Bool.noConfusion (left.symm.trans good))⟩
    | false =>
      rw [MemoizedQueries.run_query]
      cases known : cache input with
      | some value =>
        have same := system.cached input value state valid initially (compatible input value known)
        simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, same]
        exact ih value cache state valid compatible
      | none =>
        simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
        cases good : system.failed ((system.handler input).run state).2 with
        | true =>
          have left := failed_run system (next ((system.handler input).run state).1)
            ((system.handler input).run state).2 good
          have right := failed_run system (MemoizedQueries.run (next ((system.handler input).run state).1)
            (cache.cacheQuery input ((system.handler input).run state).1))
            ((system.handler input).run state).2 good
          exact ⟨left.trans right.symm, fun safe => False.elim (Bool.noConfusion (left.symm.trans safe))⟩
        | false =>
          exact ih _ _ _ (system.preserves input state valid)
            (compatible_step system cache state input valid compatible good)

/-- Logging happens before public memoization, retaining the original
chronological logical transcript even though only misses reach the handler. -/
theorem program_match (client : OracleComp (MemoizedQueries.Spec Input Value) Result)
    (cache : MemoizedQueries.Cache Input Value) (state : State)
    (valid : system.valid state) (compatible : Compatible system cache state) :
    let original := (simulateQ system.handler client.withQueryLog).run state
    let memoized := (simulateQ system.handler (MemoizedQueries.program client cache)).run state
    system.failed original.2 = system.failed memoized.2 ∧
      (system.failed original.2 = false → original = (memoized.1.1, memoized.2)) :=
  run_match system client.withQueryLog cache state valid compatible

/-- The genuinely public entry starts with no memoized answers. -/
theorem public_match (client : OracleComp (MemoizedQueries.Spec Input Value) Result) (state : State)
    (valid : system.valid state) :
    let original := (simulateQ system.handler client.withQueryLog).run state
    let memoized := (simulateQ system.handler (MemoizedQueries.publicProgram client)).run state
    system.failed original.2 = system.failed memoized.2 ∧
      (system.failed original.2 = false → original = (memoized.1.1, memoized.2)) :=
  program_match system client ∅ state valid (compatible_empty system state)

end PQSBImprove.Security.MemoizedState
