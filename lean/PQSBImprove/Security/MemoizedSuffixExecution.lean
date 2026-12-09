/- Actual lazy execution of an unchanged prefix and publicly memoized
suffix. The prefix can include setup, signing and adversary queries. The
same returned prefix value selects the suffix; no table independence is
assumed. Failed flags agree on every run. On good runs all original
logical outputs and the entire physical cache agree, and one recovered
source relates the external and logical causal events. -/
import PQSBImprove.Security.MemoizedSuffix
import PQSBImprove.Security.MemoizedDoubleHash

namespace PQSBImprove.Security.MemoizedSuffixExecution
open OracleComp OracleSpec MemoizedQueries MemoizedState

section Generic
variable {Input Value State Before After : Type} [DecidableEq Input]

omit [DecidableEq Input] in
theorem valid_run (system : System Input Value State) {Result : Type}
    (client : OracleComp (Spec Input Value) Result) (state : State) (valid : system.valid state) :
    system.valid ((simulateQ system.handler client).run state).2 := by
  induction client using OracleComp.inductionOn generalizing state with
  | pure value => exact valid
  | query_bind input next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
      exact ih _ _ (system.preserves input state valid)

omit [DecidableEq Input] in
theorem source_logged (before : OracleComp (Spec Input Value) Before)
    (after : Before → OracleComp (Spec Input Value) After) :
    (MemoizedSuffix.source before after).withQueryLog =
      (do let first ← before.withQueryLog
          let second ← (after first.1).withQueryLog
          pure ((first.1, second.1), first.2 ++ second.2)) := by
  simp only [MemoizedSuffix.source, withQueryLog_bind, withQueryLog_pure,
    map_bind, map_pure, Prod.map_apply, id_eq, List.append_nil]

theorem program_match (system : System Input Value State)
    (before : OracleComp (Spec Input Value) Before) (after : Before → OracleComp (Spec Input Value) After)
    (state : State) (valid : system.valid state) :
    let original := (simulateQ system.handler (MemoizedSuffix.source before after).withQueryLog).run state
    let memoized := (simulateQ system.handler (MemoizedSuffix.program before after)).run state
    system.failed original.2 = system.failed memoized.2 ∧
      (system.failed original.2 = false → original = (memoized.1.1, memoized.2)) := by
  let first := (simulateQ system.handler before.withQueryLog).run state
  have nextValid := valid_run system before.withQueryLog state valid
  have matched := MemoizedState.public_match system (after first.1.1) first.2 nextValid
  dsimp only at matched ⊢
  rw [source_logged]
  simp only [MemoizedSuffix.program, simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure]
  change _ ∧ (system.failed ((simulateQ system.handler (after first.1.1).withQueryLog).run first.2).2 = false → _)
  refine ⟨matched.1, fun good => ?_⟩
  exact congrArg (fun value => (((first.1.1, value.1.1), first.1.2 ++ value.1.2), value.2)) (matched.2 good)

end Generic

section Byte
open Selection TypedHashChain ByteDoubleHash LazyDoubleHash DeferredPrivateTables
open CompletionExecution CausalByteHistory
variable {bound : Nat} {Before After : Type}

theorem byte_match (enough : 32 ≤ bound) (alpha : Outside32 bound → Middle)
    (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (before : OracleComp (byteSpec bound) Before) (after : Before → OracleComp (byteSpec bound) After)
    (cache : LazyDoubleHash.Cache (Outside32 bound) Middle) (valid : cache.Invariant) :
    let original := (simulateQ (answer alpha beta flat)
      (compile bound enough (MemoizedSuffix.source before after).withQueryLog)).run cache
    let memoized := (simulateQ (answer alpha beta flat)
      (compile bound enough (MemoizedSuffix.program before after))).run cache
    original.2.failed = memoized.2.failed ∧
      (original.2.failed = false → original = (memoized.1.1, memoized.2)) := by
  have matched := program_match (MemoizedDoubleHash.system enough alpha beta flat) before after cache valid
  change let original := (simulateQ (MemoizedDoubleHash.handler enough alpha beta flat)
      (MemoizedSuffix.source before after).withQueryLog).run cache
         let memoized := (simulateQ (MemoizedDoubleHash.handler enough alpha beta flat)
      (MemoizedSuffix.program before after)).run cache
         original.2.failed = memoized.2.failed ∧
           (original.2.failed = false → original = (memoized.1.1, memoized.2)) at matched
  simpa only [MemoizedDoubleHash.handler_compile] using matched

def observation (enough : 32 ≤ bound) (alpha : Outside32 bound → Middle)
    (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (before : OracleComp (byteSpec bound) Before) (after : Before → OracleComp (byteSpec bound) After) :=
  PrefixCounting.observation alpha beta flat
    (compile bound enough (MemoizedSuffix.program before after)) (empty _ _)

theorem replay (enough : 32 ≤ bound) (alpha : Outside32 bound → Middle)
    (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (before : OracleComp (byteSpec bound) Before) (after : Before → OracleComp (byteSpec bound) After)
    (good : (observation enough alpha beta flat before after).2.failed = false) :
    let actual := observation enough alpha beta flat before after
    let source := byteSource enough actual.2
    actual.1.1.1 = (evalWithAnswerFn (QueryImpl.ofFn source) (MemoizedSuffix.source before after),
      tableQueryLog (MemoizedSuffix.source before after) source) ∧
      unlabel enough actual.1.2 = tableQueryLog (MemoizedSuffix.program before after) source := by
  dsimp only
  let actual := observation enough alpha beta flat before after
  let source := byteSource enough actual.2
  have recovered := byte_replay enough alpha beta flat (MemoizedSuffix.program before after) good
  change (evalWithAnswerFn (QueryImpl.ofFn source) (MemoizedSuffix.program before after),
      relabel enough (tableQueryLog (MemoizedSuffix.program before after) source)) = actual.1 at recovered
  constructor
  · exact (congrArg (fun value => value.1) (congrArg Prod.fst recovered)).symm.trans
      (MemoizedSuffix.program_eval before after source)
  · have external := congrArg (fun pair => unlabel enough pair.2) recovered
    rw [unlabel_relabel] at external
    exact external.symm

theorem member_iff (enough : 32 ≤ bound) (alpha : Outside32 bound → Middle)
    (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (before : OracleComp (byteSpec bound) Before) (after : Before → OracleComp (byteSpec bound) After)
    (good : (observation enough alpha beta flat before after).2.failed = false)
    (entry : Sigma (byteSpec bound)) :
    let actual := observation enough alpha beta flat before after
    entry ∈ unlabel enough actual.1.2 ↔ entry ∈ actual.1.1.1.2 := by
  have same := replay enough alpha beta flat before after good
  dsimp only at same ⊢
  rw [same.1, same.2]
  exact MemoizedSuffix.table_member before after _ entry

theorem bad_iff (enough : 32 ≤ bound) (alpha : Outside32 bound → Middle)
    (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (before : OracleComp (byteSpec bound) Before) (after : Before → OracleComp (byteSpec bound) After)
    (good : (observation enough alpha beta flat before after).2.failed = false) :
    let actual := observation enough alpha beta flat before after
    CausalBadBound.Bad (unlabel enough actual.1.2) ↔ CausalBadBound.Bad actual.1.1.1.2 := by
  have same := replay enough alpha beta flat before after good
  dsimp only at same ⊢
  rw [same.1, same.2]
  exact MemoizedSuffix.bad_iff before after _

/-- Erasing only the returned logging wrapper leaves the actual stateful
computation unchanged. This is not deletion of physical oracle calls. -/
theorem logged_projection {Index State Result : Type} {spec : OracleSpec Index}
    (handler : QueryImpl spec (StateT State Id)) (client : OracleComp spec Result) (state : State) :
    (simulateQ handler client).run state =
      (((simulateQ handler client.withQueryLog).run state).1.1,
        ((simulateQ handler client.withQueryLog).run state).2) := by
  have projected := congrArg (fun program => (simulateQ handler program).run state)
    (FlatQueryLog.forget_log client)
  rw [simulateQ_map, StateT.run_map] at projected
  exact projected.symm

/-- On the actual good external run, recover the complete original
logical computation and every physical cache field. The unchanged prefix
includes all setup/adversary queries supplied by the caller. -/
theorem original_eq (enough : 32 ≤ bound) (alpha : Outside32 bound → Middle)
    (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (before : OracleComp (byteSpec bound) Before) (after : Before → OracleComp (byteSpec bound) After)
    (good : (observation enough alpha beta flat before after).2.failed = false) :
    (simulateQ (answer alpha beta flat)
      (compile bound enough (MemoizedSuffix.source before after).withQueryLog)).run (empty _ _) =
      ((observation enough alpha beta flat before after).1.1.1,
        (observation enough alpha beta flat before after).2) := by
  have matched := byte_match enough alpha beta flat before after (empty _ _)
    (empty_invariant _ _)
  have projection := logged_projection (answer alpha beta flat)
    (compile bound enough (MemoizedSuffix.program before after)) (empty _ _)
  change (simulateQ (answer alpha beta flat)
      (compile bound enough (MemoizedSuffix.program before after))).run (empty _ _) =
      ((observation enough alpha beta flat before after).1.1,
        (observation enough alpha beta flat before after).2) at projection
  dsimp only at matched
  rw [projection] at matched
  exact matched.2 (matched.1.trans good)

/-- External good/no-causal-bad implies the same original completion
result/cache and no bad event in its full chronological logical history. -/
theorem good_transport (enough : 32 ≤ bound) (alpha : Outside32 bound → Middle)
    (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (before : OracleComp (byteSpec bound) Before) (after : Before → OracleComp (byteSpec bound) After)
    (good : (observation enough alpha beta flat before after).2.failed = false)
    (safe : ¬ CausalBadBound.Bad (unlabel enough (observation enough alpha beta flat before after).1.2)) :
    let original := (simulateQ (answer alpha beta flat)
      (compile bound enough (MemoizedSuffix.source before after).withQueryLog)).run (empty _ _)
    original.2.failed = false ∧ ¬ CausalBadBound.Bad original.1.2 ∧
      original = ((observation enough alpha beta flat before after).1.1.1,
        (observation enough alpha beta flat before after).2) := by
  dsimp only
  rw [original_eq enough alpha beta flat before after good]
  exact ⟨good, fun bad => safe ((bad_iff enough alpha beta flat before after good).mpr bad), rfl⟩

end Byte
end PQSBImprove.Security.MemoizedSuffixExecution
