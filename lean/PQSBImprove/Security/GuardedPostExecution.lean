/- Recover the original full verifier execution from the actual public
guarded suffix on its good expected branch. Initial physical state and all
logical receipts are retained; no static-table source equality is assumed. -/
import PQSBImprove.Security.GuardedPostCompletion
import PQSBImprove.Security.MemoizedSuffixExecution

namespace PQSBImprove.Security.GuardedPostExecution
open OracleComp OracleSpec Selection Segwit Transaction
open TypedHashChain ByteDoubleHash ByteOracleDomains LazyDoubleHash DeferredPrivateTables
open GuardedPostCompletion

variable {bound : Nat} {Value : Type}
    (large : 4000000 ≤ bound) (terminal : Input bound → Terminal)
    (pool : Value → Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (coins : UtxoSet) (raw : Value → Bytes) (index : Value → Nat)

attribute [local irreducible] RawCheckedMetadata.complete

theorem ordinary_logged (client : OracleComp (byteSpec bound) Value) :
    (ordinary large terminal pool first pub pubFits coins raw index client).withQueryLog =
      (do let prior ← client.withQueryLog
          let checked ← (RawCheckedMetadata.complete large terminal (pool prior.1) first pub pubFits
            (raw prior.1) (index prior.1) coins).withQueryLog
          pure ((⟨prior.1, checked.1⟩ : DynamicRawSpend.Outcome bound raw index coins), prior.2 ++ checked.2)) := by
  simp only [ordinary, DynamicRawSpend.post, map_eq_bind_pure_comp, withQueryLog_bind, withQueryLog_pure,
    bind_assoc, pure_bind, Prod.map_apply, id_eq, Function.comp_def, List.append_nil]

theorem expected_match (enough : 32 ≤ bound) (alpha : Outside32 bound → Middle)
    (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (client : OracleComp (byteSpec bound) Value) (cache : Cache (Outside32 bound) Middle)
    (valid : cache.Invariant) :
    let handler := MemoizedDoubleHash.handler enough alpha beta flat
    let prior := (simulateQ handler client.withQueryLog).run cache
    let original := (simulateQ handler (ordinary large terminal pool first pub pubFits coins raw index client).withQueryLog).run cache
    let optimized := (simulateQ handler (program large terminal pool first pub pubFits coins raw index client)).run cache
    ExpectedScriptCost.Expected (pool prior.1.1) first pub (raw prior.1.1) (index prior.1.1) coins →
      original.2.failed = optimized.2.failed ∧
      (optimized.2.failed = false →
        logical coins raw index optimized.1 = some original.1 ∧ original.2 = optimized.2) := by
  dsimp only
  let handler := MemoizedDoubleHash.handler enough alpha beta flat
  let prior := (simulateQ handler client.withQueryLog).run cache
  let suffix := RawCheckedMetadata.complete large terminal (pool prior.1.1) first pub pubFits
    (raw prior.1.1) (index prior.1.1) coins
  have nextValid := MemoizedSuffixExecution.valid_run (MemoizedDoubleHash.system enough alpha beta flat)
    client.withQueryLog cache valid
  have matched := MemoizedState.public_match (MemoizedDoubleHash.system enough alpha beta flat) suffix prior.2 nextValid
  change ((simulateQ handler suffix.withQueryLog).run prior.2).2.failed =
      ((simulateQ handler (MemoizedQueries.publicProgram suffix)).run prior.2).2.failed ∧
    (((simulateQ handler suffix.withQueryLog).run prior.2).2.failed = false →
      (simulateQ handler suffix.withQueryLog).run prior.2 =
        (((simulateQ handler (MemoizedQueries.publicProgram suffix)).run prior.2).1.1,
         ((simulateQ handler (MemoizedQueries.publicProgram suffix)).run prior.2).2)) at matched
  intro expected
  rw [ordinary_logged]
  simp only [GuardedPostCompletion.program, simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure]
  dsimp only [Bind.bind, Pure.pure]
  change ExpectedScriptCost.Expected (pool prior.1.1) first pub (raw prior.1.1) (index prior.1.1) coins at expected
  dsimp only [prior, handler] at expected
  simp only [GuardedRawVerifier.program, expected, ite_true, simulateQ_map, StateT.run_map,
    RawExpectedFootprint.program]
  dsimp only [Functor.map]
  change ((simulateQ handler suffix.withQueryLog).run prior.2).2.failed =
      ((simulateQ handler (MemoizedQueries.publicProgram suffix)).run prior.2).2.failed ∧ _
  refine ⟨matched.1, fun good => ?_⟩
  have same := matched.2 (matched.1.trans good)
  constructor
  · exact congrArg (fun result => some ((⟨prior.1.1, result.1.1⟩ : DynamicRawSpend.Outcome bound raw index coins),
      prior.1.2 ++ result.1.2)) same.symm
  · exact congrArg Prod.snd same

theorem program_value (enough : 32 ≤ bound) (alpha : Outside32 bound → Middle)
    (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (client : OracleComp (byteSpec bound) Value) (cache : Cache (Outside32 bound) Middle) :
    ((simulateQ (MemoizedDoubleHash.handler enough alpha beta flat)
      (GuardedPostCompletion.program large terminal pool first pub pubFits coins raw index client)).run cache).1.1 =
    ((simulateQ (MemoizedDoubleHash.handler enough alpha beta flat) client.withQueryLog).run cache).1.1 := by
  simp only [GuardedPostCompletion.program, simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure]
  rfl

/-- One actual final good byte execution determines its own static replay. -/
theorem replay {Result : Type} (enough : 32 ≤ bound) (alpha : Outside32 bound → Middle)
    (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (client : OracleComp (byteSpec bound) Result)
    (good : (BytePrivateCompletion.observe (BytePrivateCompletion.byteStep enough alpha beta flat)
      client (empty _ _)).2.failed = false) :
    let actual := BytePrivateCompletion.observe (BytePrivateCompletion.byteStep enough alpha beta flat) client (empty _ _)
    let source := CompletionExecution.byteSource enough actual.2
    (evalWithAnswerFn (QueryImpl.ofFn source) client, tableQueryLog client source) = actual.1 := by
  dsimp only
  have split := BytePrivateCompletion.split_observe enough alpha beta flat client (empty _ _)
  have goodSplit : (PrefixCounting.observation alpha beta flat (compile bound enough client) (empty _ _)).2.failed = false := by
    rw [← split]
    exact good
  have replayed := CompletionExecution.byte_replay enough alpha beta flat client goodSplit
  dsimp only at replayed
  rw [← split] at replayed
  have renamed := congrArg (fun pair => (pair.1, CausalByteHistory.unlabel enough pair.2)) replayed
  simpa only [CausalByteHistory.unlabel_relabel] using renamed

theorem logical_facts (result : GuardedPostCompletion.Result (bound := bound) raw index coins)
    (original : RawTableReduction.Observation bound (DynamicRawSpend.Outcome bound raw index coins))
    (same : logical coins raw index result = some original) :
    original.1.1 = result.1 ∧ (Winning coins raw index result ↔ original.1.2.1 = true) := by
  rcases result with ⟨value, prior, checked⟩
  cases checked with
  | inl reported =>
    simp only [logical, Option.some.injEq] at same
    subst original
    exact ⟨rfl, Iff.rfl⟩
  | inr collided => cases same

/-- The original whole completion, not just its Boolean, survives on the
actual guarded good/no-causal-bad winning path. The qualification can inspect
the complete caller output, including its actual release or no-release. -/
theorem transport (enough : 32 ≤ bound) (alpha : Outside32 bound → Middle)
    (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (client : OracleComp (byteSpec bound) Value) (qualifies : Value → Prop) :
    let guarded := BytePrivateCompletion.observe (BytePrivateCompletion.byteStep enough alpha beta flat)
      (GuardedPostCompletion.program large terminal pool first pub pubFits coins raw index client) (empty _ _)
    let original := BytePrivateCompletion.observe (BytePrivateCompletion.byteStep enough alpha beta flat)
      (ordinary large terminal pool first pub pubFits coins raw index client) (empty _ _)
    Winning coins raw index guarded.1.1 ∧ qualifies guarded.1.1.1 ∧
      ¬ CausalBadBound.Bad guarded.1.2 ∧ guarded.2.failed = false →
    original.1.1.2.1 = true ∧ qualifies original.1.1.1 ∧
      ¬ CausalBadBound.Bad original.1.2 ∧ original.2.failed = false := by
  dsimp only
  let guarded := BytePrivateCompletion.observe (BytePrivateCompletion.byteStep enough alpha beta flat)
    (GuardedPostCompletion.program large terminal pool first pub pubFits coins raw index client) (empty _ _)
  let original := BytePrivateCompletion.observe (BytePrivateCompletion.byteStep enough alpha beta flat)
    (ordinary large terminal pool first pub pubFits coins raw index client) (empty _ _)
  let source := CompletionExecution.byteSource enough guarded.2
  intro occurs
  rcases occurs with ⟨won, qualified, safe, good⟩
  have replayed := replay enough alpha beta flat
    (GuardedPostCompletion.program large terminal pool first pub pubFits coins raw index client) good
  change (evalWithAnswerFn (QueryImpl.ofFn source)
    (GuardedPostCompletion.program large terminal pool first pub pubFits coins raw index client),
    tableQueryLog (GuardedPostCompletion.program large terminal pool first pub pubFits coins raw index client) source) = guarded.1 at replayed
  have returned := congrArg Prod.fst replayed
  have recorded := congrArg Prod.snd replayed
  dsimp only at returned recorded
  have expected := winning_expected large terminal pool first pub pubFits coins raw index source client
    (by rw [returned]; exact won) (by rw [recorded]; exact safe)
  have projection := MemoizedSuffixExecution.logged_projection (MemoizedDoubleHash.handler enough alpha beta flat)
    (GuardedPostCompletion.program large terminal pool first pub pubFits coins raw index client) (empty _ _)
  change (simulateQ (MemoizedDoubleHash.handler enough alpha beta flat)
    (GuardedPostCompletion.program large terminal pool first pub pubFits coins raw index client)).run (empty _ _) =
    (guarded.1.1, guarded.2) at projection
  have priorValue := program_value large terminal pool first pub pubFits coins raw index enough alpha beta flat client (empty _ _)
  rw [projection] at priorValue
  have actualValue := congrArg (fun result : GuardedPostCompletion.Result (bound := bound) raw index coins => result.1) returned
  rw [value_eq] at actualValue
  have expectedRun := expected
  rw [actualValue, priorValue] at expectedRun
  have matched := expected_match large terminal pool first pub pubFits coins raw index enough alpha beta flat client
    (empty _ _) (empty_invariant _ _) expectedRun
  rw [projection] at matched
  have same := matched.2 good
  change logical coins raw index guarded.1.1 = some original.1 ∧ original.2 = guarded.2 at same
  have facts := logical_facts coins raw index guarded.1.1 original.1 same.1
  have logicalEq := expected_logical large terminal pool first pub pubFits coins raw index source client expected
  rw [returned, same.1] at logicalEq
  have oldLog := congrArg Prod.snd (Option.some.inj logicalEq)
  have oldSafe := (expected_bad_iff large terminal pool first pub pubFits coins raw index source client expected).not.mp
    (by rw [recorded]; exact safe)
  refine ⟨facts.2.mp won, ?_, ?_, ?_⟩
  · rw [facts.1]
    exact qualified
  · rw [oldLog]
    exact oldSafe
  · rw [same.2]
    exact good

end PQSBImprove.Security.GuardedPostExecution
