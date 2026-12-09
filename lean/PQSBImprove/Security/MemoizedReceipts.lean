/- Actual good lazy execution of the public memoizer recovers one shared
byte source for its returned logical log and external first-miss receipts.
Prediction and collision equivalence therefore applies to the actual run,
not just independently evaluated static transcripts. -/
import PQSBImprove.Security.MemoizedDoubleHash
import PQSBImprove.Security.MemoizedHistory

namespace PQSBImprove.Security.MemoizedReceipts
open OracleComp OracleSpec Selection TypedHashChain ByteDoubleHash
open LazyDoubleHash DeferredPrivateTables CompletionExecution CausalByteHistory

variable {bound : Nat} {Result : Type}

def observation (enough : 32 ≤ bound) (alpha : Outside32 bound → Middle)
    (beta : Middle → Middle) (flat : Outside32 bound → Middle) (client : OracleComp (byteSpec bound) Result) :=
  PrefixCounting.observation alpha beta flat
    (ByteDoubleHash.compile bound enough (MemoizedQueries.publicProgram client)) (empty _ _)

/-- The actual recovered final source gives the original result and all
logical receipts, and separately the shorter actual external receipt log. -/
theorem replay (enough : 32 ≤ bound) (alpha : Outside32 bound → Middle)
    (beta : Middle → Middle) (flat : Outside32 bound → Middle) (client : OracleComp (byteSpec bound) Result)
    (good : (observation enough alpha beta flat client).2.failed = false) :
    let actual := observation enough alpha beta flat client
    let source := byteSource enough actual.2
    actual.1.1.1 = (evalWithAnswerFn (QueryImpl.ofFn source) client, tableQueryLog client source) ∧
      unlabel enough actual.1.2 = tableQueryLog (MemoizedQueries.publicProgram client) source := by
  dsimp only
  let actual := observation enough alpha beta flat client
  let source := byteSource enough actual.2
  have recovered := byte_replay enough alpha beta flat (MemoizedQueries.publicProgram client) good
  change (evalWithAnswerFn (QueryImpl.ofFn source) (MemoizedQueries.publicProgram client),
      relabel enough (tableQueryLog (MemoizedQueries.publicProgram client) source)) = actual.1 at recovered
  constructor
  · exact (congrArg (fun value => value.1) (congrArg Prod.fst recovered)).symm.trans
      (MemoizedQueries.public_eval client source)
  · have external := congrArg (fun pair => unlabel enough pair.2) recovered
    rw [unlabel_relabel] at external
    exact external.symm

/-- External queries are exactly first misses of the same returned logical
history, preserving their order and actual values. -/
theorem external (enough : 32 ≤ bound) (alpha : Outside32 bound → Middle)
    (beta : Middle → Middle) (flat : Outside32 bound → Middle) (client : OracleComp (byteSpec bound) Result)
    (good : (observation enough alpha beta flat client).2.failed = false) :
    let actual := observation enough alpha beta flat client
    unlabel enough actual.1.2 = MemoizedQueries.fresh ∅ actual.1.1.1.2 := by
  have same := replay enough alpha beta flat client good
  dsimp only at same ⊢
  rw [same.2, MemoizedQueries.publicProgram, MemoizedQueries.program_log client _ ∅
    (by intro input value known; simp at known), same.1]

theorem member_iff (enough : 32 ≤ bound) (alpha : Outside32 bound → Middle)
    (beta : Middle → Middle) (flat : Outside32 bound → Middle) (client : OracleComp (byteSpec bound) Result)
    (good : (observation enough alpha beta flat client).2.failed = false) (entry : Sigma (byteSpec bound)) :
    let actual := observation enough alpha beta flat client
    entry ∈ unlabel enough actual.1.2 ↔ entry ∈ actual.1.1.1.2 := by
  have same := replay enough alpha beta flat client good
  dsimp only at same ⊢
  rw [same.1, same.2]
  exact MemoizedHistory.table_member client _ entry

/-- The causal good/bad test sees exactly the same event in the original
logical history and the actual external raw query log. -/
theorem bad_iff (enough : 32 ≤ bound) (alpha : Outside32 bound → Middle)
    (beta : Middle → Middle) (flat : Outside32 bound → Middle) (client : OracleComp (byteSpec bound) Result)
    (good : (observation enough alpha beta flat client).2.failed = false) :
    let actual := observation enough alpha beta flat client
    CausalBadBound.Bad (unlabel enough actual.1.2) ↔ CausalBadBound.Bad actual.1.1.1.2 := by
  have same := replay enough alpha beta flat client good
  dsimp only at same ⊢
  rw [same.1, same.2]
  exact MemoizedHistory.bad_iff client _

end PQSBImprove.Security.MemoizedReceipts
