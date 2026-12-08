/- Completed component self-embedding is exposed by an actual external flat
query in the same execution. Both the original result/raw receipt log and
the external private/flat log are retained. Logging adds no queries, and the
28-request completion costs at most 56 raw SHA or external flat accesses.

Only the explicit at-least-157-byte bad-event witness is interpreted as an
outer flat input. This does not flatten exactly32-byte component digests or
prove the later component/owner-alias resampling argument. -/
import PQSBImprove.Security.ComponentCompletion
import PQSBImprove.Security.FlatQueryLog

namespace PQSBImprove.Security.ComponentExposure
open Selection Segwit Transaction TypedHashChain ByteDoubleHash WitnessLocality FlatAgreement
open OracleComp OracleSpec Sighash.ComponentDependencies

/-- The inner log is the real raw SHA transcript; the outer log records
private randomness and actual external flat calls made by its simulator. -/
noncomputable def program {bound : Nat} {Result : Type} (enough : 32 ≤ bound)
    (client : OracleComp (byteSpec bound) Result) (requested : Result → List (Input bound)) :=
  (LazyDoubleHashFlat.program (compile bound enough (shaComplete enough requested client)).withQueryLog).withQueryLog

theorem forget_external_log {bound : Nat} {Result : Type} (enough : 32 ≤ bound)
    (client : OracleComp (byteSpec bound) Result) (requested : Result → List (Input bound)) :
    Prod.fst <$> program enough client requested =
      LazyDoubleHashFlat.program (compile bound enough (shaComplete enough requested client)).withQueryLog :=
  FlatQueryLog.forget_log _

/-- Completion preserves the full original client result for every actual
byte oracle. No success bit or reduced payload replaces that result. -/
theorem original_result {bound : Nat} {Result : Type} (enough : 32 ≤ bound)
    (client : OracleComp (byteSpec bound) Result) (requested : Result → List (Input bound))
    (source : Input bound → Middle) :
    (evalWithAnswerFn (QueryImpl.ofFn (splitTable bound enough source))
      (compile bound enough (shaComplete enough requested client)).withQueryLog).1 =
        evalWithAnswerFn (QueryImpl.ofFn source) client := by
  rw [completed_observations]

theorem flat_budget {bound : Nat} {Result : Type} (enough : 32 ≤ bound)
    (client : OracleComp (byteSpec bound) Result) (requested : Result → List (Input bound))
    (queries : Nat) (bounded : IsTotalQueryBound client queries)
    (length : ∀ result, (requested result).length ≤ 28) :
    IsQueryBoundP (program enough client requested) (fun query => query.isRight) (queries + 56) :=
  FlatQueryLog.program_logged_bound _ _
    (ComponentCompletion.raw_budget enough requested client queries bounded length)

/-- The bad component is a queried cell of this very same flat execution,
not merely a candidate named in a completion list or a raw SHA transcript. -/
theorem selfEmbedding_queried {bound : Nat} {Result : Type} (enough : 32 ≤ bound)
    (client : OracleComp (byteSpec bound) Result) (requested : Result → List (Input bound))
    (source : Input bound → Middle) (table : Outside32 bound → Middle)
    (cache : LazyDoubleHash.Cache (Outside32 bound) Middle)
    (log : QueryLog (LazyDoubleHashFlat.externalSpec (Outside32 bound) Middle))
    (execution : (((evalWithAnswerFn (QueryImpl.ofFn source) client,
        byteReceipts enough (shaComplete enough requested client) source), cache), log) ∈
      support (simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn table)) (program enough client requested)))
    (good : cache.failed = false) (algorithms : OracleSoundness.Algorithms)
    (sameSource : ∀ input, source input = algorithms.sha256 (bytes input))
    (context : Sighash.Context)
    (bounded : ∀ input ∈ allInputs context.tx, input.length ≤ bound)
    (included : ∀ input (member : input ∈ allInputs context.tx), ofBytes input (bounded input member) ∈
      requested (evalWithAnswerFn (QueryImpl.ofFn source) client))
    (bad : Sighash.StableAlternatives.SelfEmbedding algorithms.hash256 context) :
    ∃ input : Outside32 bound,
      bytes input.val ∈ allInputs context.tx ∧
      input.val ∈ requested (evalWithAnswerFn (QueryImpl.ofFn source) client) ∧
      FlatQueryLog.Queried input log ∧
      SelfEmbedding.Embedded (fun outer : Outside32 bound => bytes outer.val) input table ∧
      table input = algorithms.hash256 (bytes input.val) := by
  have projected := FlatQueryLog.simulated_projection (unifFwdAnswerImpl (QueryImpl.ofFn table))
    (LazyDoubleHashFlat.program (compile bound enough (shaComplete enough requested client)).withQueryLog)
    _ execution
  obtain ⟨input, member, selected, embedded, _⟩ := ComponentCompletion.selfEmbedding_receipts enough
    client requested source table cache projected good algorithms sameSource context bounded included bad
  have queried := FlatQueryLog.completed_queried enough client requested source table cache log execution good input selected
  exact ⟨input, member, selected, queried.1, embedded,
    ComponentCompletion.completed_hash256 enough client requested source table cache projected good
      algorithms sameSource input selected⟩

/-- An execution originally recorded without the external log has a
compatible logged execution with exactly the same full result and cache.
This extension is proved from logging semantics, not an extra assumption. -/
theorem external_log_exists {bound : Nat} {Result : Type} (enough : 32 ≤ bound)
    (client : OracleComp (byteSpec bound) Result) (requested : Result → List (Input bound))
    (source : Input bound → Middle) (table : Outside32 bound → Middle)
    (cache : LazyDoubleHash.Cache (Outside32 bound) Middle)
    (execution : ((evalWithAnswerFn (QueryImpl.ofFn source) client,
        byteReceipts enough (shaComplete enough requested client) source), cache) ∈
      support (simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn table))
        (LazyDoubleHashFlat.program (compile bound enough (shaComplete enough requested client)).withQueryLog))) :
    ∃ log, (((evalWithAnswerFn (QueryImpl.ofFn source) client,
        byteReceipts enough (shaComplete enough requested client) source), cache), log) ∈
      support (simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn table)) (program enough client requested)) :=
  FlatQueryLog.simulated_log_exists _ _ _ execution

end PQSBImprove.Security.ComponentExposure
