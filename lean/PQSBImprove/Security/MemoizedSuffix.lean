/- Memoize only an answer-dependent suffix, leaving every preceding query
unchanged. Both the complete logical history and the actual external
history retain the same first-access input sets and response membership
under the actual table law. No selector equality follows merely from
deleting repeated receipts; this module preserves the explicit causal
prediction/collision events and the complete returned logical history. -/
import PQSBImprove.Security.MemoizedHistory

namespace PQSBImprove.Security.MemoizedSuffix
open OracleComp OracleSpec MemoizedQueries PastInputPrediction

variable {Input Value Before After : Type} [DecidableEq Input]

/-- The unchanged prefix may contain a previous occurrence of the target.
Only the suffix starts a new, empty public memo cache. -/
theorem through_suffix (before after : QueryLog (Spec Input Value)) (target input : Input) :
    input ∈ through target (before ++ fresh ∅ after) ↔
      input ∈ through target (before ++ after) := by
  induction before with
  | nil => simpa using
      MemoizedHistory.through_fresh (∅ : Cache Input Value) after target rfl input
  | cons entry rest ih =>
      simp only [List.cons_append, through]
      by_cases same : entry.1 = target
      · simp only [same, ite_true]
      · simp only [same, ite_false, List.mem_cons, ih]

theorem member_suffix (table : Input → Value) (before after : QueryLog (Spec Input Value))
    (consistent : ∀ entry ∈ after, entry.2 = table entry.1) (entry : Sigma (Spec Input Value)) :
    entry ∈ before ++ fresh ∅ after ↔ entry ∈ before ++ after := by
  simp only [List.mem_append, MemoizedHistory.fresh_member table after consistent]

/-- The original source retains the complete prephase result. Its suffix
may use that result, so no fixed or independently sampled suffix is assumed. -/
def source (before : OracleComp (Spec Input Value) Before)
    (after : Before → OracleComp (Spec Input Value) After) : OracleComp (Spec Input Value) (Before × After) := do
  let first ← before
  let second ← after first
  pure (first, second)

/-- Only the suffix is memoized. Logging the prephase does not change its
queries; all original logical receipts remain in the returned history. -/
def program (before : OracleComp (Spec Input Value) Before)
    (after : Before → OracleComp (Spec Input Value) After) :
    OracleComp (Spec Input Value) (((Before × After) × QueryLog (Spec Input Value)) × Cache Input Value) := do
  let first ← before.withQueryLog
  let second ← publicProgram (after first.1)
  pure (((first.1, second.1.1), first.2 ++ second.1.2), second.2)

omit [DecidableEq Input] in
theorem source_log (before : OracleComp (Spec Input Value) Before)
    (after : Before → OracleComp (Spec Input Value) After) (table : Input → Value) :
    tableQueryLog (source before after) table = tableQueryLog before table ++
      tableQueryLog (after (evalWithAnswerFn (QueryImpl.ofFn table) before)) table := by
  simp only [source, tableQueryLog, runLog_bind, runLog_pure, List.append_nil]

theorem program_eval (before : OracleComp (Spec Input Value) Before)
    (after : Before → OracleComp (Spec Input Value) After) (table : Input → Value) :
    (evalWithAnswerFn (QueryImpl.ofFn table) (program before after)).1 =
      (evalWithAnswerFn (QueryImpl.ofFn table) (source before after),
        tableQueryLog (source before after) table) := by
  rw [source_log]
  simp only [program, evalWithAnswerFn_bind, evalWithAnswerFn_withQueryLog,
    publicProgram, MemoizedQueries.program_eval _ table ∅ (by intro input value known; simp at known),
    evalWithAnswerFn_pure, source]
  rfl

theorem program_log (before : OracleComp (Spec Input Value) Before)
    (after : Before → OracleComp (Spec Input Value) After) (table : Input → Value) :
    tableQueryLog (program before after) table = tableQueryLog before table ++
      fresh ∅ (tableQueryLog (after (evalWithAnswerFn (QueryImpl.ofFn table) before)) table) := by
  simp only [program, tableQueryLog, runLog_bind, runLog_pure, List.append_nil,
    runLog_withQueryLog, evalWithAnswerFn_withQueryLog]
  change tableQueryLog before table ++ tableQueryLog (publicProgram
    (after (evalWithAnswerFn (QueryImpl.ofFn table) before))) table = _
  rw [publicProgram,
    MemoizedQueries.program_log _ table ∅ (by intro input value known; simp at known)]
  rfl

theorem table_member (before : OracleComp (Spec Input Value) Before)
    (after : Before → OracleComp (Spec Input Value) After) (table : Input → Value)
    (entry : Sigma (Spec Input Value)) :
    entry ∈ tableQueryLog (program before after) table ↔
      entry ∈ tableQueryLog (source before after) table := by
  rw [program_log, source_log]
  exact member_suffix table _ _ (fun entry member => PrefixPuzzle.log_answer _ table entry member) entry

theorem table_through (before : OracleComp (Spec Input Value) Before)
    (after : Before → OracleComp (Spec Input Value) After) (table : Input → Value)
    (target input : Input) :
    input ∈ through target (tableQueryLog (program before after) table) ↔
      input ∈ through target (tableQueryLog (source before after) table) := by
  rw [program_log, source_log]
  exact through_suffix _ _ target input

theorem program_bound (before : OracleComp (Spec Input Value) Before)
    (after : Before → OracleComp (Spec Input Value) After) (pre post : Nat)
    (preBound : IsTotalQueryBound before pre)
    (postBound : ∀ value, IsTotalQueryBound (publicProgram (after value)) post) :
    IsTotalQueryBound (program before after) (pre + post) := by
  unfold program
  refine isTotalQueryBound_bind ?_ (fun value => ?_)
  · exact (isTotalQueryBound_withQueryLog_iff before pre).mpr preBound
  · simpa only [bind_pure_comp, IsTotalQueryBound, isQueryBound_map_iff] using postBound value.1

section Bytes
open Selection TypedHashChain ByteDoubleHash
variable {bound : Nat}

theorem prediction_suffix (table : ByteDoubleHash.Input bound → Middle)
    (before after : QueryLog (byteSpec bound))
    (consistent : ∀ entry ∈ after, entry.2 = table entry.1) :
    PastInputPrediction.Prediction bytes (before ++ fresh ∅ after) ↔
      PastInputPrediction.Prediction bytes (before ++ after) := by
  unfold PastInputPrediction.Prediction
  constructor
  · rintro ⟨query, member, prior, earlier, contains⟩
    exact ⟨query, (member_suffix table before after consistent query).mp member, prior,
      (through_suffix before after query.1 prior).mp earlier, contains⟩
  · rintro ⟨query, member, prior, earlier, contains⟩
    exact ⟨query, (member_suffix table before after consistent query).mpr member, prior,
      (through_suffix before after query.1 prior).mpr earlier, contains⟩

theorem collision_suffix (table : ByteDoubleHash.Input bound → Middle)
    (before after : QueryLog (byteSpec bound))
    (consistent : ∀ entry ∈ after, entry.2 = table entry.1) :
    ObservedCompletion.RawCollision (before ++ fresh ∅ after) ↔
      ObservedCompletion.RawCollision (before ++ after) := by
  simp only [ObservedCompletion.RawCollision, member_suffix table before after consistent]

/-- The unchanged prefix needs no independent consistency premise. Only
the suffix's repeated answers are replaced, using their actual table law. -/
theorem bad_suffix (table : ByteDoubleHash.Input bound → Middle)
    (before after : QueryLog (byteSpec bound))
    (consistent : ∀ entry ∈ after, entry.2 = table entry.1) :
    CausalBadBound.Bad (before ++ fresh ∅ after) ↔ CausalBadBound.Bad (before ++ after) := by
  rw [CausalBadBound.Bad, CausalBadBound.Bad, prediction_suffix table before after consistent,
    collision_suffix table before after consistent]

theorem prediction_iff (before : OracleComp (byteSpec bound) Before)
    (after : Before → OracleComp (byteSpec bound) After) (table : ByteDoubleHash.Input bound → Middle) :
    PastInputPrediction.Prediction bytes (tableQueryLog (program before after) table) ↔
      PastInputPrediction.Prediction bytes (tableQueryLog (source before after) table) := by
  unfold PastInputPrediction.Prediction
  constructor
  · rintro ⟨query, member, prior, earlier, contains⟩
    exact ⟨query, (table_member before after table query).mp member, prior,
      (table_through before after table query.1 prior).mp earlier, contains⟩
  · rintro ⟨query, member, prior, earlier, contains⟩
    exact ⟨query, (table_member before after table query).mpr member, prior,
      (table_through before after table query.1 prior).mpr earlier, contains⟩

theorem collision_iff (before : OracleComp (byteSpec bound) Before)
    (after : Before → OracleComp (byteSpec bound) After) (table : ByteDoubleHash.Input bound → Middle) :
    ObservedCompletion.RawCollision (tableQueryLog (program before after) table) ↔
      ObservedCompletion.RawCollision (tableQueryLog (source before after) table) := by
  simp only [ObservedCompletion.RawCollision, table_member]

theorem bad_iff (before : OracleComp (byteSpec bound) Before)
    (after : Before → OracleComp (byteSpec bound) After) (table : ByteDoubleHash.Input bound → Middle) :
    CausalBadBound.Bad (tableQueryLog (program before after) table) ↔
      CausalBadBound.Bad (tableQueryLog (source before after) table) := by
  rw [CausalBadBound.Bad, CausalBadBound.Bad, prediction_iff, collision_iff]

theorem bad_bound (before : OracleComp (byteSpec bound) Before)
    (after : Before → OracleComp (byteSpec bound) After) (queries : Nat)
    (bounded : IsTotalQueryBound (program before after) queries) :
    Pr{let table ← $ᵗ (ByteDoubleHash.Input bound → Middle)}[
      CausalBadBound.Bad (tableQueryLog (source before after) table)] ≤ CausalBadBound.charge bound queries := by
  simpa only [bad_iff] using CausalBadBound.deterministic_bound (program before after) queries bounded

end Bytes
end PQSBImprove.Security.MemoizedSuffix
