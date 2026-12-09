/- Removing cached repeated queries preserves every first-access prefix's
input set and every actual response receipt. Thus the original causal
prediction and distinct-input collision events are exactly retained in the
public memoizer's external transcript. The chronological logical transcript
is still returned separately and is never replaced by a sorted set. -/
import PQSBImprove.Security.MemoizedQueries
import PQSBImprove.Security.CausalBadBound

namespace PQSBImprove.Security.MemoizedHistory
open OracleComp OracleSpec MemoizedQueries PastInputPrediction

variable {Input Value Result : Type} [DecidableEq Input]

/-- Through-first-access membership is unchanged except for inputs already
present in an explicitly supplied initial memo cache. -/
theorem through_fresh (cache : Cache Input Value) (log : QueryLog (Spec Input Value)) (target : Input)
    (unknown : cache target = none) (input : Input) :
    input ∈ through target (fresh cache log) ↔ input ∈ through target log ∧ cache input = none := by
  induction log generalizing cache with
  | nil => simp [fresh, through]
  | cons entry rest ih =>
    cases known : cache entry.1 with
    | some value =>
      have notTarget : entry.1 ≠ target := by intro same; subst target; rw [known] at unknown; cases unknown
      simp only [fresh, known, through, notTarget, ite_false]
      rw [ih cache unknown]
      by_cases same : input = entry.1
      · subst input
        simp only [List.mem_cons, known, Option.some_ne_none, and_false]
      · simp only [List.mem_cons, same, false_or]
    | none =>
      simp only [fresh, known, through]
      by_cases isTarget : entry.1 = target
      · subst target
        simp only [ite_true, List.mem_singleton]
        constructor
        · intro same; subst input; exact ⟨rfl, known⟩
        · exact And.left
      · simp only [isTarget, ite_false]
        have stillUnknown : (cache.cacheQuery entry.1 entry.2) target = none := by
          rw [QueryCache.cacheQuery_of_ne cache entry.2 (Ne.symm isTarget), unknown]
        simp only [List.mem_cons]
        rw [ih _ stillUnknown]
        by_cases same : input = entry.1
        · subst input
          simp only [true_or, known, and_self]
        · simp only [same, false_or, QueryCache.cacheQuery_of_ne cache entry.2 same]

/-- A static-table transcript gives one value for every occurrence of an
input. First misses therefore preserve the entire receipt membership set. -/
theorem fresh_member (table : Input → Value) (log : QueryLog (Spec Input Value))
    (consistent : ∀ entry ∈ log, entry.2 = table entry.1) (entry : Sigma (Spec Input Value)) :
    entry ∈ fresh ∅ log ↔ entry ∈ log := by
  constructor
  · exact fun present => (fresh_sublist ∅ log).subset present
  · intro present
    have inputPresent : entry.1 ∈ (fresh ∅ log).map Sigma.fst :=
      (fresh_inputs ∅ log entry.1).mpr ⟨List.mem_map.mpr ⟨entry, present, rfl⟩, rfl⟩
    obtain ⟨actual, member, same⟩ := List.mem_map.mp inputPresent
    have valueEq := (consistent actual ((fresh_sublist ∅ log).subset member)).trans
      ((congrArg table same).trans (consistent entry present).symm)
    have entryEq : actual = entry := by
      cases actual; cases entry
      cases same
      cases valueEq
      rfl
    exact entryEq ▸ member

theorem table_member (client : OracleComp (Spec Input Value) Result) (table : Input → Value)
    (entry : Sigma (Spec Input Value)) :
    entry ∈ tableQueryLog (publicProgram client) table ↔ entry ∈ tableQueryLog client table := by
  rw [publicProgram, program_log client table ∅ (by intro input value known; simp at known)]
  exact fresh_member table _ (fun entry member => PrefixPuzzle.log_answer client table entry member) entry

theorem table_through (client : OracleComp (Spec Input Value) Result) (table : Input → Value)
    (target input : Input) :
    input ∈ through target (tableQueryLog (publicProgram client) table) ↔
      input ∈ through target (tableQueryLog client table) := by
  rw [publicProgram, program_log client table ∅ (by intro input value known; simp at known)]
  simpa using through_fresh (∅ : Cache Input Value) (tableQueryLog client table) target rfl input

section Bytes
open Selection TypedHashChain ByteDoubleHash
variable {bound : Nat}

/-- Prediction uses an earlier or current input through the response's
first query. Its actual witness is preserved when repeated reads disappear. -/
theorem prediction_iff (client : OracleComp (byteSpec bound) Result) (table : ByteDoubleHash.Input bound → Middle) :
    PastInputPrediction.Prediction bytes (tableQueryLog (publicProgram client) table) ↔
      PastInputPrediction.Prediction bytes (tableQueryLog client table) := by
  unfold PastInputPrediction.Prediction
  constructor
  · rintro ⟨query, member, prior, earlier, contains⟩
    exact ⟨query, (table_member client table query).mp member, prior,
      (table_through client table query.1 prior).mp earlier, contains⟩
  · rintro ⟨query, member, prior, earlier, contains⟩
    exact ⟨query, (table_member client table query).mpr member, prior,
      (table_through client table query.1 prior).mpr earlier, contains⟩

theorem collision_iff (client : OracleComp (byteSpec bound) Result) (table : ByteDoubleHash.Input bound → Middle) :
    ObservedCompletion.RawCollision (tableQueryLog (publicProgram client) table) ↔
      ObservedCompletion.RawCollision (tableQueryLog client table) := by
  simp only [ObservedCompletion.RawCollision, table_member]

theorem bad_iff (client : OracleComp (byteSpec bound) Result) (table : ByteDoubleHash.Input bound → Middle) :
    CausalBadBound.Bad (tableQueryLog (publicProgram client) table) ↔
      CausalBadBound.Bad (tableQueryLog client table) := by
  rw [CausalBadBound.Bad, CausalBadBound.Bad, prediction_iff, collision_iff]

/-- The original full logical history is charged by the proved external
query budget of the public memoizer. This is still the original uniform
bounded byte-SHA table experiment, with no concrete-hash claim. -/
theorem bad_bound (client : OracleComp (byteSpec bound) Result) (queries : Nat)
    (bounded : IsTotalQueryBound (publicProgram client) queries) :
    Pr{let table ← $ᵗ (ByteDoubleHash.Input bound → Middle)}[
      CausalBadBound.Bad (tableQueryLog client table)] ≤ CausalBadBound.charge bound queries := by
  have comparison := CausalBadBound.deterministic_bound (publicProgram client) queries bounded
  simpa only [bad_iff] using comparison

end Bytes
end PQSBImprove.Security.MemoizedHistory
