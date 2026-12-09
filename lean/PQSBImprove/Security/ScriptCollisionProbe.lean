/- Public two-query collision observation for already supplied script
bytes. This does not search for collisions. It reads both exact bounded
inputs and retains their actual receipts; oversized inputs reject. The
same-log collision result will justify a separate raw-verifier branch. -/
import PQSBImprove.Security.RawExpectedFootprint

namespace PQSBImprove.Security.ScriptCollisionProbe
open OracleComp OracleSpec Selection Transaction
open TypedHashChain ByteOracleDomains ByteDoubleHash

variable {bound : Nat}

def pair (left right : Input bound) : OracleComp (byteSpec bound) Bool := do
  let first ← (byteSpec bound).query left
  let second ← (byteSpec bound).query right
  pure (decide (left ≠ right ∧ first = second))

theorem pair_bound (left right : Input bound) : IsTotalQueryBound (pair left right) 2 := by
  apply isTotalQueryBound_bind (n₁ := 1) (n₂ := 1) (by simp [IsTotalQueryBound])
  intro first
  apply isTotalQueryBound_bind (n₁ := 1) (n₂ := 0) (by simp [IsTotalQueryBound])
  intro second
  trivial

theorem pair_eval (table : Input bound → Middle) (left right : Input bound) :
    evalWithAnswerFn (QueryImpl.ofFn table) (pair left right) =
      decide (left ≠ right ∧ table left = table right) := by
  simp only [pair, evalWithAnswerFn_bind, evalWithAnswerFn_liftM_query, QueryImpl.ofFn_apply,
    evalWithAnswerFn_pure]
  rfl

theorem pair_log (table : Input bound → Middle) (left right : Input bound) :
    tableQueryLog (pair left right) table = [⟨left, table left⟩, ⟨right, table right⟩] := by
  simp only [pair, tableQueryLog_bind, tableQueryLog_query,
    tableQueryLog_pure, List.append_nil, List.singleton_append]

theorem pair_collision (table : Input bound → Middle) (left right : Input bound)
    (observed : evalWithAnswerFn (QueryImpl.ofFn table) (pair left right) = true) :
    RawCollisionBound.Collision (tableQueryLog (pair left right) table) := by
  rw [pair_eval, decide_eq_true_eq] at observed
  rw [pair_log]
  refine ⟨left, right, table left, by simp, ?_, observed.1⟩
  rw [observed.2]
  simp

/-- Source bytes are domain-checked before either oracle access. -/
def probe (left right : Bytes) : OracleComp (byteSpec bound) Bool :=
  if leftFits : left.length ≤ bound then
    if rightFits : right.length ≤ bound then pair (ofBytes left leftFits) (ofBytes right rightFits)
    else pure false
  else pure false

theorem probe_bound (left right : Bytes) : IsTotalQueryBound (probe (bound := bound) left right) 2 := by
  unfold probe
  split
  · split
    · exact pair_bound _ _
    · trivial
  · trivial

theorem probe_eval (tables : FullTables bound) (left right : Bytes)
    (leftFits : left.length ≤ bound) (rightFits : right.length ≤ bound) :
    evalWithAnswerFn (QueryImpl.ofFn tables.1) (probe left right) = true ↔
      HashCollision (OraclePrimitives.algorithms tables).sha256 left right := by
  have different : ofBytes left leftFits ≠ ofBytes right rightFits ↔ left ≠ right := by
    constructor
    · intro unequal same
      subst right
      exact unequal rfl
    · intro unequal same
      exact unequal (congrArg bytes same)
  simp only [probe, leftFits, rightFits, dite_true, pair_eval, HashCollision,
    OraclePrimitives.algorithms, different, decide_eq_true_eq]

/-- A true result exposes two distinct queried inputs with the same
actual response in this exact probe's log, rather than an unqueried pair. -/
theorem probe_collision (table : Input bound → Middle) (left right : Bytes)
    (observed : evalWithAnswerFn (QueryImpl.ofFn table) (probe left right) = true) :
    RawCollisionBound.Collision (tableQueryLog (probe left right) table) := by
  unfold probe at observed ⊢
  split
  next leftFits =>
    rw [dite_eq_left leftFits] at observed
    split
    next rightFits =>
      rw [dite_eq_left rightFits] at observed
      exact pair_collision table _ _ observed
    next rightLarge =>
      rw [dite_eq_right rightLarge, evalWithAnswerFn_pure] at observed
      cases observed
  next leftLarge =>
    rw [dite_eq_right leftLarge, evalWithAnswerFn_pure] at observed
    cases observed

end PQSBImprove.Security.ScriptCollisionProbe
