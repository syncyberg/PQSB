/- A public guarded verifier suffix after the actual caller. Its pool and
candidate are selected from that caller's returned value, before any oracle
factorization. Expected scripts retain the full original completion and
logical receipts; exceptional scripts expose a real two-query collision.
The external budget is uniform, while no exceptional-verifier equality or
security conclusion is assumed. -/
import PQSBImprove.Security.GuardedRawVerifier
import PQSBImprove.Security.MemoizedSuffix

namespace PQSBImprove.Security.GuardedPostCompletion
open OracleComp OracleSpec Selection Segwit Transaction
open TypedHashChain ByteDoubleHash ByteOracleDomains

variable {bound : Nat} {Value : Type}

abbrev Result (raw : Value → Bytes) (index : Value → Nat) (coins : UtxoSet) :=
  (value : Value) × QueryLog (byteSpec bound) ×
    GuardedRawVerifier.Outcome bound (raw value) (index value) coins

variable (large : 4000000 ≤ bound) (terminal : Input bound → Terminal)
    (pool : Value → Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (coins : UtxoSet) (raw : Value → Bytes) (index : Value → Nat)

def program (client : OracleComp (byteSpec bound) Value) :
    OracleComp (byteSpec bound) (Result (bound := bound) raw index coins) := do
  let prior ← client.withQueryLog
  let checked ← GuardedRawVerifier.program large terminal (pool prior.1) first pub pubFits
    (raw prior.1) (index prior.1) coins
  pure ⟨prior.1, prior.2, checked⟩

def ordinary (client : OracleComp (byteSpec bound) Value) :
    OracleComp (byteSpec bound) (DynamicRawSpend.Outcome bound raw index coins) :=
  client >>= DynamicRawSpend.post large terminal pool first pub pubFits coins raw index

/-- The chronological original history is a result of public execution;
no oracle table is supplied to this projection. -/
def logical (result : Result (bound := bound) raw index coins) :
    Option (RawTableReduction.Observation bound (DynamicRawSpend.Outcome bound raw index coins)) :=
  match result.2.2 with
  | .inl observed => some (⟨result.1, observed.1.1⟩, result.2.1 ++ observed.1.2)
  | .inr _ => none

def Winning (result : Result (bound := bound) raw index coins) : Prop :=
  GuardedRawVerifier.Winning result.2.2

attribute [local irreducible] RawCheckedMetadata.complete GuardedRawVerifier.program

theorem program_bound (supported : first ∈ [55, 56, 57, 58])
    (client : OracleComp (byteSpec bound) Value) (queries : Nat)
    (bounded : IsTotalQueryBound client queries) :
    IsTotalQueryBound (program large terminal pool first pub pubFits coins raw index client) (queries + 102) := by
  unfold program
  apply isTotalQueryBound_bind ((isTotalQueryBound_withQueryLog_iff client queries).mpr bounded)
  intro prior
  exact isTotalQueryBound_bind
    (GuardedRawVerifier.program_bound large terminal (pool prior.1) supported pub pubFits (raw prior.1) (index prior.1) coins)
    (n₂ := 0) (fun _ => by trivial)

theorem program_eval (table : Input bound → Middle) (client : OracleComp (byteSpec bound) Value) :
    evalWithAnswerFn (QueryImpl.ofFn table) (program large terminal pool first pub pubFits coins raw index client) =
      let value := evalWithAnswerFn (QueryImpl.ofFn table) client
      ⟨value, tableQueryLog client table, evalWithAnswerFn (QueryImpl.ofFn table)
        (GuardedRawVerifier.program large terminal (pool value) first pub pubFits (raw value) (index value) coins)⟩ := by
  simp only [program, evalWithAnswerFn_bind]
  rw [evalWithAnswerFn_withQueryLog]
  rfl

theorem program_log (table : Input bound → Middle) (client : OracleComp (byteSpec bound) Value) :
    tableQueryLog (program large terminal pool first pub pubFits coins raw index client) table =
      let value := evalWithAnswerFn (QueryImpl.ofFn table) client
      tableQueryLog client table ++ tableQueryLog
        (GuardedRawVerifier.program large terminal (pool value) first pub pubFits (raw value) (index value) coins) table := by
  simp only [program, tableQueryLog, runLog_bind, runLog_withQueryLog, runLog_pure, List.append_nil]
  rw [evalWithAnswerFn_withQueryLog]

theorem ordinary_eval (table : Input bound → Middle) (client : OracleComp (byteSpec bound) Value) :
    evalWithAnswerFn (QueryImpl.ofFn table) (ordinary large terminal pool first pub pubFits coins raw index client) =
      let value := evalWithAnswerFn (QueryImpl.ofFn table) client
      ⟨value, evalWithAnswerFn (QueryImpl.ofFn table)
        (RawCheckedMetadata.complete large terminal (pool value) first pub pubFits (raw value) (index value) coins)⟩ := by
  simp only [ordinary, DynamicRawSpend.post, evalWithAnswerFn_bind, evalWithAnswerFn_map]

theorem ordinary_log (table : Input bound → Middle) (client : OracleComp (byteSpec bound) Value) :
    tableQueryLog (ordinary large terminal pool first pub pubFits coins raw index client) table =
      let value := evalWithAnswerFn (QueryImpl.ofFn table) client
      tableQueryLog client table ++ tableQueryLog
        (RawCheckedMetadata.complete large terminal (pool value) first pub pubFits (raw value) (index value) coins) table := by
  unfold ordinary
  rw [tableQueryLog_bind]
  simp only [DynamicRawSpend.post, tableQueryLog, runLog_map]

theorem value_eq (table : Input bound → Middle) (client : OracleComp (byteSpec bound) Value) :
    (evalWithAnswerFn (QueryImpl.ofFn table) (program large terminal pool first pub pubFits coins raw index client)).1 =
      evalWithAnswerFn (QueryImpl.ofFn table) client := by
  rw [program_eval]

/-- Actual acceptance and any qualification of the caller's output survive
as a winning guarded result. The same dynamically computed pool is used. -/
theorem accepted (table : Input bound → Middle) (supported : first ∈ [55, 56, 57, 58])
    (client : OracleComp (byteSpec bound) Value) (qualifies : Value → Prop)
    (accepted : OracleSoundness.verifyGenerated (OraclePrimitives.algorithms (table, terminal))
      (pool (evalWithAnswerFn (QueryImpl.ofFn table) client)) first pub
      (raw (evalWithAnswerFn (QueryImpl.ofFn table) client)) (index (evalWithAnswerFn (QueryImpl.ofFn table) client)) coins = true)
    (qualified : qualifies (evalWithAnswerFn (QueryImpl.ofFn table) client)) :
    Winning coins raw index (evalWithAnswerFn (QueryImpl.ofFn table)
      (program large terminal pool first pub pubFits coins raw index client)) ∧
      qualifies (evalWithAnswerFn (QueryImpl.ofFn table)
        (program large terminal pool first pub pubFits coins raw index client)).1 := by
  rw [program_eval]
  exact ⟨GuardedRawVerifier.winning_of_accepted large (table, terminal) _ supported pub pubFits _ _ coins accepted, qualified⟩

/-- The exceptional collision occurs in this whole program's actual log,
not merely in a detached verification experiment. -/
theorem exceptional_collision (table : Input bound → Middle) (client : OracleComp (byteSpec bound) Value)
    (exceptional : (evalWithAnswerFn (QueryImpl.ofFn table)
      (program large terminal pool first pub pubFits coins raw index client)).2.2 = .inr true) :
    RawCollisionBound.Collision
      (tableQueryLog (program large terminal pool first pub pubFits coins raw index client) table) := by
  rw [program_eval] at exceptional
  obtain ⟨left, right, value, leftMem, rightMem, different⟩ :=
    GuardedRawVerifier.exceptional_collision large (table, terminal) _ first pub pubFits _ _ coins exceptional
  rw [program_log]
  exact ⟨left, right, value, List.mem_append_right _ leftMem, List.mem_append_right _ rightMem, different⟩

theorem expected_logical (table : Input bound → Middle) (client : OracleComp (byteSpec bound) Value)
    (expected : ExpectedScriptCost.Expected (pool (evalWithAnswerFn (QueryImpl.ofFn table) client)) first pub
      (raw (evalWithAnswerFn (QueryImpl.ofFn table) client)) (index (evalWithAnswerFn (QueryImpl.ofFn table) client)) coins) :
    logical coins raw index (evalWithAnswerFn (QueryImpl.ofFn table)
      (program large terminal pool first pub pubFits coins raw index client)) =
      some (evalWithAnswerFn (QueryImpl.ofFn table) (ordinary large terminal pool first pub pubFits coins raw index client),
        tableQueryLog (ordinary large terminal pool first pub pubFits coins raw index client) table) := by
  rw [program_eval, ordinary_eval, ordinary_log]
  simp only [GuardedRawVerifier.program, expected, ite_true, evalWithAnswerFn_map, logical]
  rw [RawExpectedFootprint.program_eval large (table, terminal)]

/-- Winning without an actual external raw collision forces the expected
byte branch. The rejected arbitrary-script execution is never simulated. -/
theorem winning_expected (table : Input bound → Middle) (client : OracleComp (byteSpec bound) Value)
    (won : Winning coins raw index (evalWithAnswerFn (QueryImpl.ofFn table)
      (program large terminal pool first pub pubFits coins raw index client)))
    (safe : ¬ CausalBadBound.Bad
      (tableQueryLog (program large terminal pool first pub pubFits coins raw index client) table)) :
    ExpectedScriptCost.Expected (pool (evalWithAnswerFn (QueryImpl.ofFn table) client)) first pub
      (raw (evalWithAnswerFn (QueryImpl.ofFn table) client)) (index (evalWithAnswerFn (QueryImpl.ofFn table) client)) coins := by
  by_contra different
  have collided : evalWithAnswerFn (QueryImpl.ofFn table)
      (GuardedRawVerifier.collisionProgram (fullBytes (pool (evalWithAnswerFn (QueryImpl.ofFn table) client)) first pub)
        (raw (evalWithAnswerFn (QueryImpl.ofFn table) client)) (index (evalWithAnswerFn (QueryImpl.ofFn table) client)) coins) = true := by
    unfold Winning at won
    rw [program_eval] at won
    simpa only [GuardedRawVerifier.program, different, ite_false,
      evalWithAnswerFn_map, GuardedRawVerifier.Winning] using won
  have exceptional : (evalWithAnswerFn (QueryImpl.ofFn table)
      (program large terminal pool first pub pubFits coins raw index client)).2.2 = .inr true := by
    rw [program_eval]
    simp only [GuardedRawVerifier.program, different, ite_false, evalWithAnswerFn_map, collided]
  exact safe (Or.inr (exceptional_collision large terminal pool first pub pubFits coins raw index table client exceptional))

/-- Suffix memoization preserves the full original causal event. Prefix
queries remain in place; only repeated suffix receipts are omitted. -/
theorem expected_bad_iff (table : Input bound → Middle) (client : OracleComp (byteSpec bound) Value)
    (expected : ExpectedScriptCost.Expected (pool (evalWithAnswerFn (QueryImpl.ofFn table) client)) first pub
      (raw (evalWithAnswerFn (QueryImpl.ofFn table) client)) (index (evalWithAnswerFn (QueryImpl.ofFn table) client)) coins) :
    CausalBadBound.Bad (tableQueryLog (program large terminal pool first pub pubFits coins raw index client) table) ↔
      CausalBadBound.Bad (tableQueryLog (ordinary large terminal pool first pub pubFits coins raw index client) table) := by
  rw [program_log, ordinary_log]
  simp only [GuardedRawVerifier.program, expected, ite_true, tableQueryLog, runLog_map,
    RawExpectedFootprint.program, MemoizedQueries.publicProgram]
  let suffix := RawCheckedMetadata.complete large terminal (pool (evalWithAnswerFn (QueryImpl.ofFn table) client))
    first pub pubFits (raw (evalWithAnswerFn (QueryImpl.ofFn table) client))
    (index (evalWithAnswerFn (QueryImpl.ofFn table) client)) coins
  change CausalBadBound.Bad (tableQueryLog client table ++
    tableQueryLog (MemoizedQueries.program suffix ∅) table) ↔
    CausalBadBound.Bad (tableQueryLog client table ++ tableQueryLog suffix table)
  rw [MemoizedQueries.program_log suffix table ∅ (by intro input value known; simp at known)]
  exact MemoizedSuffix.bad_suffix table _ _ (fun entry member => PrefixPuzzle.log_answer _ table entry member)

end PQSBImprove.Security.GuardedPostCompletion
