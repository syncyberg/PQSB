/- A public byte branch before arbitrary witness Script execution. The
expected branch preserves the complete original result/log through the
proved memoizer. The different-script branch only probes the two supplied
script hashes and reports a same-run collision. This has a uniform102
external budget; it is an event-dominating reduction, not equality with
the original verifier on the exceptional branch or a final security bound. -/
import PQSBImprove.Security.ScriptCollisionProbe

namespace PQSBImprove.Security.GuardedRawVerifier
open OracleComp OracleSpec Selection Segwit Transaction Sighash
open TypedHashChain ByteOracleDomains ByteDoubleHash

variable {bound : Nat}

abbrev Observed (bound : Nat) (raw : Bytes) (index : Nat) (coins : UtxoSet) :=
  ((RawCheckedMetadata.Result bound raw index coins × QueryLog (byteSpec bound)) ×
    (byteSpec bound).QueryCache)

abbrev Outcome (bound : Nat) (raw : Bytes) (index : Nat) (coins : UtxoSet) :=
  Sum (Observed bound raw index coins) Bool

/-- This branch reads no arbitrary Script opcodes or transaction messages. -/
def collisionProgram (expected raw : Bytes) (index : Nat) (coins : UtxoSet) :
    OracleComp (byteSpec bound) Bool :=
  match prepare raw index coins with
  | none => pure false
  | some prepared => match splitWitness prepared.wire with
    | none => pure false
    | some (script, _) => ScriptCollisionProbe.probe expected script

theorem collision_bound (expected raw : Bytes) (index : Nat) (coins : UtxoSet) :
    IsTotalQueryBound (collisionProgram (bound := bound) expected raw index coins) 2 := by
  unfold collisionProgram
  cases prepare raw index coins with
  | none => trivial
  | some prepared =>
      dsimp only
      cases splitWitness prepared.wire with
      | none => trivial
      | some pair => exact ScriptCollisionProbe.probe_bound _ _

theorem collision_sound (table : Input bound → Middle) (expected raw : Bytes) (index : Nat) (coins : UtxoSet)
    (observed : evalWithAnswerFn (QueryImpl.ofFn table) (collisionProgram expected raw index coins) = true) :
    RawCollisionBound.Collision (tableQueryLog (collisionProgram expected raw index coins) table) := by
  unfold collisionProgram at observed ⊢
  cases found : prepare raw index coins with
  | none => simp only [found, evalWithAnswerFn_pure] at observed; cases observed
  | some prepared =>
      simp only [found] at observed ⊢
      cases split : splitWitness prepared.wire with
      | none => simp only [split, evalWithAnswerFn_pure] at observed; cases observed
      | some pair =>
          simp only [split] at observed ⊢
          exact ScriptCollisionProbe.probe_collision table _ _ observed

theorem collision_at (tables : FullTables bound) (expected raw : Bytes) (index : Nat) (coins : UtxoSet)
    (prepared : Prepared raw index coins) (found : prepare raw index coins = some prepared)
    (script : Bytes) (witness : Stack) (split : splitWitness prepared.wire = some (script, witness))
    (expectedFits : expected.length ≤ bound) (scriptFits : script.length ≤ bound)
    (collision : HashCollision (OraclePrimitives.algorithms tables).sha256 expected script) :
    evalWithAnswerFn (QueryImpl.ofFn tables.1) (collisionProgram expected raw index coins) = true := by
  simp only [collisionProgram, found, split]
  exact (ScriptCollisionProbe.probe_eval tables expected script expectedFits scriptFits).mpr collision

attribute [local irreducible] RawExpectedFootprint.program RawCheckedMetadata.complete
  fullBytes collisionProgram

/-- The predicate has a proved executable byte test; it consults no hash
table. Both branches retain their own real oracle effects. -/
def program (large : 4000000 ≤ bound) (terminal : Input bound → Terminal)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (raw : Bytes) (index : Nat) (coins : UtxoSet) : OracleComp (byteSpec bound) (Outcome bound raw index coins) :=
  if ExpectedScriptCost.Expected pool first pub raw index coins then
    Sum.inl <$> RawExpectedFootprint.program large terminal pool first pub pubFits raw index coins
  else Sum.inr <$> collisionProgram (fullBytes pool first pub) raw index coins

theorem program_bound (large : 4000000 ≤ bound) (terminal : Input bound → Terminal)
    (pool : Bytecode.CommitmentPool) {first : Nat} (supported : first ∈ [55, 56, 57, 58])
    (pub : Bytes) (pubFits : pub.length ≤ 75) (raw : Bytes) (index : Nat) (coins : UtxoSet) :
    IsTotalQueryBound (program large terminal pool first pub pubFits raw index coins) 102 := by
  unfold program
  split
  next expected =>
    exact (isQueryBound_map_iff _ _ _ _ _).mpr
      (RawExpectedFootprint.program_bound large terminal pool supported pub pubFits raw index coins expected)
  next different =>
    exact (isQueryBound_map_iff _ _ _ _ _).mpr
      ((collision_bound (bound := bound) (fullBytes pool first pub) raw index coins).mono (by omega))

def observations {raw : Bytes} {index : Nat} {coins : UtxoSet} :
    Outcome bound raw index coins → Option (RawCheckedMetadata.Result bound raw index coins × QueryLog (byteSpec bound))
  | .inl actual => some actual.1
  | .inr _ => none

theorem expected_observations (large : 4000000 ≤ bound) (tables : FullTables bound)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (raw : Bytes) (index : Nat) (coins : UtxoSet)
    (expected : ExpectedScriptCost.Expected pool first pub raw index coins) :
    observations (evalWithAnswerFn (QueryImpl.ofFn tables.1)
      (program large tables.2 pool first pub pubFits raw index coins)) =
      some (evalWithAnswerFn (QueryImpl.ofFn tables.1)
        (RawCheckedMetadata.complete large tables.2 pool first pub pubFits raw index coins),
        tableQueryLog (RawCheckedMetadata.complete large tables.2 pool first pub pubFits raw index coins) tables.1) := by
  simp only [program, expected, ite_true, evalWithAnswerFn_map, observations,
    RawExpectedFootprint.program_eval]

def Winning {raw : Bytes} {index : Nat} {coins : UtxoSet} : Outcome bound raw index coins → Prop
  | .inl actual => actual.1.1.1 = true
  | .inr collided => collided = true

theorem expected_winning (large : 4000000 ≤ bound) (tables : FullTables bound)
    (pool : Bytecode.CommitmentPool) {first : Nat} (supported : first ∈ [55, 56, 57, 58])
    (pub : Bytes) (pubFits : pub.length ≤ 75) (raw : Bytes) (index : Nat) (coins : UtxoSet)
    (expected : ExpectedScriptCost.Expected pool first pub raw index coins) :
    Winning (evalWithAnswerFn (QueryImpl.ofFn tables.1)
      (program large tables.2 pool first pub pubFits raw index coins)) ↔
      OracleSoundness.verifyGenerated (OraclePrimitives.algorithms tables) pool first pub raw index coins = true := by
  simp only [program, expected, ite_true, evalWithAnswerFn_map, Winning,
    RawExpectedFootprint.program_eval, RawCheckedMetadata.complete_eval,
    RawCheckedMetadata.acceptance_preserved large tables pool supported pub pubFits raw index coins]

/-- Original acceptance with different witness bytes forces this short
public probe to succeed. Script-size bounds come from actual acceptance,
not from a trusted input size or an arbitrary reported collision. -/
theorem different_accepted (large : 4000000 ≤ bound) (tables : FullTables bound)
    (pool : Bytecode.CommitmentPool) {first : Nat} (supported : first ∈ [55, 56, 57, 58])
    (pub : Bytes) (pubFits : pub.length ≤ 75) (raw : Bytes) (index : Nat) (coins : UtxoSet)
    (different : ¬ ExpectedScriptCost.Expected pool first pub raw index coins)
    (accepted : OracleSoundness.verifyGenerated (OraclePrimitives.algorithms tables) pool first pub raw index coins = true) :
    evalWithAnswerFn (QueryImpl.ofFn tables.1)
      (collisionProgram (fullBytes pool first pub) raw index coins) = true := by
  obtain ⟨prepared, found, script, witness, wire, collision⟩ :=
    (ExpectedScriptCost.accepted_expected_or_collision tables pool supported pub pubFits raw index coins accepted).resolve_left different
  have split := (splitWitness_eq_some_iff prepared.wire script witness).mpr wire
  have verified := accepted
  rw [OracleSoundness.verifyGenerated_eq_verify _ _ supported pub pubFits raw index coins] at verified
  change verifyPQSB _ _ _ _ _ _ _ _ _ = true at verified
  simp only [verifyPQSB, found, Bool.and_eq_true] at verified
  have native := verified.2
  simp only [verifyNative, split, Bool.and_eq_true, decide_eq_true_eq] at native
  have scriptBound := native.1.2.2.1
  have expectedBound := fullBytes_length_lt pool first pub pubFits
  exact collision_at tables (fullBytes pool first pub) raw index coins prepared found script witness split
    (by omega) (by omega) collision

/-- The uniform-budget public program dominates the actual acceptance
event, preserving acceptance or emitting a queried collision alternative. -/
theorem winning_of_accepted (large : 4000000 ≤ bound) (tables : FullTables bound)
    (pool : Bytecode.CommitmentPool) {first : Nat} (supported : first ∈ [55, 56, 57, 58])
    (pub : Bytes) (pubFits : pub.length ≤ 75) (raw : Bytes) (index : Nat) (coins : UtxoSet)
    (accepted : OracleSoundness.verifyGenerated (OraclePrimitives.algorithms tables) pool first pub raw index coins = true) :
    Winning (evalWithAnswerFn (QueryImpl.ofFn tables.1)
      (program large tables.2 pool first pub pubFits raw index coins)) := by
  by_cases expected : ExpectedScriptCost.Expected pool first pub raw index coins
  · exact (expected_winning large tables pool supported pub pubFits raw index coins expected).mpr accepted
  · simp only [program, expected, ite_false, evalWithAnswerFn_map, Winning]
    exact different_accepted large tables pool supported pub pubFits raw index coins expected accepted

/-- A reported exceptional win has actual distinct-input SHA receipts in
this guarded program's own external log. -/
theorem exceptional_collision (large : 4000000 ≤ bound) (tables : FullTables bound)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (raw : Bytes) (index : Nat) (coins : UtxoSet)
    (observed : evalWithAnswerFn (QueryImpl.ofFn tables.1)
      (program large tables.2 pool first pub pubFits raw index coins) = .inr true) :
    RawCollisionBound.Collision
      (tableQueryLog (program large tables.2 pool first pub pubFits raw index coins) tables.1) := by
  unfold program at observed ⊢
  split
  next expected =>
    rw [ite_eq_left expected, evalWithAnswerFn_map] at observed
    cases observed
  next different =>
    rw [ite_eq_right different, evalWithAnswerFn_map] at observed
    have collided := Sum.inr.inj observed
    simp only [tableQueryLog, runLog_map]
    exact collision_sound tables.1 (fullBytes pool first pub) raw index coins collided

end PQSBImprove.Security.GuardedRawVerifier
