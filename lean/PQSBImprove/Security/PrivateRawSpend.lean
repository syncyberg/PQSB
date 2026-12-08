/- A private-coin raw client keeps its complete return while the actual
native-P2WSH verifier, address report and single completion are appended.
The external UTXO snapshot is fixed; only the candidate bytes/input index are
selected from the client's result. The same original acceptance bit and a
proved total raw budget enter the good-cache probability reduction. -/
import PQSBImprove.Security.RawCheckedMetadata
import PQSBImprove.Security.PrivateRawReduction

namespace PQSBImprove.Security.PrivateRawSpend
open OracleComp OracleSpec Selection Transaction TypedHashChain ByteDoubleHash
open ByteOracleDomains
open scoped ENNReal

variable {bound : Nat} {Value Result : Type}

/-- Lift only actual byte queries; independent coins remain the left oracle. -/
def route : QueryImpl (byteSpec bound) (OracleComp (unifSpec + byteSpec bound)) :=
  ⟨fun input => (unifSpec + byteSpec bound).query (.inr input)⟩

def lift (client : OracleComp (byteSpec bound) Result) : OracleComp (unifSpec + byteSpec bound) Result :=
  simulateQ route client

@[simp] theorem lift_pure (result : Result) :
    lift (bound := bound) (pure result) = pure result := rfl

theorem lift_query (input : Input bound) (next : Middle → OracleComp (byteSpec bound) Result) :
    lift (liftM ((byteSpec bound).query input) >>= next) =
      (liftM ((unifSpec + byteSpec bound).query (.inr input)) >>= fun value => lift (next value)) := by
  simp only [lift, simulateQ_bind, simulateQ_spec_query, route]
  rfl

theorem lift_budget (client : OracleComp (byteSpec bound) Result) (queries : Nat)
    (bounded : IsTotalQueryBound client queries) :
    IsQueryBoundP (lift client) (fun query => query.isRight) queries := by
  induction client using OracleComp.inductionOn generalizing queries with
  | pure result => trivial
  | query_bind input next ih =>
    rw [lift_query, isQueryBoundP_query_bind_iff]
    exact ⟨by simpa using bounded.1, fun value => ih value (queries - 1) (bounded.2 value)⟩

theorem lift_eval (source : Input bound → Middle) (client : OracleComp (byteSpec bound) Result) :
    simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn source)) (lift client) =
      pure (evalWithAnswerFn (QueryImpl.ofFn source) client) := by
  induction client using OracleComp.inductionOn with
  | pure result => rfl
  | query_bind input next ih =>
    simp only [lift_query, simulateQ_bind, simulateQ_spec_query,
      PrivateQueryBound.forward_flat, pure_bind, evalWithAnswerFn_bind,
      evalWithAnswerFn_liftM_query, QueryImpl.ofFn_apply, ih]

abbrev Outcome (bound : Nat) {Value : Type} (raw : Value → Bytes) (index : Value → Nat) (coins : UtxoSet) :=
  (value : Value) × RawCheckedMetadata.Result bound (raw value) (index value) coins

/-- The completed verification suffix is executed once, on the actual
candidate selected after the original client's private/raw interaction. -/
def complete (large : 4000000 ≤ bound) (terminal : Input bound → Terminal)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (coins : UtxoSet) (raw : Value → Bytes) (index : Value → Nat)
    (client : OracleComp (unifSpec + byteSpec bound) Value) :
    OracleComp (unifSpec + byteSpec bound) (Outcome bound raw index coins) := do
  let value ← client
  let checked ← lift (RawCheckedMetadata.complete large terminal pool first pub pubFits (raw value) (index value) coins)
  pure ⟨value, checked⟩

attribute [local irreducible] RawCheckedMetadata.complete

theorem complete_budget (large : 4000000 ≤ bound) (terminal : Input bound → Terminal)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (coins : UtxoSet) (raw : Value → Bytes) (index : Value → Nat)
    (client : OracleComp (unifSpec + byteSpec bound) Value) (queries : Nat)
    (bounded : IsQueryBoundP client (fun query => query.isRight) queries) :
    IsQueryBoundP (complete large terminal pool first pub pubFits coins raw index client)
      (fun query => query.isRight) (queries + 80068) := by
  apply isQueryBoundP_bind bounded
  intro value _
  apply isQueryBoundP_bind (m := 0)
    (lift_budget _ 80068 (RawCheckedMetadata.complete_budget large terminal pool first pub pubFits
      (raw value) (index value) coins))
  intro checked _
  trivial

theorem complete_eval (large : 4000000 ≤ bound) (tables : FullTables bound)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (coins : UtxoSet) (raw : Value → Bytes) (index : Value → Nat)
    (client : OracleComp (unifSpec + byteSpec bound) Value) :
    simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn tables.1))
      (complete large tables.2 pool first pub pubFits coins raw index client) =
      (fun value => (⟨value, evalWithAnswerFn (QueryImpl.ofFn tables.1)
        (RawCheckedMetadata.complete large tables.2 pool first pub pubFits (raw value) (index value) coins)⟩ :
        Outcome bound raw index coins)) <$>
        simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn tables.1)) client := by
  simp only [complete, simulateQ_bind, lift_eval, pure_bind, simulateQ_pure,
    map_eq_bind_pure_comp, Function.comp_def]

/-- The acceptance bit is exactly the original raw reference predicate on
the same candidate, preserving the original client's private distribution. -/
theorem acceptance_law (large : 4000000 ≤ bound) (tables : FullTables bound)
    (pool : Bytecode.CommitmentPool) {first : Nat} (supported : first ∈ [55, 56, 57, 58])
    (pub : Bytes) (pubFits : pub.length ≤ 75) (coins : UtxoSet)
    (raw : Value → Bytes) (index : Value → Nat) (client : OracleComp (unifSpec + byteSpec bound) Value) :
    (fun result : Outcome bound raw index coins => result.2.1) <$>
      simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn tables.1))
        (complete large tables.2 pool first pub pubFits coins raw index client) =
      (fun value => OracleSoundness.verifyGenerated (OraclePrimitives.algorithms tables) pool first pub
        (raw value) (index value) coins) <$>
          simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn tables.1)) client := by
  rw [complete_eval, Functor.map_map]
  apply congrArg (fun test : Value → Bool =>
    test <$> simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn tables.1)) client)
  funext value
  exact (congrArg Prod.fst (RawCheckedMetadata.complete_eval large tables pool first pub pubFits
    (raw value) (index value) coins)).trans
      (RawCheckedMetadata.acceptance_preserved large tables pool supported pub pubFits (raw value) (index value) coins)

/-- Erasing the observed log restores the same original private execution.
The full log remains in the experiment used for causal exception charges. -/
theorem original_return (client : OracleComp (unifSpec + byteSpec bound) Result) :
    Prod.fst <$> PrivateRawReduction.original client =
      (do let source ← $ᵗ (Input bound → Middle)
          simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn source)) client) := by
  simp only [PrivateRawReduction.original, map_bind, Functor.map_map]
  apply bind_congr
  intro source
  have erased : Prod.fst <$> client.withQueryLog = client := by
    exact loggingOracle.fst_map_run_simulateQ client
  have erase := congrArg (simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn source))) erased
  simpa only [simulateQ_map] using erase

/-- Full observed-game acceptance has the exact original raw reference law,
with the same independently sampled SHA table and the same client coins. -/
theorem observed_acceptance (large : 4000000 ≤ bound) (terminal : Input bound → Terminal)
    (pool : Bytecode.CommitmentPool) {first : Nat} (supported : first ∈ [55, 56, 57, 58])
    (pub : Bytes) (pubFits : pub.length ≤ 75) (coins : UtxoSet)
    (raw : Value → Bytes) (index : Value → Nat) (client : OracleComp (unifSpec + byteSpec bound) Value) :
    (fun result : RawTableReduction.Observation bound (Outcome bound raw index coins) => result.1.2.1) <$>
      PrivateRawReduction.original (complete large terminal pool first pub pubFits coins raw index client) =
      (do let source ← $ᵗ (Input bound → Middle)
          (fun value => OracleSoundness.verifyGenerated (OraclePrimitives.algorithms (source, terminal))
            pool first pub (raw value) (index value) coins) <$>
              simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn source)) client) := by
  have erased := congrArg (Functor.map (fun result : Outcome bound raw index coins => result.2.1))
    (original_return (complete large terminal pool first pub pubFits coins raw index client))
  simp only [Functor.map_map, map_bind] at erased
  rw [erased]
  apply bind_congr
  intro source
  exact acceptance_law large (source, terminal) pool supported pub pubFits coins raw index client

/-- The actual charged spending event transfers with no uncounted verifier
or metadata operations and with its complete original output/log retained. -/
theorem causal_bound (large : 4000000 ≤ bound) (terminal : Input bound → Terminal)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (coins : UtxoSet) (raw : Value → Bytes) (index : Value → Nat)
    (client : OracleComp (unifSpec + byteSpec bound) Value) (queries : Nat)
    (bounded : IsQueryBoundP client (fun query => query.isRight) queries)
    (event : RawTableReduction.Observation bound (Outcome bound raw index coins) → Prop) :
    Pr{let result ← (PrivateRawReduction.original
      (complete large terminal pool first pub pubFits coins raw index client))}[event result] ≤
      Pr{let result ← (PrivateRawReduction.independent (by omega)
        (complete large terminal pool first pub pubFits coins raw index client))}[
          event result.1 ∧ ¬ CausalBadBound.Bad result.1.2 ∧ result.2.failed = false] +
        RawTableReduction.birthday (queries + 80068) + CausalBadBound.charge bound (queries + 80068) :=
  PrivateRawReduction.causal_bound (by omega) _ (queries + 80068)
    (complete_budget large terminal pool first pub pubFits coins raw index client queries bounded) event

end PQSBImprove.Security.PrivateRawSpend
