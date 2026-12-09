/- Optimize only the original raw-oracle exception budget. The public
102-call guarded suffix dominates actual byte acceptance. On its useful
branch the full old completion, original qualification and logical history
are restored, so all later source/counting budgets remain unchanged. -/
import PQSBImprove.Security.GuardedPostExecution

noncomputable section
namespace PQSBImprove.Security.GuardedRawReduction
open OracleComp OracleSpec Selection Segwit Transaction
open TypedHashChain ByteDoubleHash ByteOracleDomains LazyDoubleHash
open GuardedPostCompletion
open scoped ENNReal

variable {bound : Nat} {Value : Type}
    (large : 4000000 ≤ bound) (terminal : Input bound → Terminal)
    (pool : Value → Bytecode.CommitmentPool) {first : Nat} (supported : first ∈ [55, 56, 57, 58])
    (pub : Bytes) (pubFits : pub.length ≤ 75) (coins : UtxoSet)
    (raw : Value → Bytes) (index : Value → Nat)

noncomputable local instance innerSampler : SampleableType (Middle → Middle) := instSampleableTypePiFintype

include supported in
/-- Every parameter and caller return belongs to the original execution.
Only the public external budget is smaller; the residual is the literal
original verifier/completion observation and all its original safeguards. -/
theorem qualified_bound (client : OracleComp (byteSpec bound) Value)
    (queries : Nat) (bounded : IsTotalQueryBound client queries) (qualifies : Value → Prop) :
    Pr{let table ← $ᵗ (Input bound → Middle)}[
      OracleSoundness.verifyGenerated (OraclePrimitives.algorithms (table, terminal))
        (pool (evalWithAnswerFn (QueryImpl.ofFn table) client)) first pub
        (raw (evalWithAnswerFn (QueryImpl.ofFn table) client))
        (index (evalWithAnswerFn (QueryImpl.ofFn table) client)) coins = true ∧
      qualifies (evalWithAnswerFn (QueryImpl.ofFn table) client)] ≤
    Pr{let result ← RawTableReduction.independent (by omega : 32 ≤ bound) (ordinary large terminal pool first pub pubFits coins raw index client)}[
      result.1.1.2.1 = true ∧ qualifies result.1.1.1 ∧
      ¬ CausalBadBound.Bad result.1.2 ∧ result.2.failed = false] +
      RawTableReduction.birthday (queries + 102) + CausalBadBound.charge bound (queries + 102) := by
  let optimized := GuardedPostCompletion.program large terminal pool first pub pubFits coins raw index client
  let event := fun result : RawTableReduction.Observation bound (GuardedPostCompletion.Result (bound := bound) raw index coins) =>
    Winning coins raw index result.1 ∧ qualifies result.1.1
  have dominated :
      Pr{let table ← $ᵗ (Input bound → Middle)}[
        OracleSoundness.verifyGenerated (OraclePrimitives.algorithms (table, terminal))
          (pool (evalWithAnswerFn (QueryImpl.ofFn table) client)) first pub
          (raw (evalWithAnswerFn (QueryImpl.ofFn table) client))
          (index (evalWithAnswerFn (QueryImpl.ofFn table) client)) coins = true ∧
        qualifies (evalWithAnswerFn (QueryImpl.ofFn table) client)] ≤
      Pr{let table ← $ᵗ (Input bound → Middle)}[event (PrivateQueryBound.observe table optimized)] := by
    apply prEvent_mono
    intro table occurs
    exact GuardedPostCompletion.accepted large terminal pool first pub pubFits coins raw index table supported client
      qualifies occurs.1 occurs.2
  have coupled := RawTableReduction.deterministic_causal_bound (by omega : 32 ≤ bound) optimized (queries + 102)
    (program_bound large terminal pool first pub pubFits coins raw index supported client queries bounded) event
  have restored :
      Pr{let result ← RawTableReduction.independent (by omega : 32 ≤ bound) optimized}[
        event result.1 ∧ ¬ CausalBadBound.Bad result.1.2 ∧ result.2.failed = false] ≤
      Pr{let result ← RawTableReduction.independent (by omega : 32 ≤ bound) (ordinary large terminal pool first pub pubFits coins raw index client)}[
        result.1.1.2.1 = true ∧ qualifies result.1.1.1 ∧
          ¬ CausalBadBound.Bad result.1.2 ∧ result.2.failed = false] := by
    unfold RawTableReduction.independent
    apply prEvent_bind_mono_of_forall_le
    intro alpha
    apply prEvent_bind_mono_of_forall_le
    intro beta
    apply prEvent_bind_mono_of_forall_le
    intro flat
    apply prEvent_pure_le_pure
    intro occurs
    have transfer := GuardedPostExecution.transport large terminal pool first pub pubFits coins raw index
      (by omega : 32 ≤ bound) alpha beta flat client qualifies
    rw [← BytePrivateCompletion.byte_observe] at occurs ⊢
    exact transfer ⟨occurs.1.1, occurs.1.2, occurs.2.1, occurs.2.2⟩
  exact dominated.trans (coupled.trans (add_le_add (add_le_add restored le_rfl) le_rfl))

end PQSBImprove.Security.GuardedRawReduction
