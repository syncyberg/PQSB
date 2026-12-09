/- The actual raw verifier and completion retain the opening SHA receipts
proved for the charged Script execution. Parsing, witness extraction and
acceptance are tied to the same original program result, rather than a
separately supplied successful Script execution. -/
import PQSBImprove.Security.WitnessHashReceipts

set_option maxRecDepth 4096
set_option maxHeartbeats 800000

namespace PQSBImprove.Security.WitnessVerifierReceipts
open OracleComp OracleSpec Selection Segwit Transaction Sighash
open TypedHashChain ByteOracleDomains ByteDoubleHash CompletionExecution

variable {bound : Nat} {Value : Type}

attribute [local irreducible] fullBytes EffectfulScript.accepts RawOracleVerifier.generated
  RawOracleVerifier.native RawOracleVerifier.sha RawCheckedMetadata.program RawAcceptedPrefix.complete

/-- The two P2WSH envelope hashes precede the actual generated Script.
Both its returned Boolean and every Script receipt are retained. -/
theorem generated_script (large : 4000000 ≤ bound) (tables : FullTables bound)
    (pool : Bytecode.CommitmentPool) {first : Nat} (supported : first ∈ [55, 56, 57, 58])
    (pub : Bytes) (pubFits : pub.length ≤ 75) (raw : Bytes) (index : Nat) (coins : UtxoSet)
    (prepared : Prepared raw index coins) (found : prepare raw index coins = some prepared)
    (witness : Stack) (wire : prepared.wire = witness.reverse ++ [fullBytes pool first pub])
    (empty : prepared.input.scriptSig = []) (bounded : Resources.ItemsBounded witness)
    (locking : prepared.output.script = p2wsh (OraclePrimitives.algorithms tables).sha256 (fullBytes pool first pub)) :
    evalWithAnswerFn (QueryImpl.ofFn tables.1) (RawOracleVerifier.generated tables.2 pool first pub raw index coins) =
      evalWithAnswerFn (QueryImpl.ofFn tables.1)
        (EffectfulScript.accepts (OracleScript.crypto tables.2 prepared.context) (fullBytes pool first pub) witness) ∧
    tableQueryLog (EffectfulScript.accepts (OracleScript.crypto tables.2 prepared.context) (fullBytes pool first pub) witness) tables.1 ⊆
      tableQueryLog (RawOracleVerifier.generated tables.2 pool first pub raw index coins) tables.1 := by
  have scriptSize : (fullBytes pool first pub).length ≤ 10000 := Nat.le_of_lt (fullBytes_length_lt pool first pub pubFits)
  have scriptFits : (fullBytes pool first pub).length ≤ bound := by omega
  have split := (splitWitness_eq_some_iff prepared.wire (fullBytes pool first pub) witness).mpr wire
  have envelope : RawOracleVerifier.Envelope prepared.input.scriptSig (fullBytes pool first pub) witness :=
    ⟨empty, scriptSize, bounded⟩
  have lock : prepared.output.script = [0, 32] ++ List.ofFn
      ((OraclePrimitives.algorithms tables).sha256 (fullBytes pool first pub)) := locking
  unfold RawOracleVerifier.generated
  rw [Generator.script_eq_fullBytes pool supported pub pubFits]
  simp only [found]
  simp only [evalWithAnswerFn_bind, tableQueryLog_bind, RawOracleVerifier.sha_eval tables _ scriptFits, lock, ite_true]
  unfold RawOracleVerifier.native
  simp only [split, envelope, ite_true]
  simp only [evalWithAnswerFn_bind, tableQueryLog_bind, RawOracleVerifier.sha_eval tables _ scriptFits, ite_true]
  constructor
  · trivial
  · intro entry present
    exact List.mem_append_right _ (List.mem_append_right _ present)

/-- A report that actually came from the completed raw program supplies
the real successful Script run and all eight original opening receipts. -/
theorem completed_opening (large : 4000000 ≤ bound) (tables : FullTables bound)
    (references : Fin 113 → ReferenceOpening) (pool : Bytecode.CommitmentPool)
    (poolEq : pool = referencePool (OraclePrimitives.algorithms tables).scriptHash references)
    {first : Nat} (supported : first ∈ [55, 56, 57, 58]) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (coins : UtxoSet) (candidate : Value → RawAcceptedPrefix.Candidate) (client : OracleComp (byteSpec bound) Value)
    (proof : RawAcceptedPrefix.Evidence tables references first pub coins candidate
      (evalWithAnswerFn (QueryImpl.ofFn tables.1)
        (RawAcceptedPrefix.complete large tables.2 pool first pub pubFits coins candidate client))) (position : Fin 8) :
    BaseClassifierReads.receipt (by omega : 520 ≤ bound) tables (WitnessPayloadDecoder.opening proof.reported.witness position) ∈
      tableQueryLog (RawAcceptedPrefix.complete large tables.2 pool first pub pubFits coins candidate client) tables.1 := by
  subst pool
  let pool := referencePool (OraclePrimitives.algorithms tables).scriptHash references
  have original : evalWithAnswerFn (QueryImpl.ofFn tables.1) client = proof.original :=
    (RawAcceptedPrefix.original_result large tables pool first pub pubFits coins candidate client).symm.trans
      (congrArg Sigma.fst proof.returned)
  have checked : (evalWithAnswerFn (QueryImpl.ofFn tables.1)
      (RawCheckedMetadata.program large tables.2 pool first pub pubFits
        (candidate proof.original).raw (candidate proof.original).index coins)).1 = true := by
    have success := congrArg (fun result : RawAcceptedPrefix.Result bound candidate coins => result.2.1) proof.returned
    have evaluated := congrArg (fun result : RawAcceptedPrefix.Result bound candidate coins => result.2.1)
      ((RawAcceptedPrefix.complete_eval large tables pool first pub pubFits coins candidate client).trans
        (RawAcceptedPrefix.program_eval large tables pool first pub pubFits coins candidate client))
    have checked := evaluated.symm.trans success
    exact (congrArg (fun value : Value =>
      (evalWithAnswerFn (QueryImpl.ofFn tables.1) (RawCheckedMetadata.program large tables.2 pool first pub pubFits
        (candidate value).raw (candidate value).index coins)).1) original).symm.trans checked
  have accepted : evalWithAnswerFn (QueryImpl.ofFn tables.1)
      (RawOracleVerifier.generated tables.2 pool first pub (candidate proof.original).raw (candidate proof.original).index coins) = true := by
    simp only [RawCheckedMetadata.program, evalWithAnswerFn_bind] at checked
    cases result : evalWithAnswerFn (QueryImpl.ofFn tables.1)
      (RawOracleVerifier.generated tables.2 pool first pub (candidate proof.original).raw (candidate proof.original).index coins) with
    | false => simp only [result, Bool.false_eq_true, ite_false, evalWithAnswerFn_pure, Bool.false_eq_true] at checked
    | true => rfl
  have script := generated_script large tables pool supported pub pubFits
    (candidate proof.original).raw (candidate proof.original).index coins proof.reported.prepared proof.prepared
    proof.reported.witness proof.wire proof.scriptSig proof.bounded
    proof.locking
  have receipt := WitnessHashReceipts.opening_receipt large tables proof.reported.prepared.context
    (PreparedComponentBounds.componentFits large proof.reported.prepared) pool supported pub pubFits
    proof.reported.witness proof.bounded (script.1.symm.trans accepted) position
  rw [RawAcceptedPrefix.complete_log, original]
  simp only [RawCheckedMetadata.complete, WitnessLocality.sha_complete_log]
  apply List.mem_append_right
  apply List.mem_append_left
  simp only [RawCheckedMetadata.program, tableQueryLog_bind]
  exact List.mem_append_left _ (script.2 receipt)

end PQSBImprove.Security.WitnessVerifierReceipts
