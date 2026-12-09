/- Actual SHA receipts for the eight accepted opening slots. The pure
selection proof is connected to the charged interpreter's exact hash calls;
all bounded-domain and separator-context conditions come from the executed
script and witness. Semantic validity alone is not used as cache evidence. -/
import PQSBImprove.Security.ScriptHashCalls

namespace PQSBImprove.Security.WitnessHashReceipts
open OracleComp OracleSpec Selection Segwit Transaction Sighash
open TypedHashChain ByteOracleDomains ByteDoubleHash SourceScanTrace

variable {bound : Nat}

/-- A successful bounded HASH160 invokes SHA at exactly its input bytes. -/
theorem hash_receipt (_enough : 32 ≤ bound) (tables : FullTables bound) (context : Context)
    (input : Bytes) (fits : input.length ≤ bound) :
    (⟨ofBytes input fits, tables.1 (ofBytes input fits)⟩ : Sigma (byteSpec bound)) ∈
      tableQueryLog ((OracleScript.crypto tables.2 context).hash true input) tables.1 := by
  change _ ∈ rawLog tables (OraclePrimitives.hashBytes true input)
  simp only [OraclePrimitives.hashBytes, rawLog_map, OraclePrimitives.scriptHash, ite_true,
    rawLog_bind, OraclePrimitives.sha, dite_eq_left fits, rawLog_map, PublicPatchPreparation.sha_log]
  exact List.mem_append_left _ List.mem_cons_self

/-- The call-list refinement retains all actual intermediate stack states. -/
theorem calls_eq (large : 4000000 ≤ bound) (tables : FullTables bound) (context : Context)
    (components : OraclePrimitives.ComponentFits (bound := bound) context)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (witness : Stack) (bounded : Resources.ItemsBounded witness) :
    ScriptHashCalls.scriptCalls (OracleScriptRefinement.reference tables context) (fullBytes pool first pub) witness =
      ScriptHashCalls.scriptCalls ((OracleScript.crypto tables.2 context).eval tables.1) (fullBytes pool first pub) witness := by
  apply ScriptHashCalls.scriptCalls_bounded_eq _ _
    (OracleScriptRefinement.reference_hash_bound tables context)
    (OracleScriptRefinement.hash_eq (by omega) tables context)
  · intro suffix shorter signature key
    exact (OracleScript.verify_eval (by omega) tables context components suffix
      (RawOracleVerifier.preimage_fits (by omega) suffix
        (shorter.trans (Nat.le_of_lt (fullBytes_length_lt pool first pub pubFits)))) signature key).symm
  · exact bounded

/-- Every opening SHA is a literal receipt of the actual effectful Script
execution, including arbitrary 32-byte opening values. -/
theorem opening_receipt (large : 4000000 ≤ bound) (tables : FullTables bound) (context : Context)
    (components : OraclePrimitives.ComponentFits (bound := bound) context)
    (pool : Bytecode.CommitmentPool) {first : Nat} (supported : first ∈ [55, 56, 57, 58])
    (pub : Bytes) (pubFits : pub.length ≤ 75) (witness : Stack) (bounded : Resources.ItemsBounded witness)
    (accepted : evalWithAnswerFn (QueryImpl.ofFn tables.1)
      (EffectfulScript.accepts (OracleScript.crypto tables.2 context) (fullBytes pool first pub) witness) = true)
    (index : Fin 8) :
    BaseClassifierReads.receipt (by omega : 520 ≤ bound) tables (WitnessPayloadDecoder.opening witness index) ∈
      tableQueryLog (EffectfulScript.accepts (OracleScript.crypto tables.2 context) (fullBytes pool first pub) witness) tables.1 := by
  let backend := ((OraclePrimitives.algorithms tables).environment context).backend
  have referenceAccepted := (RawOracleVerifier.accepts_eval (by omega) tables context components
    (fullBytes pool first pub) (Nat.le_of_lt (fullBytes_length_lt pool first pub pubFits)) witness bounded).symm.trans accepted
  obtain ⟨input, atSlot, called⟩ := ScriptHashCalls.opening_called (OracleScriptRefinement.reference tables context)
    backend.hash_size backend.key_length pool supported pub pubFits witness referenceAccepted index
  rw [calls_eq large tables context components pool first pub pubFits witness bounded] at called
  have coverage := ScriptHashCalls.script_coverage (OracleScript.crypto tables.2 context) tables.1
    (fullBytes pool first pub) witness true input called
  have fits : input.length ≤ 520 := bounded input (List.mem_of_getElem? atSlot)
  have bytesEq : bytes (WitnessPayloadDecoder.opening witness index) = input :=
    WitnessPayloadDecoder.slot_bytes witness _ input atSlot fits
  have same : widen (by omega : 520 ≤ bound) (WitnessPayloadDecoder.opening witness index) =
      ofBytes input (fits.trans (by omega : 520 ≤ bound)) :=
    bytes_injective bound (by simp only [widen, bytes_ofBytes, bytesEq])
  rw [BaseClassifierReads.receipt, same]
  exact coverage (hash_receipt (by omega) tables context input (fits.trans (by omega)))

end PQSBImprove.Security.WitnessHashReceipts
