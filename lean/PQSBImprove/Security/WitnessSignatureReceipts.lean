/- Successful literal signature checks query both SHA cells of their actual
BIP143 message. The parsed hash-type byte is preserved, including non-ALL
values. Script call provenance connects these receipts to the same complete
execution. Canonical ALL coverage requires a separate opening-type proof. -/
import PQSBImprove.Security.ScriptVerifyCalls

namespace PQSBImprove.Security.WitnessSignatureReceipts
open OracleComp OracleSpec Selection Encoding Segwit Transaction Sighash
open TypedHashChain ByteOracleDomains ByteDoubleHash SourceScanTrace

variable {bound : Nat}

def digestReceipts (enough : 32 ≤ bound) (tables : FullTables bound) (input : Input bound) : QueryLog (byteSpec bound) :=
  [⟨input, tables.1 input⟩, ⟨encoded enough (tables.1 input), tables.1 (encoded enough (tables.1 input))⟩]

theorem sha_log (tables : FullTables bound) (input : Bytes) (fits : input.length ≤ bound) :
    rawLog tables (OraclePrimitives.sha input) = [⟨ofBytes input fits, tables.1 (ofBytes input fits)⟩] := by
  simp only [OraclePrimitives.sha, dite_eq_left fits, rawLog_map, PublicPatchPreparation.sha_log]

theorem hash256_log (enough : 32 ≤ bound) (tables : FullTables bound) (input : Bytes) (fits : input.length ≤ bound) :
    rawLog tables (OraclePrimitives.hash256 input) = digestReceipts enough tables (ofBytes input fits) := by
  have value : (OraclePrimitives.algorithms tables).sha256 input = tables.1 (ofBytes input fits) := by
    simp only [OraclePrimitives.algorithms, dite_eq_left fits]
  simp only [OraclePrimitives.hash256, rawLog_bind, OraclePrimitives.sha_eval tables input fits,
    sha_log tables input fits, value]
  rw [sha_log tables (List.ofFn (tables.1 (ofBytes input fits))) (by simpa using enough)]
  rfl

theorem message_receipts (enough : 32 ≤ bound) (tables : FullTables bound) (context : Context)
    (components : OraclePrimitives.ComponentFits (bound := bound) context) (script : Bytes)
    (scriptFits : 156 + compactWidth script.length + script.length ≤ bound) (hashType : UInt8) :
    digestReceipts enough tables (ofBytes (Sighash.preimage (OraclePrimitives.algorithms tables).hash256 context script hashType)
      (by simpa only [Sighash.preimage_length] using scriptFits)) ⊆
      rawLog tables (OraclePrimitives.message context script hashType) := by
  rw [OraclePrimitives.message, rawLog_bind, OraclePrimitives.preimage_eval enough tables context components,
    hash256_log enough tables _ (by simpa only [Sighash.preimage_length] using scriptFits)]
  exact List.subset_append_right _ _

/-- The actual successful verifier chooses the parsed hash type. Every
DER, scalar-range and point-decode rejection path is retained. -/
theorem verify_receipts (enough : 32 ≤ bound) (tables : FullTables bound) (context : Context)
    (components : OraclePrimitives.ComponentFits (bound := bound) context) (script signature pub : Bytes)
    (scriptFits : 156 + compactWidth script.length + script.length ≤ bound)
    (verified : evalWithAnswerFn (QueryImpl.ofFn (liftFull tables)) (OraclePrimitives.verify context script signature pub) = true) :
    ∃ parsed, parseSignature signature = some parsed ∧
      digestReceipts enough tables (ofBytes (Sighash.preimage (OraclePrimitives.algorithms tables).hash256 context script parsed.hashType)
        (by simpa only [Sighash.preimage_length] using scriptFits)) ⊆
        rawLog tables (OraclePrimitives.verify context script signature pub) := by
  cases signatureParsed : parseSignature signature with
  | none => simp only [OraclePrimitives.verify, signatureParsed, evalWithAnswerFn_pure, Bool.false_eq_true] at verified
  | some parsed =>
    cases keyParsed : parsePublicKey pub with
    | none => simp only [OraclePrimitives.verify, signatureParsed, keyParsed, evalWithAnswerFn_pure, Bool.false_eq_true] at verified
    | some key =>
      by_cases range : parsed.InRange
      · simp only [OraclePrimitives.verify, signatureParsed, keyParsed, range, ite_true] at verified ⊢
        cases decoded : Curve.decodePoint key with
        | none => simp only [OraclePrimitives.verifyParsed, decoded, evalWithAnswerFn_pure, Bool.false_eq_true] at verified
        | some point =>
          refine ⟨parsed, rfl, ?_⟩
          rw [OraclePrimitives.verifyParsed, decoded, rawLog_bind]
          intro entry present
          exact List.mem_append_left _ (message_receipts enough tables context components script scriptFits parsed.hashType present)
      · simp only [OraclePrimitives.verify, signatureParsed, keyParsed, range, ite_false, evalWithAnswerFn_pure, Bool.false_eq_true] at verified

/-- Actual effectful call-list membership places both raw message receipts
in the same Script execution. No semantic-acceptance-as-cache step occurs. -/
theorem script_receipts (enough : 32 ≤ bound) (tables : FullTables bound) (context : Context)
    (components : OraclePrimitives.ComponentFits (bound := bound) context)
    (whole : Bytes) (witness : Stack) (script signature pub : Bytes)
    (scriptFits : 156 + compactWidth script.length + script.length ≤ bound)
    (called : (script, signature, pub) ∈ ScriptVerifyCalls.scriptCalls
      ((OracleScript.crypto tables.2 context).eval tables.1) whole witness)
    (verified : ((OracleScript.crypto tables.2 context).eval tables.1).verify script signature pub = true) :
    ∃ parsed, parseSignature signature = some parsed ∧
      digestReceipts enough tables (ofBytes (Sighash.preimage (OraclePrimitives.algorithms tables).hash256 context script parsed.hashType)
        (by simpa only [Sighash.preimage_length] using scriptFits)) ⊆
        tableQueryLog (EffectfulScript.accepts (OracleScript.crypto tables.2 context) whole witness) tables.1 := by
  have actual : evalWithAnswerFn (QueryImpl.ofFn (liftFull tables)) (OraclePrimitives.verify context script signature pub) = true := by
    rw [← OracleScript.compile_eval tables.1 tables.2]
    exact verified
  obtain ⟨parsed, parsedEq, receipts⟩ := verify_receipts enough tables context components script signature pub scriptFits actual
  refine ⟨parsed, parsedEq, ?_⟩
  intro entry present
  exact ScriptVerifyCalls.script_coverage (OracleScript.crypto tables.2 context) tables.1 whole witness
    script signature pub called (receipts present)

/-- Bounded interpreter refinement transports the entire actual call list
from the concrete byte verifier, not just its final Boolean. -/
theorem calls_eq (large : 4000000 ≤ bound) (tables : FullTables bound) (context : Context)
    (components : OraclePrimitives.ComponentFits (bound := bound) context)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (witness : Stack) (bounded : Resources.ItemsBounded witness) :
    ScriptVerifyCalls.scriptCalls (OracleScriptRefinement.reference tables context) (fullBytes pool first pub) witness =
      ScriptVerifyCalls.scriptCalls ((OracleScript.crypto tables.2 context).eval tables.1) (fullBytes pool first pub) witness := by
  apply ScriptVerifyCalls.scriptCalls_bounded_eq _ _
    (OracleScriptRefinement.reference_hash_bound tables context)
    (OracleScriptRefinement.hash_eq (by omega) tables context)
  · intro suffix shorter signature key
    exact (OracleScript.verify_eval (by omega) tables context components suffix
      (RawOracleVerifier.preimage_fits (by omega) suffix
        (shorter.trans (Nat.le_of_lt (fullBytes_length_lt pool first pub pubFits)))) signature key).symm
  · exact bounded

end PQSBImprove.Security.WitnessSignatureReceipts
