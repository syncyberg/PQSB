/- Successful charged verification constructs its own accepted trace and
address interpretation. One subsequent completion records the same witness
and transaction component inputs, preserving the returned metadata. No valid
trace or metadata interpretation is an input to this executable program. -/
import PQSBImprove.Security.MetadataProgram
import PQSBImprove.Security.OracleScriptRefinement

set_option maxRecDepth 4096

namespace PQSBImprove.Security.CheckedMetadata
open OracleComp OracleSpec Selection Segwit Transaction Sighash
open TypedHashChain ByteOracleDomains ByteDoubleHash CompletionExecution WitnessLocality

variable {bound : Nat}

attribute [local irreducible] fullBytes EffectfulScript.accepts OracleScript.compile
attribute [local irreducible] MetadataProgram.witnessProgram MetadataProgram.guarded

/-- The charged check and reference check agree on the entire fixed program. -/
theorem interpreted_accepts (stackFits : 520 ≤ bound) (tables : FullTables bound) (context : Context)
    (components : OraclePrimitives.ComponentFits (bound := bound) context)
    (pool : Bytecode.CommitmentPool) {first : Nat} (supported : first ∈ [55, 56, 57, 58])
    (pub : Bytes) (pubFits : pub.length ≤ 75)
    (fits : CanonicalFields.blockBound pool first pub ≤ bound)
    (witness : Stack) (bounded : Resources.ItemsBounded witness) :
    Segwit.accepts ((OracleScript.fullCrypto context).eval (liftFull tables)) (fullBytes pool first pub) witness =
      Segwit.accepts (OracleScriptRefinement.reference tables context) (fullBytes pool first pub) witness := by
  have exactCheck := OracleScriptRefinement.accepts_eval stackFits tables context components
    pool supported pub pubFits fits witness bounded
  rw [EffectfulScript.accepts_eval, OracleScript.crypto_eval] at exactCheck
  exact exactCheck

/-- Returning metadata certifies that the very same bounded reference
interpreter accepted the original stack. -/
theorem accepted (stackFits : 520 ≤ bound) (tables : FullTables bound) (context : Context)
    (components : OraclePrimitives.ComponentFits (bound := bound) context)
    (pool : Bytecode.CommitmentPool) {first : Nat} (supported : first ∈ [55, 56, 57, 58])
    (pub : Bytes) (pubFits : pub.length ≤ 75)
    (fits : CanonicalFields.blockBound pool first pub ≤ bound)
    (witness : Stack) (bounded : Resources.ItemsBounded witness) (metadata : Metadata bound)
    (returned : evalWithAnswerFn (QueryImpl.ofFn tables.1)
      (MetadataProgram.checked tables.2 context pool first pub witness fits components) = some metadata) :
    Segwit.accepts (OracleScriptRefinement.reference tables context) (fullBytes pool first pub) witness = true := by
  rw [MetadataProgram.checked_eval,
    interpreted_accepts stackFits tables context components pool supported pub pubFits fits witness bounded] at returned
  split at returned
  · assumption
  · cases returned

/-- The source program receives no trace: a trace with all 33 checks and the
metadata interpretation is recovered from its actual successful return. -/
theorem trace_interprets (stackFits : 520 ≤ bound) (tables : FullTables bound) (context : Context)
    (components : OraclePrimitives.ComponentFits (bound := bound) context)
    (references : Fin 113 → ReferenceOpening) {first : Nat} (supported : first ∈ [55, 56, 57, 58])
    (pub : Bytes) (pubFits : pub.length ≤ 75)
    (fits : CanonicalFields.blockBound (referencePool (OraclePrimitives.algorithms tables).scriptHash references)
      first pub ≤ bound) (witness : Stack) (bounded : Resources.ItemsBounded witness) (metadata : Metadata bound)
    (returned : evalWithAnswerFn (QueryImpl.ofFn tables.1)
      (MetadataProgram.checked tables.2 context (referencePool (OraclePrimitives.algorithms tables).scriptHash references)
        first pub witness fits components) = some metadata) :
    ∃ trace : WitnessTrace,
      trace.Valid ((OraclePrimitives.algorithms tables).environment context)
        (referencePool (OraclePrimitives.algorithms tables).scriptHash references) first pub witness ∧
      metadata.Interprets (OraclePrimitives.algorithms tables) context references first pub trace := by
  have checked := accepted stackFits tables context components _ supported pub pubFits fits witness bounded metadata returned
  obtain ⟨trace, valid⟩ := FixedSoundness.trace
    (secp256k1_full_script_sound (OraclePrimitives.algorithms tables).scriptHash
      (OraclePrimitives.algorithms tables).hash256 context _ supported pub pubFits witness checked)
  exact ⟨trace, valid, MetadataProgram.checked_interprets (by omega) tables context references first pub witness
    trace valid fits components metadata returned⟩

/-- Conversely, reference acceptance cannot silently lose its address report. -/
theorem emits_of_accepted (stackFits : 520 ≤ bound) (tables : FullTables bound) (context : Context)
    (components : OraclePrimitives.ComponentFits (bound := bound) context)
    (references : Fin 113 → ReferenceOpening) {first : Nat} (supported : first ∈ [55, 56, 57, 58])
    (pub : Bytes) (pubFits : pub.length ≤ 75)
    (fits : CanonicalFields.blockBound (referencePool (OraclePrimitives.algorithms tables).scriptHash references)
      first pub ≤ bound) (witness : Stack) (bounded : Resources.ItemsBounded witness)
    (checked : Segwit.accepts (OracleScriptRefinement.reference tables context)
      (fullBytes (referencePool (OraclePrimitives.algorithms tables).scriptHash references) first pub) witness = true) :
    ∃ metadata : Metadata bound,
      evalWithAnswerFn (QueryImpl.ofFn tables.1)
        (MetadataProgram.checked tables.2 context (referencePool (OraclePrimitives.algorithms tables).scriptHash references)
          first pub witness fits components) = some metadata := by
  obtain ⟨trace, valid⟩ := FixedSoundness.trace
    (secp256k1_full_script_sound (OraclePrimitives.algorithms tables).scriptHash
      (OraclePrimitives.algorithms tables).hash256 context _ supported pub pubFits witness checked)
  obtain ⟨metadata, emitted, _⟩ := MetadataProgram.witnessProgram_interprets (by omega) tables context references
    first pub witness trace valid fits components
  refine ⟨metadata, ?_⟩
  rw [MetadataProgram.checked_eval,
    interpreted_accepts stackFits tables context components _ supported pub pubFits fits witness bounded,
    checked]
  exact emitted

/-- Rejection requests nothing; acceptance retains repeated addresses in the
actual 25-witness plus at most four-component list. -/
def requests (result : Option (Metadata bound)) : List (Input bound) :=
  result.toList.flatMap Metadata.requests

theorem requests_bound (result : Option (Metadata bound)) : (requests result).length ≤ 29 := by
  cases result with
  | none => simp [requests]
  | some metadata => simpa [requests] using metadata.requests_length

def complete (enough : 32 ≤ bound) (terminal : Input bound → Terminal) (context : Context)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (witness : Stack)
    (fits : CanonicalFields.blockBound pool first pub ≤ bound)
    (components : OraclePrimitives.ComponentFits (bound := bound) context) :
    OracleComp (byteSpec bound) (Option (Metadata bound)) :=
  shaComplete enough requests (MetadataProgram.checked terminal context pool first pub witness fits components)

/-- All original returned metadata is preserved. The discarded completion
answers are nevertheless genuine logged accesses to the same SHA table. -/
theorem complete_eval (enough : 32 ≤ bound) (tables : FullTables bound) (context : Context)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (witness : Stack)
    (fits : CanonicalFields.blockBound pool first pub ≤ bound)
    (components : OraclePrimitives.ComponentFits (bound := bound) context) :
    evalWithAnswerFn (QueryImpl.ofFn tables.1) (complete enough tables.2 context pool first pub witness fits components) =
      evalWithAnswerFn (QueryImpl.ofFn tables.1)
        (MetadataProgram.checked tables.2 context pool first pub witness fits components) :=
  sha_complete_eval enough requests _ tables.1

theorem complete_budget (enough : 32 ≤ bound) (terminal : Input bound → Terminal) (context : Context)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (witness : Stack)
    (fits : CanonicalFields.blockBound pool first pub ≤ bound)
    (components : OraclePrimitives.ComponentFits (bound := bound) context) :
    IsTotalQueryBound (complete enough terminal context pool first pub witness fits components)
      ((((Segwit.decode (fullBytes pool first pub)).map (EffectfulScript.cost 2 8)).getD 0) + 8 + 58) :=
  ComponentCompletion.completion_bound enough requests
    (MetadataProgram.checked terminal context pool first pub witness fits components) _ 29
    (MetadataProgram.checked_budget terminal context pool first pub witness fits components) requests_bound

/-- Each selected completion input gives the two actual source receipts, with
the second address obtained from this execution's first response. -/
theorem complete_receipts (enough : 32 ≤ bound) (tables : FullTables bound) (context : Context)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (witness : Stack)
    (fits : CanonicalFields.blockBound pool first pub ≤ bound)
    (components : OraclePrimitives.ComponentFits (bound := bound) context) (metadata : Metadata bound)
    (returned : evalWithAnswerFn (QueryImpl.ofFn tables.1)
      (complete enough tables.2 context pool first pub witness fits components) = some metadata)
    (input : Input bound) (selected : input ∈ metadata.requests) :
    ⟨input, tables.1 input⟩ ∈ tableQueryLog (complete enough tables.2 context pool first pub witness fits components) tables.1 ∧
      ⟨encoded enough (tables.1 input), tables.1 (encoded enough (tables.1 input))⟩ ∈
        tableQueryLog (complete enough tables.2 context pool first pub witness fits components) tables.1 := by
  apply ComponentCompletion.completed_receipts enough requests
    (MetadataProgram.checked tables.2 context pool first pub witness fits components) tables.1 input
  rw [complete_eval] at returned
  simpa only [returned, requests, Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil] using selected

/-- A single completed execution supplies the trace, address interpretation
and both raw receipts for every reported witness/component input. -/
theorem complete_evidence (stackFits : 520 ≤ bound) (tables : FullTables bound) (context : Context)
    (components : OraclePrimitives.ComponentFits (bound := bound) context)
    (references : Fin 113 → ReferenceOpening) {first : Nat} (supported : first ∈ [55, 56, 57, 58])
    (pub : Bytes) (pubFits : pub.length ≤ 75)
    (fits : CanonicalFields.blockBound (referencePool (OraclePrimitives.algorithms tables).scriptHash references)
      first pub ≤ bound) (witness : Stack) (bounded : Resources.ItemsBounded witness) (metadata : Metadata bound)
    (returned : evalWithAnswerFn (QueryImpl.ofFn tables.1)
      (complete (by omega) tables.2 context (referencePool (OraclePrimitives.algorithms tables).scriptHash references)
        first pub witness fits components) = some metadata) :
    ∃ trace : WitnessTrace,
      trace.Valid ((OraclePrimitives.algorithms tables).environment context)
        (referencePool (OraclePrimitives.algorithms tables).scriptHash references) first pub witness ∧
      metadata.Interprets (OraclePrimitives.algorithms tables) context references first pub trace ∧
      ∀ input ∈ metadata.requests,
        ⟨input, tables.1 input⟩ ∈ tableQueryLog
          (complete (by omega) tables.2 context (referencePool (OraclePrimitives.algorithms tables).scriptHash references)
            first pub witness fits components) tables.1 ∧
        ⟨encoded (by omega) (tables.1 input), tables.1 (encoded (by omega) (tables.1 input))⟩ ∈ tableQueryLog
          (complete (by omega) tables.2 context (referencePool (OraclePrimitives.algorithms tables).scriptHash references)
            first pub witness fits components) tables.1 := by
  have checked := returned
  rw [complete_eval] at checked
  obtain ⟨trace, valid, interpreted⟩ := trace_interprets stackFits tables context components references supported
    pub pubFits fits witness bounded metadata checked
  exact ⟨trace, valid, interpreted, fun input member => complete_receipts (by omega) tables context _ first pub
    witness fits components metadata returned input member⟩

end PQSBImprove.Security.CheckedMetadata
