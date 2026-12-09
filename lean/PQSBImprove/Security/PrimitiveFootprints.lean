/- Upper footprints of the actual charged primitives, including rejection
paths. All signature checks in one transaction share at most four component
digests; each parsed signature contributes at most one further double hash.
These are actual-table footprints, not independent sampled message values. -/
import PQSBImprove.Security.WitnessSignatureReceipts

namespace PQSBImprove.Security.PrimitiveFootprints
open OracleComp OracleSpec Selection Segwit Encoding Transaction Sighash
open TypedHashChain ByteOracleDomains ByteDoubleHash SourceScanTrace WitnessSignatureReceipts

variable {bound : Nat}

def digest (enough : 32 ≤ bound) (tables : FullTables bound) (input : Bytes) : QueryLog (byteSpec bound) :=
  if fits : input.length ≤ bound then digestReceipts enough tables (ofBytes input fits) else []

theorem digest_length (enough : 32 ≤ bound) (tables : FullTables bound) (input : Bytes) :
    (digest enough tables input).length ≤ 2 := by unfold digest; split <;> simp [digestReceipts]

theorem hash256_log (enough : 32 ≤ bound) (tables : FullTables bound) (input : Bytes) :
    rawLog tables (OraclePrimitives.hash256 input) = digest enough tables input := by
  by_cases fits : input.length ≤ bound
  · simp only [digest, dite_eq_left fits, WitnessSignatureReceipts.hash256_log enough tables input fits]
  · simp only [digest, OraclePrimitives.hash256, OraclePrimitives.sha,
      dite_eq_right fits, rawLog_bind, evalWithAnswerFn_pure, rawLog_pure, List.nil_append]

def components (enough : 32 ≤ bound) (tables : FullTables bound) (context : Context) : QueryLog (byteSpec bound) :=
  (ComponentDependencies.inputs context).flatMap (digest enough tables)

theorem components_length (enough : 32 ≤ bound) (tables : FullTables bound) (context : Context) :
    (components enough tables context).length ≤ 8 := by
  have bounded : ∀ inputs : List Bytes, (inputs.flatMap (digest enough tables)).length ≤ inputs.length * 2 := by
    intro inputs
    induction inputs with
    | nil => simp
    | cons input rest ih =>
        have head := digest_length enough tables input
        simp only [List.flatMap_cons, List.length_append, List.length_cons]
        omega
  exact (bounded _).trans (by have := ComponentDependencies.inputs_length context; omega)

theorem component_mem (enough : 32 ≤ bound) (tables : FullTables bound) (context : Context)
    (input : Bytes) (member : input ∈ ComponentDependencies.inputs context) :
    digest enough tables input ⊆ components enough tables context := by
  intro entry present
  exact List.mem_flatMap.mpr ⟨input, member, present⟩

theorem prevouts_footprint (enough : 32 ≤ bound) (tables : FullTables bound) (context : Context) (hashType : UInt8) :
    rawLog tables (OraclePrimitives.prevouts context hashType) ⊆ components enough tables context := by
  unfold OraclePrimitives.prevouts
  split
  · simp only [rawLog_pure, List.nil_subset]
  · rw [hash256_log]
    exact component_mem enough tables context _
      (ComponentDependencies.all_mem_inputs context (by simp [ComponentDependencies.allInputs, ContextBinding.prevoutBytes]))

theorem sequences_footprint (enough : 32 ≤ bound) (tables : FullTables bound) (context : Context) (hashType : UInt8) :
    rawLog tables (OraclePrimitives.sequences context hashType) ⊆ components enough tables context := by
  unfold OraclePrimitives.sequences
  split
  · simp only [rawLog_pure, List.nil_subset]
  · rw [hash256_log]
    exact component_mem enough tables context _
      (ComponentDependencies.all_mem_inputs context (by simp [ComponentDependencies.allInputs, ContextBinding.sequenceBytes]))

theorem outputs_footprint (enough : 32 ≤ bound) (tables : FullTables bound) (context : Context) (hashType : UInt8) :
    rawLog tables (OraclePrimitives.outputs context hashType) ⊆ components enough tables context := by
  unfold OraclePrimitives.outputs
  split
  · simp only [rawLog_pure, List.nil_subset]
  · split
    · cases selected : context.tx.outputs[context.inputIndex.val]? with
      | none => simp only [rawLog_pure, List.nil_subset]
      | some output =>
          rw [hash256_log]
          exact component_mem enough tables context _ (ComponentDependencies.selected_mem_inputs context output selected)
    · rw [hash256_log]
      exact component_mem enough tables context _
        (ComponentDependencies.all_mem_inputs context (by simp [ComponentDependencies.allInputs, ContextBinding.outputBytes]))

theorem preimage_footprint (enough : 32 ≤ bound) (tables : FullTables bound) (context : Context)
    (script : Bytes) (hashType : UInt8) :
    rawLog tables (OraclePrimitives.preimage context script hashType) ⊆ components enough tables context := by
  rw [OraclePrimitives.preimage, rawLog_bind, rawLog_bind, rawLog_bind, rawLog_pure, List.append_nil]
  intro entry present
  rcases List.mem_append.mp present with previous | rest
  · exact prevouts_footprint enough tables context hashType previous
  · rcases List.mem_append.mp rest with sequence | output
    · exact sequences_footprint enough tables context hashType sequence
    · exact outputs_footprint enough tables context hashType output

def message (enough : 32 ≤ bound) (tables : FullTables bound) (context : Context)
    (script : Bytes) (hashType : UInt8) : QueryLog (byteSpec bound) :=
  digest enough tables (Sighash.preimage (OraclePrimitives.algorithms tables).hash256 context script hashType)

theorem message_length (enough : 32 ≤ bound) (tables : FullTables bound) (context : Context)
    (script : Bytes) (hashType : UInt8) : (message enough tables context script hashType).length ≤ 2 :=
  digest_length enough tables _

theorem message_footprint (enough : 32 ≤ bound) (tables : FullTables bound) (context : Context)
    (fits : OraclePrimitives.ComponentFits (bound := bound) context) (script : Bytes) (hashType : UInt8) :
    rawLog tables (OraclePrimitives.message context script hashType) ⊆
      components enough tables context ++ message enough tables context script hashType := by
  rw [OraclePrimitives.message, rawLog_bind, OraclePrimitives.preimage_eval enough tables context fits,
    hash256_log enough]
  intro entry present
  rcases List.mem_append.mp present with component | hashed
  · exact List.mem_append_left _ (preimage_footprint enough tables context script hashType component)
  · exact List.mem_append_right _ hashed

/-- A rejected parse has no message footprint; validly parsed signatures
retain the actual arbitrary hash type even when the range/key check rejects. -/
def signature (enough : 32 ≤ bound) (tables : FullTables bound) (context : Context)
    (script signatureBytes : Bytes) : QueryLog (byteSpec bound) :=
  match parseSignature signatureBytes with
  | none => []
  | some parsed => message enough tables context script parsed.hashType

theorem signature_length (enough : 32 ≤ bound) (tables : FullTables bound) (context : Context)
    (script signatureBytes : Bytes) : (signature enough tables context script signatureBytes).length ≤ 2 := by
  unfold signature
  split
  · simp
  · exact message_length enough tables context script _

/-- All DER/range/point failures are covered. No successful-verification
hypothesis is used to bound the actual verifier's raw queries. -/
theorem verify_footprint (enough : 32 ≤ bound) (tables : FullTables bound) (context : Context)
    (fits : OraclePrimitives.ComponentFits (bound := bound) context) (script signatureBytes pub : Bytes) :
    rawLog tables (OraclePrimitives.verify context script signatureBytes pub) ⊆
      components enough tables context ++ signature enough tables context script signatureBytes := by
  cases parsed : parseSignature signatureBytes with
  | none => simp only [OraclePrimitives.verify, parsed, rawLog_pure, List.nil_subset]
  | some value =>
      cases keyParsed : parsePublicKey pub with
      | none => simp only [OraclePrimitives.verify, parsed, keyParsed, rawLog_pure, List.nil_subset]
      | some key =>
          simp only [OraclePrimitives.verify, parsed, keyParsed, signature]
          split
          · cases decoded : Curve.decodePoint key with
            | none => simp only [OraclePrimitives.verifyParsed, decoded, rawLog_pure, List.nil_subset]
            | some point =>
                simp only [OraclePrimitives.verifyParsed, decoded, rawLog_bind]
                cases hashed : evalWithAnswerFn (QueryImpl.ofFn (liftFull tables))
                    (OraclePrimitives.message context script value.hashType) <;>
                  simp only [rawLog_pure, List.append_nil] <;>
                  exact message_footprint enough tables context fits script value.hashType
          · simp only [rawLog_pure, List.nil_subset]

end PQSBImprove.Security.PrimitiveFootprints
