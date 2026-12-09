/- The metadata report queries all concrete mode-dependent components before
returning their addresses. Every component completion pair is therefore an
actual report receipt, regardless of opening hash types or Script acceptance.
This is query coverage, not removal of the repeated completion calls. -/
import PQSBImprove.Security.WitnessSignatureReceipts

namespace PQSBImprove.Security.MetadataComponentReceipts
open OracleComp OracleSpec Selection Segwit Transaction Sighash
open TypedHashChain ByteOracleDomains ByteDoubleHash SourceScanTrace WitnessSignatureReceipts

variable {bound : Nat}

theorem collect_receipts (enough : 32 ≤ bound) (tables : FullTables bound) (inputs : List Bytes)
    (fits : ∀ input ∈ inputs, input.length ≤ bound) (input : Bytes) (present : input ∈ inputs) :
    digestReceipts enough tables (ofBytes input (fits input present)) ⊆
      rawLog tables (MetadataProgram.collect inputs) := by
  induction inputs with
  | nil => simp at present
  | cons head rest ih =>
    rw [MetadataProgram.collect, rawLog_bind, rawLog_bind, rawLog_pure, List.append_nil]
    rcases List.mem_cons.mp present with same | member
    · subst input
      rw [hash256_log enough tables head (fits head (by simp))]
      exact List.subset_append_left _ _
    · intro entry receipt
      exact List.mem_append_right _ (ih (fun value member => fits value (List.mem_cons_of_mem _ member)) member receipt)

theorem program_components (enough : 32 ≤ bound) (tables : FullTables bound) (context : Context)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (types : Fin 8 → UInt8)
    (fits : CanonicalFields.blockBound pool first pub ≤ bound)
    (components : OraclePrimitives.ComponentFits (bound := bound) context)
    (metadata : CompletionExecution.Metadata bound)
    (returned : evalWithAnswerFn (QueryImpl.ofFn (liftFull tables))
      (MetadataProgram.program context pool first pub types fits components) = some metadata)
    (input : Input bound) (present : input ∈ metadata.components) :
    digestReceipts enough tables input ⊆
      rawLog tables (MetadataProgram.program context pool first pub types fits components) := by
  simp only [MetadataProgram.program, evalWithAnswerFn_map,
    MetadataProgram.collect_eval enough tables _ components, Option.map_some] at returned
  cases Option.some.inj returned
  change input ∈ ComponentCompletion.boundedInputs (ComponentDependencies.inputs context) components at present
  obtain ⟨original, _, same⟩ := List.mem_map.mp present
  subst input
  simpa only [MetadataProgram.program, rawLog_map] using
    collect_receipts enough tables (ComponentDependencies.inputs context) components original.val original.property

/-- The raw-witness report has exactly the same component coverage. -/
theorem witness_components (enough : 32 ≤ bound) (tables : FullTables bound) (context : Context)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (witness : Stack)
    (fits : CanonicalFields.blockBound pool first pub ≤ bound)
    (components : OraclePrimitives.ComponentFits (bound := bound) context)
    (metadata : CompletionExecution.Metadata bound)
    (returned : evalWithAnswerFn (QueryImpl.ofFn (liftFull tables))
      (MetadataProgram.witnessProgram context pool first pub witness fits components) = some metadata)
    (input : Input bound) (present : input ∈ metadata.components) :
    digestReceipts enough tables input ⊆
      rawLog tables (MetadataProgram.witnessProgram context pool first pub witness fits components) :=
  program_components enough tables context pool first pub _ fits components metadata returned input present

end PQSBImprove.Security.MetadataComponentReceipts
