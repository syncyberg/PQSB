/- Actual checked metadata retains both the accepted Script and charged
component-report receipts. Exact emitted addresses use only the collected
component values; they are not an ambient-hash annotation. ALL-origin
provenance is required only for the nine canonical opening-mode addresses. -/
import PQSBImprove.Security.WitnessMessageReceipts
import PQSBImprove.Security.MetadataComponentReceipts

namespace PQSBImprove.Security.CheckedMetadataReceipts
open OracleComp OracleSpec Selection Segwit Transaction Sighash
open TypedHashChain ByteOracleDomains ByteDoubleHash SourceScanTrace WitnessSignatureReceipts
open CompletionExecution

attribute [local irreducible] fullBytes EffectfulScript.accepts

variable {bound : Nat}

theorem returned_parts (tables : FullTables bound) (context : Context)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (witness : Stack)
    (fits : CanonicalFields.blockBound pool first pub ≤ bound)
    (components : OraclePrimitives.ComponentFits (bound := bound) context) (metadata : Metadata bound)
    (returned : evalWithAnswerFn (QueryImpl.ofFn tables.1)
      (MetadataProgram.checked tables.2 context pool first pub witness fits components) = some metadata) :
    evalWithAnswerFn (QueryImpl.ofFn tables.1)
      (EffectfulScript.accepts (OracleScript.crypto tables.2 context) (fullBytes pool first pub) witness) = true ∧
    evalWithAnswerFn (QueryImpl.ofFn (liftFull tables))
      (MetadataProgram.witnessProgram context pool first pub witness fits components) = some metadata := by
  simp only [MetadataProgram.checked, MetadataProgram.guarded, evalWithAnswerFn_bind] at returned
  cases accepted : evalWithAnswerFn (QueryImpl.ofFn tables.1)
      (EffectfulScript.accepts (OracleScript.crypto tables.2 context) (fullBytes pool first pub) witness) with
  | false => simp only [accepted, Bool.false_eq_true, ite_false, evalWithAnswerFn_pure] at returned; contradiction
  | true =>
    refine ⟨rfl, ?_⟩
    simpa only [accepted, ite_true, OracleScript.compile_eval] using returned

theorem checked_log (tables : FullTables bound) (context : Context)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (witness : Stack)
    (fits : CanonicalFields.blockBound pool first pub ≤ bound)
    (components : OraclePrimitives.ComponentFits (bound := bound) context)
    (accepted : evalWithAnswerFn (QueryImpl.ofFn tables.1)
      (EffectfulScript.accepts (OracleScript.crypto tables.2 context) (fullBytes pool first pub) witness) = true) :
    tableQueryLog (MetadataProgram.checked tables.2 context pool first pub witness fits components) tables.1 =
      tableQueryLog (EffectfulScript.accepts (OracleScript.crypto tables.2 context) (fullBytes pool first pub) witness) tables.1 ++
      rawLog tables (MetadataProgram.witnessProgram context pool first pub witness fits components) := by
  simp only [MetadataProgram.checked, MetadataProgram.guarded, tableQueryLog_bind, accepted, ite_true]
  rfl

/-- Actual report execution fixes the emitted witness addresses to the
same shared-oracle component hashes used by the successful verifier. -/
theorem witness_address (enough : 32 ≤ bound) (tables : FullTables bound) (context : Context)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (witness : Stack)
    (fits : CanonicalFields.blockBound pool first pub ≤ bound)
    (components : OraclePrimitives.ComponentFits (bound := bound) context) (metadata : Metadata bound)
    (returned : evalWithAnswerFn (QueryImpl.ofFn (liftFull tables))
      (MetadataProgram.witnessProgram context pool first pub witness fits components) = some metadata)
    (input : Input bound) (present : input ∈ List.ofFn metadata.witness) :
    ∃ query ∈ WitnessLocality.queries (WitnessTypeExtraction.types witness),
      input = ofBytes (FixedQueries.queryBytes (OraclePrimitives.algorithms tables).hash256 context pool first pub query)
        (CompletionExecution.query_bounded _ context pool first pub fits query) := by
  simp only [MetadataProgram.witnessProgram, MetadataProgram.program, evalWithAnswerFn_map,
    MetadataProgram.collect_eval enough tables _ components, Option.map_some] at returned
  cases Option.some.inj returned
  dsimp only [MetadataProgram.emit] at present
  rw [MetadataProgram.vector_list] at present
  obtain ⟨query, member, same⟩ := List.mem_map.mp present
  refine ⟨query, member, ?_⟩
  rw [← same]
  apply bytes_injective
  simp only [bytes_ofBytes]
  exact ComponentDependencies.preimage_eq (MetadataProgram.component_agree _ context) _ _

/-- Component completion is covered even on accepted non-ALL openings. -/
theorem components (enough : 32 ≤ bound) (tables : FullTables bound) (context : Context)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (witness : Stack)
    (fits : CanonicalFields.blockBound pool first pub ≤ bound)
    (componentFits : OraclePrimitives.ComponentFits (bound := bound) context) (metadata : Metadata bound)
    (returned : evalWithAnswerFn (QueryImpl.ofFn tables.1)
      (MetadataProgram.checked tables.2 context pool first pub witness fits componentFits) = some metadata)
    (input : Input bound) (present : input ∈ metadata.components) :
    digestReceipts enough tables input ⊆
      tableQueryLog (MetadataProgram.checked tables.2 context pool first pub witness fits componentFits) tables.1 := by
  obtain ⟨accepted, reported⟩ := returned_parts tables context pool first pub witness fits componentFits metadata returned
  rw [checked_log tables context pool first pub witness fits componentFits accepted]
  intro entry member
  exact List.mem_append_right _ (MetadataComponentReceipts.witness_components enough tables context
    pool first pub witness fits componentFits metadata reported input present member)

/-- Every actual returned completion address is already present in the
same checked execution. The original checked program and its log are kept. -/
theorem requests (large : 4000000 ≤ bound) (tables : FullTables bound) (context : Context)
    (pool : Bytecode.CommitmentPool) {first : Nat} (supported : first ∈ [55, 56, 57, 58])
    (pub : Bytes) (pubFits : pub.length ≤ 75) (witness : Stack) (bounded : Resources.ItemsBounded witness)
    (fits : CanonicalFields.blockBound pool first pub ≤ bound)
    (componentFits : OraclePrimitives.ComponentFits (bound := bound) context) (metadata : Metadata bound)
    (returned : evalWithAnswerFn (QueryImpl.ofFn tables.1)
      (MetadataProgram.checked tables.2 context pool first pub witness fits componentFits) = some metadata)
    (all : WitnessCallProjection.OpeningsAll witness)
    (input : Input bound) (present : input ∈ metadata.requests) :
    digestReceipts (by omega) tables input ⊆
      tableQueryLog (MetadataProgram.checked tables.2 context pool first pub witness fits componentFits) tables.1 := by
  obtain ⟨accepted, reported⟩ := returned_parts tables context pool first pub witness fits componentFits metadata returned
  rcases List.mem_append.mp present with witnessInput | componentInput
  · obtain ⟨query, member, same⟩ := witness_address (by omega) tables context pool first pub witness fits
      componentFits metadata reported input witnessInput
    subst input
    have covered := WitnessMessageReceipts.accepted large tables context componentFits pool supported pub pubFits
      fits witness bounded accepted all query member
    rw [checked_log tables context pool first pub witness fits componentFits accepted]
    intro entry receipt
    exact List.mem_append_left _ (covered receipt)
  · exact components (by omega) tables context pool first pub witness fits componentFits metadata returned input componentInput

end PQSBImprove.Security.CheckedMetadataReceipts
