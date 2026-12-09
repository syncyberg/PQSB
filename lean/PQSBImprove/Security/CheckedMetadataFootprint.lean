/- A fresh-query footprint for the unchanged expected-script metadata and
completion programs. All sixteen actual short-mode digests and reported
components are already covered after acceptance; only nine canonical ALL
digests need further footprint slots. No ALL constraint is imposed on the
adversary's opening signatures. Logical completion calls remain unchanged. -/
import PQSBImprove.Security.ExpectedScriptFootprint
import PQSBImprove.Security.MetadataShortCache

namespace PQSBImprove.Security.CheckedMetadataFootprint
open OracleComp OracleSpec Selection Segwit Transaction Sighash
open TypedHashChain ByteOracleDomains ByteDoubleHash SourceScanTrace WitnessSignatureReceipts
open CompletionExecution

variable {bound : Nat}

theorem collect_log (enough : 32 ≤ bound) (tables : FullTables bound) (inputs : List Bytes) :
    rawLog tables (MetadataProgram.collect inputs) = inputs.flatMap (PrimitiveFootprints.digest enough tables) := by
  induction inputs with
  | nil => rfl
  | cons input rest ih =>
    simp only [MetadataProgram.collect, rawLog_bind, rawLog_pure, List.append_nil,
      PrimitiveFootprints.hash256_log enough, ih, List.flatMap_cons]

theorem witness_log (enough : 32 ≤ bound) (tables : FullTables bound) (context : Context)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (witness : Stack)
    (fits : CanonicalFields.blockBound pool first pub ≤ bound)
    (components : OraclePrimitives.ComponentFits (bound := bound) context) :
    rawLog tables (MetadataProgram.witnessProgram context pool first pub witness fits components) =
      PrimitiveFootprints.components enough tables context := by
  simp only [MetadataProgram.witnessProgram, MetadataProgram.program, rawLog_map, collect_log enough, PrimitiveFootprints.components]

attribute [local irreducible] fullBytes EffectfulScript.accepts

theorem checked_coverage (enough : 32 ≤ bound) (tables : FullTables bound) (context : Context)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (witness : Stack)
    (fits : CanonicalFields.blockBound pool first pub ≤ bound)
    (components : OraclePrimitives.ComponentFits (bound := bound) context) :
    tableQueryLog (MetadataProgram.checked tables.2 context pool first pub witness fits components) tables.1 ⊆
      ExpectedScriptFootprint.footprint enough tables context (fullBytes pool first pub) witness := by
  simp only [MetadataProgram.checked, MetadataProgram.guarded, tableQueryLog_bind]
  cases accepted : evalWithAnswerFn (QueryImpl.ofFn tables.1)
      (EffectfulScript.accepts (OracleScript.crypto tables.2 context) (fullBytes pool first pub) witness) with
  | false =>
    simpa only [Bool.false_eq_true, ite_false, tableQueryLog_pure, List.append_nil] using
      ExpectedScriptFootprint.coverage enough tables context components (fullBytes pool first pub) witness
  | true =>
    simp only [ite_true]
    intro entry present
    rcases List.mem_append.mp present with script | report
    · exact ExpectedScriptFootprint.coverage enough tables context components (fullBytes pool first pub) witness script
    · have reported : entry ∈ PrimitiveFootprints.components enough tables context := by
        change entry ∈ rawLog tables _ at report
        rwa [witness_log enough] at report
      exact List.mem_append_left _ (List.mem_append_right _ reported)

/-- The exact original 25-plus-component completion list. -/
def requested (result : Option (Metadata bound)) : List (Input bound) :=
  result.toList.flatMap Metadata.requests

def complete (enough : 32 ≤ bound) (terminal : Input bound → Terminal) (context : Context)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (witness : Stack)
    (fits : CanonicalFields.blockBound pool first pub ≤ bound)
    (components : OraclePrimitives.ComponentFits (bound := bound) context) :=
  WitnessLocality.shaComplete enough requested (MetadataProgram.checked terminal context pool first pub witness fits components)

/-- Only the nine canonical slots are added to the upper footprint. -/
def extra (enough : 32 ≤ bound) (tables : FullTables bound) (result : Option (Metadata bound)) :
    QueryLog (byteSpec bound) :=
  result.toList.flatMap fun metadata =>
    (MetadataShortCache.canonicalInputs metadata).flatMap (digestReceipts enough tables)

theorem extra_length (enough : 32 ≤ bound) (tables : FullTables bound) (result : Option (Metadata bound)) :
    (extra enough tables result).length ≤ 18 := by
  have length (inputs : List (Input bound)) : (inputs.flatMap (digestReceipts enough tables)).length = inputs.length * 2 := by
    induction inputs with
    | nil => rfl
    | cons input rest ih => simp only [List.flatMap_cons, List.length_append, digestReceipts,
        List.length_cons, List.length_nil, ih]; omega
  cases result with
  | none => simp [extra]
  | some metadata => simp [extra, length]

def footprint (enough : 32 ≤ bound) (tables : FullTables bound) (context : Context)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (witness : Stack)
    (fits : CanonicalFields.blockBound pool first pub ≤ bound)
    (components : OraclePrimitives.ComponentFits (bound := bound) context) :=
  ExpectedScriptFootprint.footprint enough tables context (fullBytes pool first pub) witness ++
    extra enough tables (evalWithAnswerFn (QueryImpl.ofFn tables.1)
      (MetadataProgram.checked tables.2 context pool first pub witness fits components))

theorem length_le (enough : 32 ≤ bound) (tables : FullTables bound) (context : Context)
    (pool : Bytecode.CommitmentPool) {first : Nat} (supported : first ∈ [55,56,57,58])
    (pub : Bytes) (pubFits : pub.length ≤ 75) (witness : Stack)
    (fits : CanonicalFields.blockBound pool first pub ≤ bound)
    (components : OraclePrimitives.ComponentFits (bound := bound) context) :
    (footprint enough tables context pool first pub witness fits components).length ≤ 100 := by
  have script := ExpectedScriptFootprint.length_le enough tables context pool supported pub pubFits witness
  have extras := extra_length enough tables (evalWithAnswerFn (QueryImpl.ofFn tables.1)
    (MetadataProgram.checked tables.2 context pool first pub witness fits components))
  simp only [footprint, List.length_append]
  omega

theorem coverage (large : 4000000 ≤ bound) (tables : FullTables bound) (context : Context)
    (pool : Bytecode.CommitmentPool) {first : Nat} (supported : first ∈ [55,56,57,58])
    (pub : Bytes) (pubFits : pub.length ≤ 75) (witness : Stack) (bounded : Resources.ItemsBounded witness)
    (fits : CanonicalFields.blockBound pool first pub ≤ bound)
    (components : OraclePrimitives.ComponentFits (bound := bound) context) :
    tableQueryLog (complete (by omega) tables.2 context pool first pub witness fits components) tables.1 ⊆
      footprint (by omega) tables context pool first pub witness fits components := by
  rw [complete, WitnessLocality.sha_complete_log]
  intro entry present
  rcases List.mem_append.mp present with original | completed
  · exact List.mem_append_left _ (checked_coverage (by omega) tables context pool first pub witness fits components original)
  · cases returned : evalWithAnswerFn (QueryImpl.ofFn tables.1)
        (MetadataProgram.checked tables.2 context pool first pub witness fits components) with
    | none => simp only [returned, requested, Option.toList_none, List.flatMap_nil, List.not_mem_nil] at completed
    | some metadata =>
      simp only [returned, requested, Option.toList_some, List.flatMap_cons, List.flatMap_nil,
        List.append_nil] at completed
      obtain ⟨input, member, receipt⟩ := List.mem_flatMap.mp completed
      have actualReceipt : entry ∈ digestReceipts (by omega) tables input := receipt
      rw [MetadataShortCache.requests_split] at member
      rcases List.mem_append.mp member with canonical | cached
      · exact List.mem_append_right _ (by
          simp only [extra, returned, Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil]
          exact List.mem_flatMap.mpr ⟨input, canonical, actualReceipt⟩)
      · have known := MetadataShortCache.coverage large tables context pool supported pub pubFits witness bounded
          fits components metadata returned input cached actualReceipt
        exact List.mem_append_left _ (checked_coverage (by omega) tables context pool first pub witness fits components known)

/-- Public memoization preserves the original metadata and entire logical
SHA transcript. The original completion requests are still executed. -/
def program (enough : 32 ≤ bound) (terminal : Input bound → Terminal) (context : Context)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (witness : Stack)
    (fits : CanonicalFields.blockBound pool first pub ≤ bound)
    (components : OraclePrimitives.ComponentFits (bound := bound) context) :=
  MemoizedQueries.publicProgram (complete enough terminal context pool first pub witness fits components)

theorem program_eval (enough : 32 ≤ bound) (tables : FullTables bound) (context : Context)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (witness : Stack)
    (fits : CanonicalFields.blockBound pool first pub ≤ bound)
    (components : OraclePrimitives.ComponentFits (bound := bound) context) :
    (evalWithAnswerFn (QueryImpl.ofFn tables.1) (program enough tables.2 context pool first pub witness fits components)).1 =
      (evalWithAnswerFn (QueryImpl.ofFn tables.1) (complete enough tables.2 context pool first pub witness fits components),
       tableQueryLog (complete enough tables.2 context pool first pub witness fits components) tables.1) :=
  MemoizedQueries.public_eval _ _

attribute [local irreducible] MetadataProgram.checked complete

/-- The unchanged checked completion has an external 100-query public
implementation on every answer path. No opening ALL assumption is needed. -/
theorem program_bound (large : 4000000 ≤ bound) (terminal : Input bound → Terminal) (context : Context)
    (pool : Bytecode.CommitmentPool) {first : Nat} (supported : first ∈ [55,56,57,58])
    (pub : Bytes) (pubFits : pub.length ≤ 75) (witness : Stack) (bounded : Resources.ItemsBounded witness)
    (fits : CanonicalFields.blockBound pool first pub ≤ bound)
    (components : OraclePrimitives.ComponentFits (bound := bound) context) :
    IsTotalQueryBound (program (by omega) terminal context pool first pub witness fits components) 100 := by
  classical
  apply MemoizedQueries.program_bound_of_footprint
  intro table _
  have covered := coverage large (table, terminal) context pool supported pub pubFits witness bounded fits components
  have size := length_le (by omega) (table, terminal) context pool supported pub pubFits witness fits components
  have included : ((∅ : (byteSpec bound).QueryCache).uncached
      ((tableQueryLog (complete (by omega) terminal context pool first pub witness fits components) table).map Sigma.fst)) ⊆
      ((footprint (by omega) (table, terminal) context pool first pub witness fits components).map Sigma.fst).toFinset := by
    intro input member
    obtain ⟨entry, present, same⟩ := List.mem_map.mp (QueryCache.mem_uncached.mp member).1
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨entry, covered present, same⟩)
  exact (Finset.card_le_card included).trans
    ((List.toFinset_card_le _).trans (by simpa only [List.length_map] using size))

end PQSBImprove.Security.CheckedMetadataFootprint
