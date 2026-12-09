/- The unconditional cached part of accepted expected-script completion is
sixteen actual short-mode digests plus at most four reported components.
The remaining nine canonical ALL slots stay explicit. Counts include repeated
addresses; cache preservation does not remove any literal call or log entry. -/
import PQSBImprove.Security.WitnessShortReceipts
import PQSBImprove.Security.MetadataCompletionCache

namespace PQSBImprove.Security.MetadataShortCache
open OracleComp OracleSpec Selection Segwit Transaction Sighash
open TypedHashChain ByteOracleDomains ByteDoubleHash SourceScanTrace WitnessSignatureReceipts
open CompletionExecution LazyDoubleHash DeferredPrivateTables

variable {bound : Nat}

def cachedInputs (metadata : Metadata bound) : List (Input bound) :=
  (List.ofFn metadata.witness).drop 9 ++ metadata.components

def canonicalInputs (metadata : Metadata bound) : List (Input bound) :=
  (List.ofFn metadata.witness).take 9

theorem requests_split (metadata : Metadata bound) :
    metadata.requests = canonicalInputs metadata ++ cachedInputs metadata := by
  simp only [Metadata.requests, canonicalInputs, cachedInputs, ← List.append_assoc, List.take_append_drop]

@[simp] theorem canonical_length (metadata : Metadata bound) : (canonicalInputs metadata).length = 9 := by
  simp [canonicalInputs]

theorem cached_length (metadata : Metadata bound) : (cachedInputs metadata).length ≤ 20 := by
  have bounded := metadata.componentCount
  simp only [cachedInputs, List.length_append, List.length_drop, List.length_ofFn]
  omega

/-- All forty calls remain literal calls; this is an upper bound on the
cached portion, not a replacement bound on the original complete program. -/
theorem cached_budget (enough : 32 ≤ bound) (metadata : Metadata bound) :
    IsTotalQueryBound (MetadataCompletionCache.probe enough (cachedInputs metadata)) 40 := by
  have bounded := (WitnessLocality.probeList_bound (Value := Middle) (cachedInputs metadata)).simulateQ_of_step_le
    (impl := WitnessLocality.shaRoute enough) (fun input => ByteDoubleHash.digest_budget enough input)
  exact bounded.mono (by have := cached_length metadata; omega)

theorem canonical_budget (enough : 32 ≤ bound) (metadata : Metadata bound) :
    IsTotalQueryBound (MetadataCompletionCache.probe enough (canonicalInputs metadata)) 18 := by
  have bounded := (WitnessLocality.probeList_bound (Value := Middle) (canonicalInputs metadata)).simulateQ_of_step_le
    (impl := WitnessLocality.shaRoute enough) (fun input => ByteDoubleHash.digest_budget enough input)
  simpa only [MetadataCompletionCache.probe, canonical_length, Nat.reduceMul] using bounded

private theorem drop_prefix {Value : Type} (front back : List Value) (length : front.length = 9) :
    (front ++ back).drop 9 = back := by rw [← length, List.drop_left]

/-- The actual report's last sixteen witness slots retain their short-mode
identity, rather than merely belonging somewhere in the 25-address list. -/
theorem short_address (enough : 32 ≤ bound) (tables : FullTables bound) (context : Context)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (witness : Stack)
    (fits : CanonicalFields.blockBound pool first pub ≤ bound)
    (components : OraclePrimitives.ComponentFits (bound := bound) context) (metadata : Metadata bound)
    (returned : evalWithAnswerFn (QueryImpl.ofFn (liftFull tables))
      (MetadataProgram.witnessProgram context pool first pub witness fits components) = some metadata)
    (input : Input bound) (present : input ∈ (List.ofFn metadata.witness).drop 9) :
    ∃ query ∈ WitnessShortReceipts.queries (WitnessTypeExtraction.types witness),
      input = ofBytes (FixedQueries.queryBytes (OraclePrimitives.algorithms tables).hash256 context pool first pub query)
        (CompletionExecution.query_bounded _ context pool first pub fits query) := by
  simp only [MetadataProgram.witnessProgram, MetadataProgram.program, evalWithAnswerFn_map,
    MetadataProgram.collect_eval enough tables _ components, Option.map_some] at returned
  cases Option.some.inj returned
  dsimp only [MetadataProgram.emit] at present
  rw [MetadataProgram.vector_list] at present
  simp only [MetadataProgram.addresses, WitnessShortReceipts.completion_split, List.map_append] at present
  have firstLength : ((List.finRange 9).map (fun index =>
      ofBytes (FixedQueries.queryBytes
        (MetadataProgram.stored (OraclePrimitives.algorithms tables).hash256 (ComponentDependencies.inputs context))
        context pool first pub (index, 1))
        (CompletionExecution.query_bounded _ context pool first pub fits (index, 1)))).length = 9 := by simp
  simp only [List.map_map, Function.comp_def] at present
  rw [drop_prefix _ _ firstLength] at present
  obtain ⟨query, member, same⟩ := List.mem_map.mp present
  refine ⟨query, member, ?_⟩
  rw [← same]
  apply bytes_injective
  simp only [bytes_ofBytes]
  exact ComponentDependencies.preimage_eq (MetadataProgram.component_agree _ context) _ _

attribute [local irreducible] MetadataProgram.checked EffectfulScript.accepts fullBytes

/-- The same actual accepted Script/report supplies both SHA receipts for
every unconditional cached slot, without any opening-origin hypothesis. -/
theorem coverage (large : 4000000 ≤ bound) (tables : FullTables bound) (context : Context)
    (pool : Bytecode.CommitmentPool) {first : Nat} (supported : first ∈ [55, 56, 57, 58])
    (pub : Bytes) (pubFits : pub.length ≤ 75) (witness : Stack) (bounded : Resources.ItemsBounded witness)
    (fits : CanonicalFields.blockBound pool first pub ≤ bound)
    (components : OraclePrimitives.ComponentFits (bound := bound) context) (metadata : Metadata bound)
    (returned : evalWithAnswerFn (QueryImpl.ofFn tables.1)
      (MetadataProgram.checked tables.2 context pool first pub witness fits components) = some metadata)
    (input : Input bound) (present : input ∈ cachedInputs metadata) :
    digestReceipts (by omega) tables input ⊆
      tableQueryLog (MetadataProgram.checked tables.2 context pool first pub witness fits components) tables.1 := by
  obtain ⟨accepted, reported⟩ := CheckedMetadataReceipts.returned_parts tables context pool first pub witness fits components metadata returned
  rcases List.mem_append.mp present with short | component
  · obtain ⟨query, member, same⟩ := short_address (by omega) tables context pool first pub witness fits components metadata reported input short
    subst input
    have covered := WitnessShortReceipts.accepted large tables context components pool supported pub pubFits fits witness bounded accepted query member
    rw [CheckedMetadataReceipts.checked_log tables context pool first pub witness fits components accepted]
    intro entry receipt
    exact List.mem_append_left _ (covered receipt)
  · exact CheckedMetadataReceipts.components (by omega) tables context pool first pub witness fits components metadata returned input component

/-- Arbitrary preceding byte queries stay in the same run. Repeating these
at most twenty digest slots preserves the entire actual good final cache. -/
theorem checked (large : 4000000 ≤ bound)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (terminal : Input bound → Terminal) (pre : OracleComp (byteSpec bound) Unit)
    (context : Context) (pool : Bytecode.CommitmentPool) {first : Nat}
    (supported : first ∈ [55, 56, 57, 58]) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (witness : Stack) (bounded : Resources.ItemsBounded witness)
    (fits : CanonicalFields.blockBound pool first pub ≤ bound)
    (components : OraclePrimitives.ComponentFits (bound := bound) context)
    (good : (PrefixCounting.observation alpha beta flat (compile bound (by omega)
      (pre >>= fun _ => MetadataProgram.checked terminal context pool first pub witness fits components)) (empty _ _)).2.failed = false) :
    let whole := pre >>= fun _ => MetadataProgram.checked terminal context pool first pub witness fits components
    let actual := PrefixCounting.observation alpha beta flat (compile bound (by omega) whole) (empty _ _)
    ∀ metadata : Metadata bound, actual.1.1 = some metadata →
    (simulateQ (answer alpha beta flat) (compile bound (by omega)
      (MetadataCompletionCache.probe (by omega) (cachedInputs metadata)))).run actual.2 = ((), actual.2) := by
  dsimp only
  intro metadata returned
  let whole := pre >>= fun _ => MetadataProgram.checked terminal context pool first pub witness fits components
  let actual := PrefixCounting.observation alpha beta flat (compile bound (by omega : 32 ≤ bound) whole) (empty _ _)
  let tables : FullTables bound := (byteSource (by omega : 32 ≤ bound) actual.2, terminal)
  have replayed := byte_replay (by omega : 32 ≤ bound) alpha beta flat whole good
  have reported : evalWithAnswerFn (QueryImpl.ofFn tables.1)
      (MetadataProgram.checked terminal context pool first pub witness fits components) = some metadata := by
    have same := congrArg (fun result => result.1) replayed
    change evalWithAnswerFn (QueryImpl.ofFn tables.1) whole = actual.1.1 at same
    simpa only [whole, evalWithAnswerFn_bind] using same.trans returned
  apply MetadataCompletionCache.cached_after (by omega) alpha beta flat terminal whole good (cachedInputs metadata)
  dsimp only
  intro input member entry receipt
  have included := coverage large tables context pool supported pub pubFits witness bounded fits components metadata reported input member receipt
  rw [tableQueryLog_bind]
  exact List.mem_append_right _ included

end PQSBImprove.Security.MetadataShortCache
