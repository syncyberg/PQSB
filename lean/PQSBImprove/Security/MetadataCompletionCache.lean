/- Repeating proved completion receipts preserves every field of the actual
good cache. An arbitrary earlier byte program remains in the same execution.
All repeated calls and chronological logs remain; no query-budget reduction
is inferred from this cache equality. The 25-message branch requires proved
ALL provenance, whereas report components are already covered unconditionally. -/
import PQSBImprove.Security.CheckedMetadataReceipts

namespace PQSBImprove.Security.MetadataCompletionCache
open OracleComp OracleSpec Selection Segwit Transaction Sighash
open TypedHashChain ByteOracleDomains ByteDoubleHash LazyDoubleHash DeferredPrivateTables
open CompletionExecution WitnessLocality WitnessSignatureReceipts

variable {bound : Nat}

def probe (enough : 32 ≤ bound) (inputs : List (Input bound)) : OracleComp (byteSpec bound) Unit :=
  simulateQ (shaRoute enough) (probeList inputs)

/-- Generic same-execution cache preservation for any covered digest list.
Coverage is a receipt statement, not a semantic validity assertion. -/
theorem cached_after {Result : Type} (enough : 32 ≤ bound)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (terminal : Input bound → Terminal) (client : OracleComp (byteSpec bound) Result)
    (good : (PrefixCounting.observation alpha beta flat (compile bound enough client) (empty _ _)).2.failed = false)
    (inputs : List (Input bound))
    (coverage : let actual := PrefixCounting.observation alpha beta flat (compile bound enough client) (empty _ _)
      let tables : FullTables bound := (byteSource enough actual.2, terminal)
      ∀ input ∈ inputs, digestReceipts enough tables input ⊆ tableQueryLog client tables.1) :
    let actual := PrefixCounting.observation alpha beta flat (compile bound enough client) (empty _ _)
    (simulateQ (answer alpha beta flat) (compile bound enough (probe enough inputs))).run actual.2 =
      ((), actual.2) := by
  dsimp only at coverage ⊢
  let actual := PrefixCounting.observation alpha beta flat (compile bound enough client) (empty _ _)
  let source := byteSource enough actual.2
  have supported := (InnerSelector.table_facts alpha beta flat (compile bound enough client)).1
  have recorded := CausalAliases.actual_cached flat (compile bound enough client) actual supported good
  have execution := supported
  rw [LazyDoubleHashFlat.program, FlatAgreement.fixed_run] at execution
  have invariant := (FlatAgreement.run_facts flat (compile bound enough client).withQueryLog
    (empty (Outside32 bound) Middle) (empty_invariant _ _) (FlatAgreement.consistent_empty flat) actual execution).1
  have replayed := byte_replay enough alpha beta flat client good
  change (evalWithAnswerFn (QueryImpl.ofFn source) client,
    CausalByteHistory.relabel enough (tableQueryLog client source)) = actual.1 at replayed
  have replay := PublicPatchPreparation.cached_program alpha beta flat actual.2 (invariant good)
    (splitTable bound enough source) (compile bound enough (probe enough inputs))
  refine (replay ?_).trans ?_
  · intro entry present
    rw [compile_log] at present
    obtain ⟨original, present, same⟩ := List.mem_map.mp present
    rw [show tableQueryLog (probe enough inputs) source = inputs.flatMap (fun input =>
        digestReceipts enough (source, terminal) input) from sha_probe_log enough inputs source] at present
    obtain ⟨input, member, receipt⟩ := List.mem_flatMap.mp present
    have output : original.2 = source original.1 := by
      simp only [digestReceipts, List.mem_cons, List.not_mem_nil, or_false] at receipt
      rcases receipt with rfl | rfl <;> rfl
    have before := coverage input member receipt
    subst entry
    apply recorded
    rw [← congrArg Prod.snd replayed]
    apply List.mem_map.mpr
    exact ⟨original, before, by simp only [output]⟩
  · rw [compile_eval]

attribute [local irreducible] MetadataProgram.checked EffectfulScript.accepts fullBytes

/-- An actual checked report after any previous byte program supplies its
own receipt coverage. Re-running all returned completion addresses leaves
the same final cache intact, including owner maps and the failure flag. -/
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
    ∀ metadata : Metadata bound, actual.1.1 = some metadata → WitnessCallProjection.OpeningsAll witness →
    (simulateQ (answer alpha beta flat) (compile bound (by omega) (probe (by omega) metadata.requests))).run actual.2 =
      ((), actual.2) := by
  dsimp only
  intro metadata returned all
  let whole := pre >>= fun _ => MetadataProgram.checked terminal context pool first pub witness fits components
  let actual := PrefixCounting.observation alpha beta flat (compile bound (by omega : 32 ≤ bound) whole) (empty _ _)
  let tables : FullTables bound := (byteSource (by omega : 32 ≤ bound) actual.2, terminal)
  have replayed := byte_replay (by omega : 32 ≤ bound) alpha beta flat whole good
  have reported : evalWithAnswerFn (QueryImpl.ofFn tables.1)
      (MetadataProgram.checked terminal context pool first pub witness fits components) = some metadata := by
    have same := congrArg (fun result => result.1) replayed
    change evalWithAnswerFn (QueryImpl.ofFn tables.1) whole = actual.1.1 at same
    simpa only [whole, evalWithAnswerFn_bind] using same.trans returned
  apply cached_after (by omega) alpha beta flat terminal whole good metadata.requests
  dsimp only
  intro input member entry receipt
  have included := CheckedMetadataReceipts.requests large tables context pool supported pub pubFits witness bounded
    fits components metadata reported all input member receipt
  rw [tableQueryLog_bind]
  exact List.mem_append_right _ included

/-- The at most four component completions preserve the same cache without
any ALL-origin, signature-mode, or reference-opening hypothesis. -/
theorem checked_components (enough : 32 ≤ bound)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (terminal : Input bound → Terminal) (pre : OracleComp (byteSpec bound) Unit)
    (context : Context) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (witness : Stack)
    (fits : CanonicalFields.blockBound pool first pub ≤ bound)
    (components : OraclePrimitives.ComponentFits (bound := bound) context)
    (good : (PrefixCounting.observation alpha beta flat (compile bound enough
      (pre >>= fun _ => MetadataProgram.checked terminal context pool first pub witness fits components)) (empty _ _)).2.failed = false) :
    let whole := pre >>= fun _ => MetadataProgram.checked terminal context pool first pub witness fits components
    let actual := PrefixCounting.observation alpha beta flat (compile bound enough whole) (empty _ _)
    ∀ metadata : Metadata bound, actual.1.1 = some metadata →
    (simulateQ (answer alpha beta flat) (compile bound enough (probe enough metadata.components))).run actual.2 =
      ((), actual.2) := by
  dsimp only
  intro metadata returned
  let whole := pre >>= fun _ => MetadataProgram.checked terminal context pool first pub witness fits components
  let actual := PrefixCounting.observation alpha beta flat (compile bound enough whole) (empty _ _)
  let tables : FullTables bound := (byteSource enough actual.2, terminal)
  have replayed := byte_replay enough alpha beta flat whole good
  have reported : evalWithAnswerFn (QueryImpl.ofFn tables.1)
      (MetadataProgram.checked terminal context pool first pub witness fits components) = some metadata := by
    have same := congrArg (fun result => result.1) replayed
    change evalWithAnswerFn (QueryImpl.ofFn tables.1) whole = actual.1.1 at same
    simpa only [whole, evalWithAnswerFn_bind] using same.trans returned
  apply cached_after enough alpha beta flat terminal whole good metadata.components
  dsimp only
  intro input member entry receipt
  have included := CheckedMetadataReceipts.components enough tables context pool first pub witness
    fits components metadata reported input member receipt
  rw [tableQueryLog_bind]
  exact List.mem_append_right _ included

/-- Exact reference-opening provenance in the actual reconstructed source
supplies the ALL condition used by full completion cache preservation. -/
theorem checked_references (large : 4000000 ≤ bound)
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
    let tables : FullTables bound := (byteSource (by omega) actual.2, terminal)
    ∀ metadata : Metadata bound, actual.1.1 = some metadata →
    ∀ (trace : WitnessTrace) (references : Fin 113 → ReferenceOpening) (indices : Fin 8 → Fin 113),
    trace.Valid ((OraclePrimitives.algorithms tables).environment context) pool first pub witness →
    OpeningReferencesAt references trace.frames indices →
    (simulateQ (answer alpha beta flat) (compile bound (by omega) (probe (by omega) metadata.requests))).run actual.2 =
      ((), actual.2) := by
  dsimp only
  intro metadata returned trace references indices valid origins
  exact checked large alpha beta flat terminal pre context pool supported pub pubFits witness bounded fits components
    good metadata returned (WitnessCallProjection.openings_all_of_references trace _ pool first pub witness valid
      references indices origins)

end PQSBImprove.Security.MetadataCompletionCache
