/- The literal generated loader and public decoder supply all SHA reads of
the final base classifier. On the actual good execution, those receipts are
cached. Running the classifier therefore preserves the complete final cache
and its good flag, with no new failure term. -/
import PQSBImprove.Security.BaseClassifierPublicReads

noncomputable section
namespace PQSBImprove.Security.BaseClassifierCache
open OracleComp OracleSpec Introspection.Malleable
open TypedHashChain ByteOracleDomains ByteDoubleHash WitnessBaseReduction
open SourceScanTrace BaseClassifierReads BaseClassifierPublicReads
open LazyDoubleHash DeferredPrivateTables

variable {bound : Nat}

theorem loader_receipt (enough : 520 ≤ bound) (tables : FullTables bound)
    (roots : Fin 113 → Item) (index : Fin 113) :
    receipt enough tables (roots index) ∈ rawLog tables
      (GeneratedSourcePrephase.load (List.ofFn fun index => widen enough (roots index))) := by
  rw [rawLog, GeneratedSourcePrephase.compile_load, GeneratedRecovered.rawScan_log]
  apply List.mem_map.mpr
  exact ⟨widen enough (roots index), List.mem_ofFn.mpr ⟨index, rfl⟩, rfl⟩

/-- The output-root branch uses the executed public decoder. The prior-root
branch uses actual honest requests and the literal 113-query setup prefix. -/
theorem needed_receipt (enough : 520 ≤ bound) (secrets : ProbComp (Fin 113 → Item))
    (tables : FullTables bound) (roots : Fin 113 → Item) (family : HonestRequestGame.PublicKey → BaseTree bound)
    (finalReads : FinalReads enough secrets tables (HonestRequestGame.key enough tables roots)
      (family (HonestRequestGame.key enough tables roots).2)) (root : Item)
    (needed : Needed (evalWithAnswerFn (QueryImpl.ofFn (liftFull tables))
      (HonestRequestGame.program enough tables.2 roots family Requests.empty)).2 root) :
    receipt enough tables root ∈ rawLog tables
      (HonestRequestGame.program enough tables.2 roots family Requests.empty) := by
  rw [HonestRequestGame.program_eval enough secrets] at needed
  obtain ⟨selections, values, prior, returned, source⟩ := needed
  change run _ _ _ _ _ = some (selections, values, prior) at returned
  simp only [HonestRequestGame.program, rawLog_bind, GeneratedSourcePrephase.load_eval,
    List.map_ofFn, HonestRequestGame.tags_ofFn, rawLog_pure, List.append_nil]
  rcases source with final | previous
  · obtain ⟨position, equal⟩ := final
    apply List.mem_append_right
    exact finalReads Requests.empty selections values prior returned position root equal
  · obtain ⟨position, entry, answered⟩ := previous
    have priorRoots := BaseClassifierRequests.run_empty enough secrets (liftFull tables)
      (HonestRequestGame.key enough tables roots) (family (HonestRequestGame.key enough tables roots).2)
      selections values prior returned
    obtain ⟨index, same⟩ := priorRoots position entry root answered
    change root = roots index at same
    subst root
    exact List.mem_append_left _ (loader_receipt enough tables roots index)

/-- All relevant cached values are derived from this same complete prefix
execution, using its reconstructed byte source only at actual receipts. -/
theorem cached_client (enough : 520 ≤ bound)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (terminal : Input bound → Terminal) (client : OracleComp (SharedBaseQueries.RawSpec bound) HonestRequestGame.Result)
    (covered : ∀ source : Input bound → Middle, ∀ root,
      Needed (evalWithAnswerFn (QueryImpl.ofFn (liftFull (source, terminal))) client).2 root →
        receipt enough (source, terminal) root ∈ rawLog (source, terminal) client)
    (good : (PrefixCounting.observation alpha beta flat
      (SourceExecution.compileTyped enough terminal client)
      (empty _ _)).2.failed = false) :
    let actual := PrefixCounting.observation alpha beta flat
      (SourceExecution.compileTyped enough terminal client) (empty _ _)
    let tables : FullTables bound := (CompletionExecution.byteSource (by omega : 32 ≤ bound) actual.2, terminal)
    (simulateQ (DeferredPrivateTables.answer alpha beta flat)
      (SourceExecution.compileTyped enough terminal (BaseClassifier.program enough actual.1.1))).run actual.2 =
      (evalWithAnswerFn (QueryImpl.ofFn (liftFull tables)) (BaseClassifier.program enough actual.1.1), actual.2) := by
  dsimp only
  let compiled := SourceExecution.compileTyped enough terminal client
  let actual := PrefixCounting.observation alpha beta flat compiled (empty _ _)
  let tables : FullTables bound := (CompletionExecution.byteSource (by omega : 32 ≤ bound) actual.2, terminal)
  have supported := (InnerSelector.table_facts alpha beta flat compiled).1
  have recorded := CausalAliases.actual_cached flat compiled actual supported good
  have execution := supported
  rw [LazyDoubleHashFlat.program, FlatAgreement.fixed_run] at execution
  have invariant := (FlatAgreement.run_facts flat compiled.withQueryLog (empty (Outside32 bound) Middle)
    (empty_invariant _ _) (FlatAgreement.consistent_empty flat) actual execution).1
  have replayed := CompletionExecution.byte_replay (by omega : 32 ≤ bound) alpha beta flat
    (OracleScript.compile terminal client) good
  change (evalWithAnswerFn (QueryImpl.ofFn tables.1) (OracleScript.compile terminal client),
    CausalByteHistory.relabel (by omega) (rawLog tables client)) = actual.1 at replayed
  rw [OracleScript.compile_eval] at replayed
  have returnedEq : evalWithAnswerFn (QueryImpl.ofFn (liftFull tables)) client = actual.1.1 :=
    congrArg Prod.fst replayed
  apply BaseClassifierReads.cached enough tables alpha beta flat actual.2 (invariant good) actual.1.1
  intro root needed
  have present := covered tables.1 root
    (by rw [returnedEq]; exact needed)
  apply recorded ⟨queryEquiv bound (by omega) (widen enough root), tables.1 (widen enough root)⟩
  rw [← congrArg Prod.snd replayed]
  apply List.mem_map.mpr
  exact ⟨receipt enough tables root, present, rfl⟩

/-- The coverage condition above is discharged by actual generated setup
and public-tree decoding, without a supplied cache-presence premise. -/
theorem cached_generated (enough : 520 ≤ bound) (secrets : ProbComp (Fin 113 → Item))
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (terminal : Input bound → Terminal) (roots : Fin 113 → Item) (family : HonestRequestGame.PublicKey → BaseTree bound)
    (finalReads : ∀ tables : FullTables bound,
      FinalReads enough secrets tables (HonestRequestGame.key enough tables roots)
        (family (HonestRequestGame.key enough tables roots).2))
    (good : (PrefixCounting.observation alpha beta flat
      (SourceExecution.compileTyped enough terminal (HonestRequestGame.program enough terminal roots family Requests.empty))
      (empty _ _)).2.failed = false) :
    let actual := PrefixCounting.observation alpha beta flat
      (SourceExecution.compileTyped enough terminal (HonestRequestGame.program enough terminal roots family Requests.empty)) (empty _ _)
    let tables : FullTables bound := (CompletionExecution.byteSource (by omega : 32 ≤ bound) actual.2, terminal)
    (simulateQ (DeferredPrivateTables.answer alpha beta flat)
      (SourceExecution.compileTyped enough terminal (BaseClassifier.program enough actual.1.1))).run actual.2 =
      (evalWithAnswerFn (QueryImpl.ofFn (liftFull tables)) (BaseClassifier.program enough actual.1.1), actual.2) := by
  exact cached_client enough alpha beta flat terminal
    (HonestRequestGame.program enough terminal roots family Requests.empty)
    (fun source root needed => needed_receipt enough secrets (source, terminal) roots family
      (finalReads (source, terminal)) root needed) good

/-- Appending the actual classifier retains the prefix cache exactly. Only
its return projection is changed; its repeated query log is still executed. -/
theorem suffix_client (enough : 520 ≤ bound)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (terminal : Input bound → Terminal) (client : OracleComp (SharedBaseQueries.RawSpec bound) HonestRequestGame.Result)
    (covered : ∀ source : Input bound → Middle, ∀ root,
      Needed (evalWithAnswerFn (QueryImpl.ofFn (liftFull (source, terminal))) client).2 root →
        receipt enough (source, terminal) root ∈ rawLog (source, terminal) client)
    (good : (PrefixCounting.observation alpha beta flat
      (SourceExecution.compileTyped enough terminal client) (empty _ _)).2.failed = false) :
    let actual := PrefixCounting.observation alpha beta flat
      (SourceExecution.compileTyped enough terminal client) (empty _ _)
    let tables : FullTables bound := (CompletionExecution.byteSource (by omega : 32 ≤ bound) actual.2, terminal)
    let classified := PrefixCounting.observation alpha beta flat
      (SourceExecution.compileTyped enough terminal (client >>= BaseClassifier.program enough)) (empty _ _)
    (classified.1.1, classified.2) =
      (evalWithAnswerFn (QueryImpl.ofFn (liftFull tables)) (BaseClassifier.program enough actual.1.1), actual.2) := by
  dsimp only
  rw [← SourceExecution.forget_observation, SourceExecution.compileTyped_bind,
    simulateQ_bind, StateT.run_bind, SourceExecution.forget_observation]
  exact cached_client enough alpha beta flat terminal client covered good

/-- The classifier result is literal base verification and nonderivability,
while its final cache is exactly the observed prefix cache. -/
theorem suffix_client_spec (enough : 520 ≤ bound) (secrets : ProbComp (Fin 113 → Item))
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (terminal : Input bound → Terminal) (client : OracleComp (SharedBaseQueries.RawSpec bound) HonestRequestGame.Result)
    (covered : ∀ source : Input bound → Middle, ∀ root,
      Needed (evalWithAnswerFn (QueryImpl.ofFn (liftFull (source, terminal))) client).2 root →
        receipt enough (source, terminal) root ∈ rawLog (source, terminal) client)
    (good : (PrefixCounting.observation alpha beta flat
      (SourceExecution.compileTyped enough terminal client) (empty _ _)).2.failed = false) :
    let actual := PrefixCounting.observation alpha beta flat
      (SourceExecution.compileTyped enough terminal client) (empty _ _)
    let tables : FullTables bound := (CompletionExecution.byteSource (by omega : 32 ≤ bound) actual.2, terminal)
    let classified := PrefixCounting.observation alpha beta flat
      (SourceExecution.compileTyped enough terminal (client >>= BaseClassifier.program enough)) (empty _ _)
    (classified.1.1 = true ↔ BaseClassifier.accepted enough secrets (liftFull tables) actual.1.1) ∧
      classified.2 = actual.2 ∧ classified.2.failed = false := by
  have equal := suffix_client enough alpha beta flat terminal client covered good
  dsimp only at equal ⊢
  have value := congrArg Prod.fst equal
  have cache := congrArg Prod.snd equal
  refine ⟨?_, cache, ?_⟩
  · rw [value]
    exact BaseClassifier.program_eval enough secrets _ _
  · rw [cache]
    exact good

attribute [local irreducible] HonestRequestGame.program

/-- This concrete generated prefix needs no additional good-cache event
for verification and derivability: the final classifier reuses actual reads. -/
theorem suffix_generated (enough : 520 ≤ bound) (secrets : ProbComp (Fin 113 → Item))
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (terminal : Input bound → Terminal) (roots : Fin 113 → Item) (family : HonestRequestGame.PublicKey → BaseTree bound)
    (finalReads : ∀ tables : FullTables bound,
      FinalReads enough secrets tables (HonestRequestGame.key enough tables roots)
        (family (HonestRequestGame.key enough tables roots).2))
    (good : (PrefixCounting.observation alpha beta flat
      (SourceExecution.compileTyped enough terminal (HonestRequestGame.program enough terminal roots family Requests.empty))
      (empty _ _)).2.failed = false) :
    let actual := PrefixCounting.observation alpha beta flat
      (SourceExecution.compileTyped enough terminal (HonestRequestGame.program enough terminal roots family Requests.empty)) (empty _ _)
    let tables : FullTables bound := (CompletionExecution.byteSource (by omega : 32 ≤ bound) actual.2, terminal)
    let classified := PrefixCounting.observation alpha beta flat
      (SourceExecution.compileTyped enough terminal
        (HonestRequestSuffix.program enough terminal roots family Requests.empty (BaseClassifier.program enough))) (empty _ _)
    (classified.1.1 = true ↔ BaseClassifier.accepted enough secrets (liftFull tables) actual.1.1) ∧
      classified.2 = actual.2 ∧ classified.2.failed = false := by
  unfold HonestRequestSuffix.program
  exact suffix_client_spec enough secrets alpha beta flat terminal
    (HonestRequestGame.program enough terminal roots family Requests.empty)
    (fun source root needed => needed_receipt enough secrets (source, terminal) roots family
      (finalReads (source, terminal)) root needed) good

end PQSBImprove.Security.BaseClassifierCache
