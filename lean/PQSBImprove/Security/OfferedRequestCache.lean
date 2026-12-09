/- A request-only offered tree reuses the actual generated root reads.
Its literal honest service preserves the complete cache and returns the
same allowed/abort transcript; secret roots remain inside that service. -/
import PQSBImprove.Security.BaseClassifierCache

set_option maxRecDepth 4096
set_option maxHeartbeats 800000

noncomputable section
namespace PQSBImprove.Security.OfferedRequestCache
open OracleComp OracleSpec Introspection.Malleable
open TypedHashChain ByteOracleDomains ByteDoubleHash WitnessBaseReduction
open SourceScanTrace BaseClassifierReads LazyDoubleHash DeferredPrivateTables

variable {bound : Nat} {Value : Type}

attribute [local irreducible] GeneratedSourcePrephase.load

theorem service_reads (enough : 520 ≤ bound) (tables : FullTables bound) (roots : Fin 113 → Item)
    (slot : Fin 11) (selected : Selections) (entry : Sigma (byteSpec bound))
    (present : entry ∈ rawLog tables (HonestRequestProgram.service enough roots slot selected)) :
    ∃ index, entry = receipt enough tables (roots index) := by
  unfold HonestRequestProgram.service at present
  split at present
  · cases present
  · rw [rawLog_map, PublicPatchPreparation.sha_log] at present
    exact ⟨selected.1, List.mem_singleton.mp present⟩

/-- Every actual SHA service read is one of the113 honest root cells.
A zero-query offer may still make all eleven honest signing requests. -/
theorem offered_reads (enough : 520 ≤ bound) (tables : FullTables bound) (key : ByteChainSecurity.Key)
    (tree : RequestTree bound Value) (bounded : tree.Within 0) (prior : Transcript)
    (entry : Sigma (byteSpec bound))
    (present : entry ∈ rawLog tables (HonestRequestProgram.offered enough key tree prior)) :
    ∃ index, entry = receipt enough tables (key.1 index) := by
  induction tree generalizing prior with
  | done value => cases present
  | query input next ih => cases bounded
  | request slot selected next ih =>
    cases bounded with
    | request _ _ _ _ children =>
      change entry ∈ rawLog tables (HonestRequestProgram.requests ChainAdapter.allowed
        (HonestRequestProgram.service enough key.1) (.request slot selected next) prior) at present
      simp only [HonestRequestProgram.requests] at present
      split at present
      · rw [rawLog_bind] at present
        rcases List.mem_append.mp present with current | later
        · exact service_reads enough tables key.1 slot selected entry current
        · exact ih _ (children _) _ later
      · cases present

/-- Actual cached root answers are sufficient for the complete honest
request interpreter, including its real request checks and every reply. -/
theorem cached (enough : 520 ≤ bound) (secrets : ProbComp (Fin 113 → Item))
    (tables : FullTables bound) (key : ByteChainSecurity.Key)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (cache : Cache (Outside32 bound) Middle) (coherent : cache.Coherent)
    (tree : RequestTree bound Value) (bounded : tree.Within 0) (prior : Transcript)
    (known : ∀ index, cache.raw (queryEquiv bound (by omega) (widen enough (key.1 index))) =
      some (tables.1 (widen enough (key.1 index)))) :
    (simulateQ (answer alpha beta flat)
      (SourceExecution.compileTyped enough tables.2 (HonestRequestProgram.offered enough key tree prior))).run cache =
      (tree.run (fullScheme bound enough (PatchedWitnessDecoder.base secrets)) (liftFull tables) key prior, cache) := by
  have repeated := PublicPatchPreparation.cached_program alpha beta flat cache coherent
    (splitTable bound (by omega) tables.1)
    (SourceExecution.compileTyped enough tables.2 (HonestRequestProgram.offered enough key tree prior))
  refine (repeated ?_).trans ?_
  · intro entry present
    rw [SourceExecution.compileTyped_log] at present
    obtain ⟨original, member, same⟩ := List.mem_map.mp present
    obtain ⟨index, equal⟩ := offered_reads enough tables key tree bounded prior original member
    subst original
    subst entry
    exact known index
  · congr 1
    rw [SourceExecution.compileTyped, ByteDoubleHash.compile_eval, OracleScript.compile_eval,
      HonestRequestProgram.offered_eval enough secrets]

/-- Actual same-run log coverage is converted to cached root service reads. -/
theorem after_client {Result : Type} (enough : 520 ≤ bound) (secrets : ProbComp (Fin 113 → Item))
    (roots : Fin 113 → Item) (publicKey : HonestRequestGame.PublicKey)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (terminal : Input bound → Terminal)
    (client : OracleComp (SharedBaseQueries.RawSpec bound) Result)
    (covered : ∀ tables : FullTables bound, ∀ index, receipt enough tables (roots index) ∈ rawLog tables client)
    (tree : RequestTree bound Value) (bounded : tree.Within 0) (prior : Transcript)
    (good : (PrefixCounting.observation alpha beta flat
      (SourceExecution.compileTyped enough terminal
        client) (empty _ _)).2.failed = false) :
    let actual := PrefixCounting.observation alpha beta flat (SourceExecution.compileTyped enough terminal client) (empty _ _)
    let tables : FullTables bound := (CompletionExecution.byteSource (by omega : 32 ≤ bound) actual.2, terminal)
    (simulateQ (answer alpha beta flat)
      (SourceExecution.compileTyped enough terminal (HonestRequestProgram.offered enough (roots, publicKey) tree prior))).run actual.2 =
      (tree.run (fullScheme bound enough (PatchedWitnessDecoder.base secrets)) (liftFull tables) (roots, publicKey) prior, actual.2) := by
  dsimp only
  let compiled := SourceExecution.compileTyped enough terminal client
  let actual := PrefixCounting.observation alpha beta flat compiled (empty _ _)
  let tables : FullTables bound := (CompletionExecution.byteSource (by omega : 32 ≤ bound) actual.2, terminal)
  have support := (InnerSelector.table_facts alpha beta flat compiled).1
  have recorded := CausalAliases.actual_cached flat compiled actual support good
  have execution := support
  rw [LazyDoubleHashFlat.program, FlatAgreement.fixed_run] at execution
  have invariant := (FlatAgreement.run_facts flat compiled.withQueryLog (empty (Outside32 bound) Middle)
    (empty_invariant _ _) (FlatAgreement.consistent_empty flat) actual execution).1
  have replayed := CompletionExecution.byte_replay (by omega : 32 ≤ bound) alpha beta flat
    (OracleScript.compile terminal client) good
  change (evalWithAnswerFn (QueryImpl.ofFn tables.1) (OracleScript.compile terminal client),
    CausalByteHistory.relabel (by omega) (rawLog tables client)) = actual.1 at replayed
  apply cached enough secrets tables (roots, publicKey) alpha beta flat actual.2 (invariant good) tree bounded prior
  intro index
  apply recorded ⟨queryEquiv bound (by omega) (widen enough (roots index)), tables.1 (widen enough (roots index))⟩
  rw [← congrArg Prod.snd replayed]
  apply List.mem_map.mpr
  refine ⟨receipt enough tables (roots index), ?_, rfl⟩
  exact covered tables index

/-- The concrete generated prefix discharges every root-cache premise
through its own actual receipts retained in the final good cache. -/
theorem generated {Result : Type} (enough : 520 ≤ bound) (secrets : ProbComp (Fin 113 → Item))
    (roots : Fin 113 → Item) (publicKey : HonestRequestGame.PublicKey)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (terminal : Input bound → Terminal)
    (continuation : List Middle → OracleComp (SharedBaseQueries.RawSpec bound) Result)
    (tree : RequestTree bound Value) (bounded : tree.Within 0) (prior : Transcript)
    (good : (PrefixCounting.observation alpha beta flat
      (SourceExecution.compileTyped enough terminal
        (GeneratedSourcePrephase.load (List.ofFn fun index => widen enough (roots index)) >>= continuation)) (empty _ _)).2.failed = false) :
    let client := GeneratedSourcePrephase.load (List.ofFn fun index => widen enough (roots index)) >>= continuation
    let actual := PrefixCounting.observation alpha beta flat (SourceExecution.compileTyped enough terminal client) (empty _ _)
    let tables : FullTables bound := (CompletionExecution.byteSource (by omega : 32 ≤ bound) actual.2, terminal)
    (simulateQ (answer alpha beta flat)
      (SourceExecution.compileTyped enough terminal (HonestRequestProgram.offered enough (roots, publicKey) tree prior))).run actual.2 =
      (tree.run (fullScheme bound enough (PatchedWitnessDecoder.base secrets)) (liftFull tables) (roots, publicKey) prior, actual.2) := by
  exact after_client enough secrets roots publicKey alpha beta flat terminal _
    (fun tables index => by
      rw [rawLog_bind]
      exact List.mem_append_left _ (BaseClassifierCache.loader_receipt enough tables roots index))
    tree bounded prior good

end PQSBImprove.Security.OfferedRequestCache
