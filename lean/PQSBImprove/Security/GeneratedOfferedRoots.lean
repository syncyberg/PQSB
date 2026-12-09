/- Generated setup roots survive the actual enriched prephase and every
subsequent scan label. Final-good restored execution derives its own root
source values; no separately supplied generated-pool agreement is used. -/
import PQSBImprove.Security.OfferedRestoredExecution

namespace PQSBImprove.Security.GeneratedOfferedRoots
open OracleComp OracleSpec Selection Segwit Sighash CanonicalFields Transaction
open TypedHashChain ByteDoubleHash ByteOracleDomains LazyDoubleHash DeferredPrivateTables
open Generator

attribute [local irreducible] PrefixCounting.observation ByteDoubleHash.compile GeneratedRecovered.client
  GeneratedPool.rawScan GeneratedPool.root

variable {bound : Nat} {Before Result : Type}

/-- Keeping a typed query log changes only the return, not the raw cache. -/
theorem logged_cache (enough : 520 ≤ bound) (terminal : Input bound → Terminal)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (client : OracleComp (SharedBaseQueries.RawSpec bound) Result) (cache : Cache (Outside32 bound) Middle) :
    (PrefixCounting.observation alpha beta flat (SourceExecution.compileTyped enough terminal client.withQueryLog) cache).2 =
      (PrefixCounting.observation alpha beta flat (SourceExecution.compileTyped enough terminal client) cache).2 := by
  have erased := congrArg (fun program => PrefixCounting.observation alpha beta flat
    (SourceExecution.compileTyped enough terminal program) cache) (FlatQueryLog.forget_log client)
  have mapped : SourceExecution.compileTyped enough terminal (Prod.fst <$> client.withQueryLog) =
      Prod.fst <$> SourceExecution.compileTyped enough terminal client.withQueryLog := by
    simp only [SourceExecution.compileTyped, OracleScript.compile, ByteDoubleHash.compile, simulateQ_map]
  rw [mapped, GeneratedPhysicalCompletion.map_observation] at erased
  exact congrArg Prod.snd erased

theorem logged_queries (terminal : Input bound → Terminal)
    (client : OracleComp (SharedBaseQueries.RawSpec bound) Result) (source : Input bound → Middle) :
    tableQueryLog (OracleScript.compile terminal client.withQueryLog) source =
      tableQueryLog (OracleScript.compile terminal client) source := by
  have erased := congrArg (fun program => tableQueryLog (OracleScript.compile terminal program) source)
    (FlatQueryLog.forget_log client)
  simpa only [OracleScript.compile, simulateQ_map, tableQueryLog, runLog_map] using erased

private theorem typed_stored_outer (enough : 520 ≤ bound) (terminal : Input bound → Terminal)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (client : OracleComp (SharedBaseQueries.RawSpec bound) Result)
    (good : (PrefixCounting.observation alpha beta flat (SourceExecution.compileTyped enough terminal client) (empty _ _)).2.failed = false)
    (input : Outside32 bound)
    (recorded : ∀ source, (⟨input.val, source input.val⟩ : Sigma (byteSpec bound)) ∈
      tableQueryLog (OracleScript.compile terminal client) source) :
    (PrefixCounting.observation alpha beta flat (SourceExecution.compileTyped enough terminal client) (empty _ _)).2.first input =
      some (alpha input) := by
  exact RestoredGeneratedSource.stored_outer (by omega) alpha beta flat
    (OracleScript.compile terminal client) good input (recorded _)

theorem pre_enriched_compile (enough : 520 ≤ bound) (terminal : Input bound → Terminal)
    (inputs : List (Input bound)) (commit : List Middle → Bytecode.CommitmentPool)
    (publicPre : Bytecode.CommitmentPool → OracleComp (SharedBaseQueries.RawSpec bound) Before)
    (contexts : Before → Context) (components : ∀ before, FullChallengeProgram.ComponentFits bound (contexts before)) :
    OracleScript.compile terminal (SourceSigningPrephase.enrich enough contexts components
      (GeneratedSourcePrephase.pre inputs commit publicPre)) =
      GeneratedPool.rawScan inputs >>= fun roots => OracleScript.compile terminal
        (SourceSigningPrephase.enrich enough contexts components (publicPre (commit roots))) := by
  simp only [SourceSigningPrephase.enrich, GeneratedSourcePrephase.pre, bind_assoc,
    OracleScript.compile, simulateQ_bind, simulateQ_pure]
  rw [show simulateQ (OracleScript.route terminal) (GeneratedSourcePrephase.load inputs) = _ from
    GeneratedSourcePrephase.compile_load terminal inputs]

theorem pre_stored (enough : 520 ≤ bound) (terminal : Input bound → Terminal)
    (inputs : List (Input bound)) (commit : List Middle → Bytecode.CommitmentPool)
    (publicPre : Bytecode.CommitmentPool → OracleComp (SharedBaseQueries.RawSpec bound) Before)
    (contexts : Before → Context) (components : ∀ before, FullChallengeProgram.ComponentFits bound (contexts before))
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (good : (PrefixCounting.observation alpha beta flat (SourceExecution.compileTyped enough terminal
      (SourceSigningPrephase.enrich enough contexts components (GeneratedSourcePrephase.pre inputs commit publicPre)).withQueryLog) (empty _ _)).2.failed = false)
    (input : Outside32 bound) (member : input.val ∈ inputs) :
    (PrefixCounting.observation alpha beta flat (SourceExecution.compileTyped enough terminal
      (SourceSigningPrephase.enrich enough contexts components (GeneratedSourcePrephase.pre inputs commit publicPre)).withQueryLog) (empty _ _)).2.first input = some (alpha input) := by
  apply typed_stored_outer enough terminal alpha beta flat _ good input
  intro source
  rw [logged_queries, pre_enriched_compile enough terminal inputs commit publicPre contexts components]
  exact GeneratedRecovered.prefix_receipt inputs _ source input.val member

theorem pre_stored_eq (enough : 520 ≤ bound) (terminal : Input bound → Terminal)
    (inputs : List (Input bound)) (commit : List Middle → Bytecode.CommitmentPool)
    (publicPre : Bytecode.CommitmentPool → OracleComp (SharedBaseQueries.RawSpec bound) Before)
    (client : OracleComp (SharedBaseQueries.RawSpec bound) Before)
    (same : client = GeneratedSourcePrephase.pre inputs commit publicPre)
    (contexts : Before → Context) (components : ∀ before, FullChallengeProgram.ComponentFits bound (contexts before))
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (good : (PrefixCounting.observation alpha beta flat (SourceExecution.compileTyped enough terminal
      (SourceSigningPrephase.enrich enough contexts components client).withQueryLog) (empty _ _)).2.failed = false)
    (input : Outside32 bound) (member : input.val ∈ inputs) :
    (PrefixCounting.observation alpha beta flat (SourceExecution.compileTyped enough terminal
      (SourceSigningPrephase.enrich enough contexts components client).withQueryLog) (empty _ _)).2.first input = some (alpha input) := by
  subst client
  exact pre_stored enough terminal inputs commit publicPre contexts components alpha beta flat good input member

theorem rootBound (enough : 520 ≤ bound) : 60 ≤ bound := Nat.le_trans (by decide : 60 ≤ 520) enough

variable (enough : 520 ≤ bound) (cells : Equiv.Perm KeyMaterial.Cell)
    (offsets : KeyMaterial.Cell → KeyMaterial.Offset) (terminal : Input bound → Terminal)
    (publicPre : Bytecode.CommitmentPool → OracleComp (SharedBaseQueries.RawSpec bound) Before)
    (contexts : Before → Context) (components : ∀ before, FullChallengeProgram.ComponentFits bound (contexts before))
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (flat : Outside32 bound → Middle)

/-- Enrichment adds its literal component preread after the original root
loader and public pre-client. -/
theorem enriched_compile : OracleScript.compile terminal
    (SourceSigningPrephase.enrich enough contexts components
      (GeneratedSourcePrephase.generated (rootBound enough) cells offsets terminal publicPre)) =
    GeneratedRecovered.client (rootBound enough) cells offsets (fun roots => OracleScript.compile terminal
      (SourceSigningPrephase.enrich enough contexts components
        (publicPre (GeneratedSetup.publicPool (GeneratedRecovered.terminalBytes terminal) roots)))) := by
  simp only [SourceSigningPrephase.enrich, OracleScript.compile, simulateQ_bind, simulateQ_pure]
  rw [show simulateQ (OracleScript.route terminal)
    (GeneratedSourcePrephase.generated (rootBound enough) cells offsets terminal publicPre) = _ from
      GeneratedSourcePrephase.generated_compile (rootBound enough) cells offsets terminal publicPre]
  simp only [GeneratedRecovered.client, bind_assoc, OracleScript.compile]

noncomputable def before := PrefixCounting.observation alpha beta flat
  (SourceExecution.compileTyped enough terminal (SourceSigningPrephase.enrich enough contexts components
    (GeneratedSourcePrephase.generated (rootBound enough) cells offsets terminal publicPre)).withQueryLog) (empty _ _)

theorem before_cache_eq :
    (before enough cells offsets terminal publicPre contexts components alpha beta flat).2 =
      (PrefixCounting.observation alpha beta flat (ByteDoubleHash.compile bound (by omega)
        (GeneratedRecovered.client (rootBound enough) cells offsets (fun roots => OracleScript.compile terminal
          (SourceSigningPrephase.enrich enough contexts components
            (publicPre (GeneratedSetup.publicPool (GeneratedRecovered.terminalBytes terminal) roots)))))) (empty _ _)).2 := by
  have converted := congrArg (fun client => (PrefixCounting.observation alpha beta flat
    (ByteDoubleHash.compile bound (by omega : 32 ≤ bound) client) (empty _ _)).2)
    (enriched_compile enough cells offsets terminal publicPre contexts components)
  exact (logged_cache enough terminal alpha beta flat _ (empty _ _)).trans converted

theorem before_roots (good : (PrefixCounting.observation alpha beta flat (SourceExecution.compileTyped enough terminal (SourceSigningPrephase.enrich enough contexts components (GeneratedSourcePrephase.generated (rootBound enough) cells offsets terminal publicPre)).withQueryLog) (empty _ _)).2.failed = false)
    (index : Fin 113) :
    (PrefixCounting.observation alpha beta flat (SourceExecution.compileTyped enough terminal (SourceSigningPrephase.enrich enough contexts components (GeneratedSourcePrephase.generated (rootBound enough) cells offsets terminal publicPre)).withQueryLog) (empty _ _)).2.first
      (GeneratedPool.root (rootBound enough) cells offsets index) = some (GeneratedPool.tags (rootBound enough) cells offsets alpha index) := by
  exact pre_stored_eq enough terminal (GeneratedSourcePrephase.rootInputs (rootBound enough) cells offsets)
    (GeneratedSetup.publicPool (GeneratedRecovered.terminalBytes terminal)) publicPre
    (GeneratedSourcePrephase.generated (rootBound enough) cells offsets terminal publicPre) rfl contexts components alpha beta flat good
    (GeneratedPool.root (rootBound enough) cells offsets index) (List.mem_ofFn.mpr ⟨index, rfl⟩)

end PQSBImprove.Security.GeneratedOfferedRoots
