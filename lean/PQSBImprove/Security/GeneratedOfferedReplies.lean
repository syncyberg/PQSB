/- Actual generated pre-cache requests return the same complete source
offer and transcript as the honest root-only view. Only the113 queried root
cells are compared; arbitrary other SHA answers remain shared and free.
No full-oracle equality or successful request output is assumed. -/
import PQSBImprove.Security.GeneratedOfferedService

noncomputable section
namespace PQSBImprove.Security.GeneratedOfferedReplies
open OracleComp OracleSpec Selection Segwit Sighash TypedHashChain ByteDoubleHash ByteOracleDomains
open LazyDoubleHash DeferredPrivateTables Introspection.Malleable WitnessBaseReduction Generator

variable {bound : Nat} {Before : Type}
    (enough : 520 ≤ bound) (cells : Equiv.Perm KeyMaterial.Cell)
    (offsets : KeyMaterial.Cell → KeyMaterial.Offset) (terminal : Input bound → Terminal)
    (publicPre : Bytecode.CommitmentPool → OracleComp (SharedBaseQueries.RawSpec bound) Before)
    (pre : OracleComp (SharedBaseQueries.RawSpec bound) Before)
    (generated : pre = GeneratedSourcePrephase.generated (by omega : 60 ≤ bound) cells offsets terminal publicPre)
    (contexts : Before → Context) (components : ∀ before, FullChallengeProgram.ComponentFits bound (contexts before))
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (flat : Outside32 bound → Middle)

local notation "client" => OracleComp.withQueryLog (SourceSigningPrephase.enrich enough contexts components pre)
local notation "actual" => PrefixCounting.observation alpha beta flat (SourceExecution.compileTyped enough terminal client) (empty _ _)
local notation "tables" => ((CompletionExecution.byteSource (by omega : 32 ≤ bound) actual.2, terminal) : FullTables bound)
local notation "key" => HonestOracleLocality.key enough alpha (GeneratedRecovered.terminalBytes terminal) cells offsets
local notation "honest" => GeneratedSourceExecution.oracle enough alpha terminal

include generated in
/-- Literal source request equality under only actual generated-root
agreement, with final admissibility irrelevant to request execution. -/
theorem run_eq (secrets : ProbComp (Fin 113 → Item)) (level : SourceSimulation.Level)
    (tree : FixedScheduleSimulation.RequestTree) (bounded : tree.Within 0) (prior : Transcript)
    (good : actual.2.failed = false) :
    (FullSourceSimulation.liftTree enough tree).run
      (fullScheme bound enough (PatchedWitnessDecoder.base secrets)) (liftFull tables) key prior =
      tree.run (ConstructionRequests.base secrets) honest key prior := by
  rw [PublicOfferedWitness.offered_run_same enough secrets level (fun _ _ _ => true)]
  change (FullSourceSimulation.liftTree enough tree).run
    (fullScheme bound enough (ConstructionRequests.base secrets)) (liftFull tables) key prior = _
  rw [FullSourceSimulation.run_liftTree]
  apply HonestOracleLocality.request_run_eq
  · apply HonestOracleLocality.sign_eq
    intro position
    change embedMiddle (tables.1 (widen enough (HonestOracleLocality.roots cells offsets position))) =
      embedMiddle ((HonestOracleLocality.view enough alpha (GeneratedRecovered.terminalBytes terminal)).1
        (HonestOracleLocality.roots cells offsets position))
    rw [GeneratedOfferedService.root_recovered enough cells offsets terminal publicPre pre generated contexts components alpha beta flat good position,
      HonestOracleLocality.view_root]
  · exact bounded

include generated in
/-- The physically interpreted offered tree has the exact honest source
return and request record and leaves the actual pre-cache unchanged. -/
theorem cached (secrets : ProbComp (Fin 113 → Item)) (level : SourceSimulation.Level)
    (tree : FixedScheduleSimulation.RequestTree) (bounded : tree.Within 0) (prior : Transcript)
    (good : actual.2.failed = false) :
    (simulateQ (answer alpha beta flat)
      (SourceExecution.compileTyped enough terminal
        (HonestRequestProgram.offered enough key (FullSourceSimulation.liftTree enough tree) prior))).run actual.2 =
      (tree.run (ConstructionRequests.base secrets) honest key prior, actual.2) := by
  have result := GeneratedOfferedService.cached enough cells offsets terminal publicPre pre generated contexts components alpha beta flat
    secrets key.2 (FullSourceSimulation.liftTree enough tree) (FullSourceSimulation.liftTree_within enough tree 0 bounded) prior good
  change (simulateQ (answer alpha beta flat)
      (SourceExecution.compileTyped enough terminal
        (HonestRequestProgram.offered enough key (FullSourceSimulation.liftTree enough tree) prior))).run actual.2 =
      ((FullSourceSimulation.liftTree enough tree).run (fullScheme bound enough (PatchedWitnessDecoder.base secrets))
        (liftFull tables) key prior, actual.2) at result
  rw [run_eq enough cells offsets terminal publicPre pre generated contexts components alpha beta flat secrets level tree bounded prior good] at result
  exact result

end PQSBImprove.Security.GeneratedOfferedReplies
