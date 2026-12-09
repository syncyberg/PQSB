/- The generated public offered interpreter reaches the actual patched
completed decoder from the same prefix cache. Honest requests preserve that
cache; the physical discarded scan and eleven public preparation calls are
retained in the execution. Only return/cache equality is asserted, since
honest service queries remain in the full raw log. -/
import PQSBImprove.Security.GeneratedOfferedReplies
import PQSBImprove.Security.OfferedPreparedExecution
import PQSBImprove.Security.RestoredDecodedAcceptance

noncomputable section
namespace PQSBImprove.Security.OfferedDecodedExecution
open OracleComp OracleSpec Selection Segwit Transaction Sighash CanonicalFields
open TypedHashChain ByteOracleDomains ByteDoubleHash Generator SigningWordFibers
open LazyDoubleHash DeferredPrivateTables Introspection.Malleable WitnessBaseReduction

private theorem sequence_run {bound : Nat} (enough : 520 ≤ bound)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (terminal : Input bound → Terminal) (dummy : OracleComp (SharedBaseQueries.RawSpec bound) Unit)
    (prepare : OracleComp (SharedBaseQueries.RawSpec bound) PublicWitnessPrograms.Patch)
    (client : Program bound) (patch : PublicWitnessPrograms.Patch) (prior : Transcript)
    (initial final : Cache (Outside32 bound) Middle)
    (dummyRun : (simulateQ (answer alpha beta flat) (SourceExecution.compileTyped enough terminal dummy)).run initial = ((), final))
    (prepareRun : (simulateQ (answer alpha beta flat) (SourceExecution.compileTyped enough terminal prepare)).run final = (patch, final)) :
    (simulateQ (answer alpha beta flat) (SourceExecution.compileTyped enough terminal (do
      let _ ← dummy
      let chosen ← prepare
      let pair ← RecoveredWitnessBase.patchedDecoder enough chosen client
      pure (some (pair.1, pair.2, prior))))).run initial =
      let result := (simulateQ (answer alpha beta flat) (SourceExecution.compileTyped enough terminal
        (RecoveredWitnessBase.patchedDecoder enough patch client))).run final
      (some (result.1.1, result.1.2, prior), result.2) := by
  simp only [SourceExecution.compileTyped_bind, SourceExecution.compileTyped_pure, simulateQ_bind,
    simulateQ_pure, StateT.run_bind, StateT.run_pure, dummyRun]
  dsimp only [Bind.bind, Pure.pure, Id.instMonad]
  rw [prepareRun]

variable {bound count : Nat} {Before Value : Type}
    (large : 4000000 ≤ bound) (level : SourceSimulation.Level) (pool : Bytecode.CommitmentPool)
    (pub : Bytes) (pubFits : pub.length ≤ 75) (fits : blockBound pool (55 + level.val) pub ≤ bound)
    (cells : Equiv.Perm KeyMaterial.Cell) (offsets : KeyMaterial.Cell → KeyMaterial.Offset)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (terminal : Input bound → Terminal)
    (outside : CanonicalBlocks.Other bound pool (55 + level.val) pub fits → Curve.DigestSampling.Word)
    (contexts : Before → Context) (builders : ∀ before, GeneratedSourceExecution.Builder (contexts before))
    (publicPre : Bytecode.CommitmentPool → OracleComp (SharedBaseQueries.RawSpec bound) Before)
    (pre : OracleComp (SharedBaseQueries.RawSpec bound) Before)
    (generated : pre = GeneratedSourcePrephase.generated (by omega : 60 ≤ bound) cells offsets terminal publicPre)
    (nonces : Fin count → SourceByteBounds.Nonce)
    (publicPost : SourceExecution.Prior bound Before → SourceExecution.Release count GeneralPayload.Payload →
      OracleComp (SharedBaseQueries.RawSpec bound) Value)
    (coins : UtxoSet) (raw : Value → Bytes) (index : Value → Nat)
    (answers : AdaptiveBlocks.Answers Fields) (selected : Fin count) (payload : GeneralPayload.Payload) (words : WordBlock)

local notation "enough" => (Nat.le_trans (by decide : 520 ≤ 4000000) large)
local notation "components" => GeneratedSourceExecution.components enough contexts builders
local notation "flat" => PrefixCounting.flat bound pool (55 + level.val) pub fits outside answers
local notation "key" => HonestOracleLocality.key enough alpha (GeneratedRecovered.terminalBytes terminal) cells offsets
local notation "oracle" => GeneratedSourceExecution.oracle enough alpha terminal
local notation "post" => (fun prior release => SourcePostCompletion.checked large terminal pool (55 + level.val) pub pubFits coins raw index (publicPost prior release))
local notation "before" => OfferedRestoredExecution.before enough pool (55 + level.val) pub fits alpha beta outside terminal contexts components pre answers
local notation "scanCache" => OfferedRestoredExecution.cache enough pool (55 + level.val) pub fits alpha beta outside terminal contexts components pre nonces answers selected
local notation "labels" => OfferedRestoredExecution.labels enough pool (55 + level.val) pub fits alpha beta outside terminal contexts components pre nonces answers selected
local notation "fields" => SourceComponentLocality.label bound enough pool (55 + level.val) pub fits outside
  (contexts before.1.1.1.1) before.1.1.1.2 (nonces selected)
local notation "patch" => PublicPatchRouting.patch alpha (fun gate => CanonicalBlocks.input bound pool (55 + level.val) pub fits (fields, gate)) words
local notation "output" => (fun prior release => CompletedWitnessBase.output large terminal pool (55 + level.val) pub pubFits coins raw index (publicPost prior release))
local notation "decoded" => PrefixCounting.observation alpha beta flat
  (SourceExecution.compileTyped enough terminal (RecoveredWitnessBase.patchedDecoder enough patch
    (output before.1.1 (some (selected, payload, words))))) scanCache
local notation "goodView" => SourceViewSafety.Good enough pool (55 + level.val) pub fits outside alpha contexts nonces
  (OfferedRestoredExecution.view enough pool (55 + level.val) pub fits alpha beta outside terminal contexts components pre nonces post oracle answers selected payload words)

include generated in
/-- Actual source request replies select the same full ordered payload,
word block and request record, then execute the real public decoder. -/
theorem run (secrets : ProbComp (Fin 113 → Item))
    (tree : FixedScheduleSimulation.RequestTree) (bounded : tree.Within 0)
    (returned : tree.run (ConstructionRequests.base secrets) oracle key Requests.empty =
      some ((payload, words), payload.full)) (good : goodView) :
    (simulateQ (answer alpha beta flat)
      (SourceExecution.compileTyped enough terminal
        (OfferedBaseProgram.physical enough pool (55 + level.val) pub fits contexts components pre nonces output
          key (some (selected, FullSourceSimulation.liftTree enough tree)) Requests.empty))).run (empty _ _) =
      (some (decoded.1.1.1, decoded.1.1.2, payload.full), decoded.2) := by
  have cacheGood := OfferedPreparedExecution.prefix_good enough pool (55 + level.val) pub fits contexts components pre nonces selected
    alpha beta outside terminal answers post oracle payload words good
  have beforeGood := RestoredGeneratedSource.observation_good alpha beta flat (RoutingPrefix.scan labels) before.2
    (OfferedRestoredExecution.before_invariant enough pool (55 + level.val) pub fits alpha beta outside terminal contexts components pre answers)
    (OfferedRestoredExecution.before_consistent enough pool (55 + level.val) pub fits alpha beta outside terminal contexts components pre answers).flat cacheGood
  have ran := GeneratedOfferedService.physical_run enough cells offsets terminal publicPre pre generated contexts components alpha beta flat
    pool (55 + level.val) pub fits nonces output secrets key.2 selected (FullSourceSimulation.liftTree enough tree)
    (FullSourceSimulation.liftTree_within enough tree 0 bounded) Requests.empty beforeGood
  change (simulateQ (answer alpha beta flat) (SourceExecution.compileTyped enough terminal
      (OfferedBaseProgram.physical enough pool (55 + level.val) pub fits contexts components pre nonces output key
        (some (selected, FullSourceSimulation.liftTree enough tree)) Requests.empty))).run (empty _ _) = _ at ran
  have rootsKey : (HonestOracleLocality.roots cells offsets, key.2) = key := rfl
  rw [rootsKey] at ran
  rw [GeneratedOfferedReplies.run_eq enough cells offsets terminal publicPre pre generated contexts components alpha beta flat
    secrets level tree bounded Requests.empty beforeGood, returned] at ran
  rw [ran]
  have prefixObservation := OfferedPhysicalPrefix.visible_observation enough pool (55 + level.val) pub fits contexts components pre nonces selected
    alpha beta outside terminal answers post oracle payload words good
  have prefixRun := congrArg (fun result => (result.1.1, result.2)) prefixObservation
  rw [← SourceExecution.forget_observation] at prefixRun
  have preRun := SourceExecution.forget_observation alpha beta flat
    (SourceExecution.compileTyped enough terminal (SourceSigningPrephase.enrich enough contexts components pre).withQueryLog) (empty _ _)
  simp only [OfferedPhysicalPrefix.physical, SourceExecution.compileTyped_bind, SourceExecution.compileTyped_pure,
    simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure, preRun] at prefixRun
  dsimp only [Bind.bind, Pure.pure, Id.instMonad] at prefixRun
  let dummy := DummyPrefix.source enough pool (55 + level.val) pub fits (contexts before.1.1.1.1) before.1.1.1.2
    (DummyOfferedWitness.noncePrefix nonces selected)
  have dummyRun : (simulateQ (answer alpha beta flat) (SourceExecution.compileTyped enough terminal dummy)).run before.2 =
      ((), scanCache) := by
    have sameCache := congrArg Prod.snd prefixRun
    change ((simulateQ (answer alpha beta flat) (SourceExecution.compileTyped enough terminal dummy)).run before.2).2 = scanCache at sameCache
    exact Prod.ext (Subsingleton.elim _ _) sameCache
  have prepared := OfferedPreparedExecution.prepare_run enough pool (55 + level.val) pub fits contexts components pre nonces selected
    alpha beta outside terminal answers post oracle payload words good
  have sequenced := sequence_run enough alpha beta flat terminal dummy
    (PublicWitnessPrograms.prepare enough pool (55 + level.val) pub fits (contexts before.1.1.1.1) before.1.1.1.2
      (nonces selected) words) (output before.1.1 (some (selected, payload, words))) patch payload.full
    before.2 scanCache dummyRun prepared
  have finalRun := SourceExecution.forget_observation alpha beta flat
    (SourceExecution.compileTyped enough terminal (RecoveredWitnessBase.patchedDecoder enough patch
      (output before.1.1 (some (selected, payload, words))))) scanCache
  have mapped := congrArg (fun result => (some (result.1.1, result.1.2, payload.full), result.2)) finalRun
  simpa only [OfferedBaseProgram.released, PublicOfferedWitness.released,
    RecoveredWitnessBase.patchedDecoder, bind_assoc, dummy, OfferedRestoredExecution.before] using sequenced.trans mapped

end PQSBImprove.Security.OfferedDecodedExecution
