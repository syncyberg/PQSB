/- Actual offered-prefix execution discharges the public patch preparation
and cached selected-address premises. The only good condition is the source
view's existing visible flag. Both original public execution and restored
execution keep their actual post return and final ownership/presence state.
No readiness, source-table equality, or candidate receipt is supplied by the
caller of the concrete endpoint. -/
import PQSBImprove.Security.OfferedPhysicalPrefix
import PQSBImprove.Security.RecoveredPatchPreparation

noncomputable section
namespace PQSBImprove.Security.OfferedPreparedExecution
open OracleComp OracleSpec Selection Segwit Sighash CanonicalFields Transaction
open TypedHashChain ByteDoubleHash ByteOracleDomains LazyDoubleHash DeferredPrivateTables
open Generator SigningWordFibers

variable {bound count : Nat} {Before After : Type}
    (enough : 520 ≤ bound) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound) (contexts : Before → Context)
    (components : ∀ before, FullChallengeProgram.ComponentFits bound (contexts before))
    (pre : OracleComp (SharedBaseQueries.RawSpec bound) Before)
    (nonces : Fin count → SourceByteBounds.Nonce) (selected : Fin count)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
    (terminal : Input bound → Terminal) (answers : AdaptiveBlocks.Answers Fields)
    (post : SourceExecution.Prior bound Before → SourceExecution.Release count GeneralPayload.Payload →
      OracleComp (SharedBaseQueries.RawSpec bound) After)
    (oracle : UpstreamTable) (payload : GeneralPayload.Payload) (words : WordBlock)

local notation "flat" => PrefixCounting.flat bound pool first pub fits outside answers
local notation "start" => OfferedRestoredExecution.before enough pool first pub fits alpha beta outside terminal contexts components pre answers
local notation "prefixClient" => OfferedPhysicalPrefix.physical enough pool first pub fits contexts components pre nonces selected
local notation "scanCache" => OfferedRestoredExecution.cache enough pool first pub fits alpha beta outside terminal contexts components pre nonces answers selected
local notation "current" => OfferedRestoredExecution.current enough pool first pub fits alpha beta outside terminal contexts components pre nonces answers selected words
local notation "goodView" => SourceViewSafety.Good enough pool first pub fits outside alpha contexts nonces
  (OfferedRestoredExecution.view enough pool first pub fits alpha beta outside terminal contexts components pre nonces post oracle answers selected payload words)
local notation "tables" => ((CompletionExecution.byteSource (by omega : 32 ≤ bound) scanCache, terminal) : FullTables bound)
local notation "fields" => SourceComponentLocality.label bound enough pool first pub fits outside
  (contexts start.1.1.1.1) start.1.1.1.2 (nonces selected)
local notation "patch" => PublicPatchRouting.patch alpha (fun gate => CanonicalBlocks.input bound pool first pub fits (fields, gate)) words

include post oracle payload words in
/-- Final visible goodness retains the original complete prefix's good flag. -/
theorem prefix_good (good : goodView) : (scanCache).failed = false := by
  have afterGood := (OfferedRestoredExecution.good_iff enough pool first pub fits alpha beta outside terminal contexts components pre nonces post oracle answers selected payload words).mp good
  exact RestoredGeneratedSource.restored_good alpha beta current
    (SourceExecution.compileTyped enough terminal (post start.1.1 (some (selected, payload, words)))) scanCache
    (OfferedRestoredExecution.cache_invariant enough pool first pub fits alpha beta outside terminal contexts components pre nonces answers selected)
    (OfferedRestoredExecution.cache_consistent enough pool first pub fits alpha beta outside terminal contexts components pre nonces answers selected).first afterGood

include post oracle payload words in
theorem physical_good (good : goodView) :
    (PrefixCounting.observation alpha beta flat
      (SourceExecution.compileTyped enough terminal prefixClient) (empty _ _)).2.failed = false := by
  rw [OfferedPhysicalPrefix.visible_observation enough pool first pub fits contexts components pre nonces selected
    alpha beta outside terminal answers post oracle payload words good]
  exact prefix_good enough pool first pub fits contexts components pre nonces selected alpha beta outside terminal answers
    post oracle payload words good

include post oracle payload words in
/-- The recovered static source gives the actual enriched public pre-return;
its candidate and preparation addresses are not chosen from a new table. -/
theorem before_eval (good : goodView) :
    evalWithAnswerFn (QueryImpl.ofFn (liftFull tables))
      (SourceSigningPrephase.enrich enough contexts components pre).withQueryLog = start.1.1 := by
  have goodPrefix := physical_good enough pool first pub fits contexts components pre nonces selected
    alpha beta outside terminal answers post oracle payload words good
  have observed := OfferedPhysicalPrefix.visible_observation enough pool first pub fits contexts components pre nonces selected
    alpha beta outside terminal answers post oracle payload words good
  have replayed := CompletionExecution.byte_replay (by omega : 32 ≤ bound) alpha beta flat
    (OracleScript.compile terminal prefixClient) goodPrefix
  have returned := congrArg Prod.fst replayed
  change evalWithAnswerFn
    (QueryImpl.ofFn (CompletionExecution.byteSource (by omega : 32 ≤ bound)
      (PrefixCounting.observation alpha beta flat (SourceExecution.compileTyped enough terminal prefixClient) (empty _ _)).2))
    (OracleScript.compile terminal prefixClient) =
    (PrefixCounting.observation alpha beta flat (SourceExecution.compileTyped enough terminal prefixClient) (empty _ _)).1.1 at returned
  rw [observed] at returned
  simp only [OracleScript.compile_eval, OfferedPhysicalPrefix.physical,
    evalWithAnswerFn_bind, evalWithAnswerFn_pure] at returned
  exact returned

include post oracle payload words in
/-- The actual offered-prefix run supplies the literal preparation result
and leaves every field of the original cache unchanged. -/
theorem prepare_run (good : goodView) :
    (simulateQ (answer alpha beta flat)
      (SourceExecution.compileTyped enough terminal
        (PublicWitnessPrograms.prepare enough pool first pub fits (contexts start.1.1.1.1) start.1.1.1.2
          (nonces selected) words))).run scanCache = (patch, scanCache) := by
  have goodPrefix := physical_good enough pool first pub fits contexts components pre nonces selected
    alpha beta outside terminal answers post oracle payload words good
  let run := SourceExecution.fullRun alpha beta flat (SourceExecution.compileTyped enough terminal prefixClient) goodPrefix
  have observed := OfferedPhysicalPrefix.visible_observation enough pool first pub fits contexts components pre nonces selected
    alpha beta outside terminal answers post oracle payload words good
  have cacheEq : run.result.2 = scanCache := congrArg Prod.snd observed
  have replayed := CompletionExecution.byte_replay (by omega : 32 ≤ bound) alpha beta flat
    (OracleScript.compile terminal prefixClient) goodPrefix
  have logEq : run.result.1.2 = CausalByteHistory.relabel (by omega : 32 ≤ bound)
      (SourceScanTrace.rawLog tables prefixClient) := by
    have result := (congrArg Prod.snd replayed).symm
    change run.result.1.2 = CausalByteHistory.relabel (by omega)
      (SourceScanTrace.rawLog (CompletionExecution.byteSource (by omega) run.result.2, terminal) prefixClient) at result
    rwa [cacheEq] at result
  have included := OfferedPhysicalPrefix.candidate_included enough pool first pub fits contexts components pre nonces selected tables
  rw [before_eval enough pool first pub fits contexts components pre nonces selected alpha beta outside terminal answers
    post oracle payload words good] at included
  have prepared := PublicPatchPreparation.prepare_run enough tables pool first pub fits
    (contexts start.1.1.1.1) start.1.1.1.2 (nonces selected) words prefixClient included run logEq outside answers rfl
  rw [cacheEq] at prepared
  exact prepared

include post oracle payload words in
/-- The offered candidate itself supplies every selected first and second
cache entry, including the actual first-reply-dependent inner address. -/
theorem candidate_ready (good : goodView) :
    ∀ gate, (scanCache).first (CanonicalBlocks.input bound pool first pub fits (fields, gate)) =
      some (alpha (CanonicalBlocks.input bound pool first pub fits (fields, gate))) ∧
      ((scanCache).second (alpha (CanonicalBlocks.input bound pool first pub fits (fields, gate)))).isSome = true := by
  have goodPrefix := physical_good enough pool first pub fits contexts components pre nonces selected
    alpha beta outside terminal answers post oracle payload words good
  let run := SourceExecution.fullRun alpha beta flat (SourceExecution.compileTyped enough terminal prefixClient) goodPrefix
  have observed := OfferedPhysicalPrefix.visible_observation enough pool first pub fits contexts components pre nonces selected
    alpha beta outside terminal answers post oracle payload words good
  have cacheEq : run.result.2 = scanCache := congrArg Prod.snd observed
  have replayed := CompletionExecution.byte_replay (by omega : 32 ≤ bound) alpha beta flat
    (OracleScript.compile terminal prefixClient) goodPrefix
  have logEq : run.result.1.2 = CausalByteHistory.relabel (by omega : 32 ≤ bound)
      (SourceScanTrace.rawLog tables prefixClient) := by
    have result := (congrArg Prod.snd replayed).symm
    change run.result.1.2 = CausalByteHistory.relabel (by omega)
      (SourceScanTrace.rawLog (CompletionExecution.byteSource (by omega) run.result.2, terminal) prefixClient) at result
    rwa [cacheEq] at result
  have included := OfferedPhysicalPrefix.candidate_included enough pool first pub fits contexts components pre nonces selected tables
  rw [before_eval enough pool first pub fits contexts components pre nonces selected alpha beta outside terminal answers
    post oracle payload words good] at included
  obtain ⟨hidden, annotated, _⟩ := MinimalScanAnnotations.afterPreread_annotation enough tables pool first pub fits
    (contexts start.1.1.1.1) start.1.1.1.2 (nonces selected) prefixClient included run logEq outside answers rfl
  have fullIncluded : CausalErasure.full (MinimalScanAnnotations.candidate enough pool first pub fits run.alpha
      outside (contexts start.1.1.1.1) start.1.1.1.2 (nonces selected) hidden) ⊆ run.result.1.2 := by
    rw [annotated, logEq]
    intro entry member
    obtain ⟨original, present, rfl⟩ := List.mem_map.mp member
    exact List.mem_map.mpr ⟨original, included present, rfl⟩
  have ready := ReleasedScanRestore.candidate_ready enough pool first pub fits outside
    (contexts start.1.1.1.1) start.1.1.1.2 (nonces selected) hidden run fullIncluded
  rw [cacheEq] at ready
  exact ready

include post oracle payload words in
/-- The same actual prefix now runs the public eleven-query preparation
and original patched post. Its returned value and final shadow equal the
source view's restored execution, with no separately assumed readiness. -/
theorem post_run (good : goodView) :
    let publicResult := (simulateQ (answer alpha beta flat)
      (SourceExecution.compileTyped enough terminal
        (PublicWitnessPrograms.post enough pool first pub fits (contexts start.1.1.1.1) start.1.1.1.2
          (nonces selected) words (post start.1.1 (some (selected, payload, words)))))).run scanCache
    let restored := (simulateQ (answer alpha beta current)
      (SourceExecution.compileTyped enough terminal (post start.1.1 (some (selected, payload, words))))).run
      (RestoredPostCache.restore alpha beta current (RoutingSafety.capture scanCache))
    (publicResult.1, RoutingSafety.capture publicResult.2) =
      (restored.1, RoutingSafety.capture restored.2) := by
  have goodPrefix := physical_good enough pool first pub fits contexts components pre nonces selected
    alpha beta outside terminal answers post oracle payload words good
  let run := SourceExecution.fullRun alpha beta flat (SourceExecution.compileTyped enough terminal prefixClient) goodPrefix
  have observed := OfferedPhysicalPrefix.visible_observation enough pool first pub fits contexts components pre nonces selected
    alpha beta outside terminal answers post oracle payload words good
  have cacheEq : run.result.2 = scanCache := congrArg Prod.snd observed
  have replayed := CompletionExecution.byte_replay (by omega : 32 ≤ bound) alpha beta flat
    (OracleScript.compile terminal prefixClient) goodPrefix
  have logEq : run.result.1.2 = CausalByteHistory.relabel (by omega : 32 ≤ bound)
      (SourceScanTrace.rawLog tables prefixClient) := by
    have result := (congrArg Prod.snd replayed).symm
    change run.result.1.2 = CausalByteHistory.relabel (by omega)
      (SourceScanTrace.rawLog (CompletionExecution.byteSource (by omega) run.result.2, terminal) prefixClient) at result
    rwa [cacheEq] at result
  have included := OfferedPhysicalPrefix.candidate_included enough pool first pub fits contexts components pre nonces selected tables
  rw [before_eval enough pool first pub fits contexts components pre nonces selected alpha beta outside terminal answers
    post oracle payload words good] at included
  have actualGood := (OfferedRestoredExecution.good_iff enough pool first pub fits alpha beta outside terminal contexts components pre nonces post oracle answers selected payload words).mp good
  have runAlpha : run.alpha = alpha := rfl
  have runBeta : run.beta = beta := rfl
  have runFlat : run.flat = flat := rfl
  have result := PublicPatchPreparation.post_run enough tables pool first pub fits
    (contexts start.1.1.1.1) start.1.1.1.2 (nonces selected) words prefixClient included run logEq outside answers rfl
    (post start.1.1 (some (selected, payload, words))) (by rw [runAlpha, runBeta, cacheEq]; exact actualGood)
  simpa only [runAlpha, runBeta, runFlat, cacheEq, OfferedRestoredExecution.current] using result

end PQSBImprove.Security.OfferedPreparedExecution
