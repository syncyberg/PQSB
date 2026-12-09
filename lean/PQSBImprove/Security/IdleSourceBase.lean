/- Connect the actual visible idle source event to its physical checked
program and ordinary public base output. Every report and raw receipt comes
from the same execution. Only the actual post log supplies collision safety;
discarded scan responses are never assumed safe after source comparison. -/
import PQSBImprove.Security.VisibleVerifierSafety

noncomputable section
namespace PQSBImprove.Security.IdleSourceBase
open OracleComp OracleSpec Selection Segwit Transaction Sighash CanonicalFields
open TypedHashChain ByteOracleDomains ByteDoubleHash LazyDoubleHash
open Generator SigningWordFibers Introspection.Malleable WitnessBaseReduction

variable {bound count : Nat} {Before Value : Type}
    (large : 4000000 ≤ bound) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (fits : blockBound pool first pub ≤ bound)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
    (terminal : Input bound → Terminal) (contexts : Before → Context)
    (components : ∀ before, FullChallengeProgram.ComponentFits bound (contexts before))
    (pre : OracleComp (SharedBaseQueries.RawSpec bound) Before)
    (nonces : Fin count → SourceByteBounds.Nonce)
    (post : SourceExecution.Prior bound Before → SourceExecution.Release count GeneralPayload.Payload →
      OracleComp (SharedBaseQueries.RawSpec bound) Value)
    (coins : UtxoSet) (raw : Value → Bytes) (index : Value → Nat)
    (oracle : UpstreamTable) (answers : AdaptiveBlocks.Answers Fields)

local notation "enough" => (Nat.le_trans (by decide : 520 ≤ 4000000) large)
local notation "flat" => PrefixCounting.flat bound pool first pub fits outside answers
local notation "checkedPost" => (fun prior release => SourcePostCompletion.checked large terminal pool first pub pubFits coins raw index (post prior release))
local notation "visible" => IdlePhaseAlignment.view enough pool first pub fits alpha beta outside terminal contexts components pre nonces checkedPost oracle answers
local notation "before" => IdlePhaseAlignment.before enough pool first pub fits alpha beta outside terminal contexts components pre answers
local notation "scan" => PrefixCounting.observation alpha beta flat
  (RoutingPrefix.scan (IdlePhaseAlignment.labels enough pool first pub fits alpha beta outside terminal contexts components pre nonces answers)) before.2
local notation "after" => IdlePhaseAlignment.actual enough pool first pub fits alpha beta outside terminal contexts components pre nonces checkedPost answers
local notation "original" => IdlePhysicalExecution.physical enough pool first pub fits contexts components pre nonces post
local notation "whole" => SourceExecution.compileTyped enough terminal
  (SourcePostCompletion.checked large terminal pool first pub pubFits coins
    (raw ∘ (Prod.snd : SourceExecution.Prior bound Before × Value → Value)) (index ∘ Prod.snd) original)
local notation "actual" => PrefixCounting.observation alpha beta flat whole (empty _ _)
local notation "tables" => ((CompletionExecution.byteSource (by omega : 32 ≤ bound) actual.2, terminal) : FullTables bound)

/-- The report inside the actual idle view is exactly the report of one
whole physical client followed by the same verifier/completion. -/
theorem phases (good : SourceViewSafety.Good enough pool first pub fits outside alpha contexts nonces visible) :
    actual = (((IdlePostCompletion.pack coins raw index (before.1.1, after.1.1)),
      before.1.2 ++ scan.1.2 ++ after.1.2), after.2) := by
  have physical := IdlePhysicalExecution.visible_observation enough pool first pub fits contexts components pre nonces
    checkedPost alpha beta outside terminal answers oracle good
  have completed := congrArg (fun client => PrefixCounting.observation alpha beta flat
    (SourceExecution.compileTyped enough terminal client) (empty _ _))
    (IdlePostCompletion.checked_physical large terminal pool first pub pubFits fits contexts components pre nonces post coins raw index)
  have mapped : SourceExecution.compileTyped enough terminal
      (IdlePostCompletion.pack coins raw index <$>
        IdlePhysicalExecution.physical enough pool first pub fits contexts components pre nonces checkedPost) =
      IdlePostCompletion.pack coins raw index <$>
        SourceExecution.compileTyped enough terminal
          (IdlePhysicalExecution.physical enough pool first pub fits contexts components pre nonces checkedPost) := by
    simp only [SourceExecution.compileTyped, OracleScript.compile, ByteDoubleHash.compile, simulateQ_map]
  rw [mapped, GeneratedPhysicalCompletion.map_observation, physical] at completed
  exact completed

theorem suffix_safe (safe : SourceViewSafety.Safe enough pool first pub fits outside alpha contexts nonces visible) :
    let value := evalWithAnswerFn (QueryImpl.ofFn tables.1) (OracleScript.compile terminal original)
    ¬ RawCollisionBound.Collision (tableQueryLog
      (RawCheckedMetadata.complete large terminal pool first pub pubFits (raw value.2) (index value.2) coins) tables.1) := by
  dsimp only
  have actualEq := phases large pool first pub pubFits fits alpha beta outside terminal contexts components pre nonces post coins raw index oracle answers safe.1
  have afterGood := (IdlePhaseAlignment.good_iff enough pool first pub fits alpha beta outside terminal contexts components pre nonces checkedPost oracle answers).mp safe.1
  have good : actual.2.failed = false := by rw [actualEq]; exact afterGood
  have included : after.1.2 ⊆ actual.1.2 := by
    rw [actualEq]
    exact List.subset_append_right _ _
  have postSafe := VisibleVerifierSafety.post_safe enough pool first pub fits outside alpha contexts nonces visible safe.2
  rw [IdlePhaseAlignment.post_eq] at postSafe
  have suffixSafe := VisibleVerifierSafety.suffix_safe large alpha beta flat terminal whole good scan.2
    pool first pub pubFits coins raw index (post before.1.1 none) included postSafe
  have postReturned := VisibleVerifierSafety.checked_result large alpha beta flat terminal whole good scan.2
    pool first pub pubFits coins raw index (post before.1.1 none) included
  have postValue := congrArg Sigma.fst postReturned
  rw [RawAcceptedPrefix.original_result large tables] at postValue
  change evalWithAnswerFn (QueryImpl.ofFn tables.1) (OracleScript.compile terminal (post before.1.1 none)) = after.1.1.1 at postValue
  have replay := CompletionExecution.byte_replay (by omega : 32 ≤ bound) alpha beta flat
    (OracleScript.compile terminal (SourcePostCompletion.checked large terminal pool first pub pubFits coins
      (fun value : SourceExecution.Prior bound Before × Value => raw value.2) (fun value => index value.2) original)) good
  have returned := (congrArg (evalWithAnswerFn (QueryImpl.ofFn tables.1))
    (SourcePostCompletion.checked_compile large terminal pool first pub pubFits coins
      (fun value : SourceExecution.Prior bound Before × Value => raw value.2) (fun value => index value.2) original)).symm.trans
    (congrArg Prod.fst replay)
  have wholeValue := congrArg (fun result : SourcePostCompletion.Checked bound (SourceExecution.Prior bound Before × Value)
      (fun value => raw value.2) (fun value => index value.2) coins => result.1.2) returned
  rw [RawAcceptedPrefix.original_result large tables] at wholeValue
  change (evalWithAnswerFn (QueryImpl.ofFn tables.1) (OracleScript.compile terminal original)).2 = actual.1.1.1.2 at wholeValue
  have selected := congrArg (fun result => result.1.1.1.2) actualEq
  have wholeValue := wholeValue.trans selected
  dsimp only at suffixSafe
  rw [postValue] at suffixSafe
  rw [wholeValue]
  exact suffixSafe

local notation "emitted" => PrefixCounting.observation alpha beta flat
  (SourceExecution.compileTyped enough terminal (IdleBaseProgram.instrumented enough pool first pub fits contexts components pre nonces
    (fun prior => post prior none)
    (fun _ => RawWitnessAdapter.output pool coins (fun value => RawAcceptedPrefix.Candidate.mk (raw value) (index value)))
    (fun _ => CheckedIdleTrees.suffix large first pub pubFits coins raw index terminal pool))) (empty _ _)

/-- Actual visible accepted idle execution produces a literal base event.
No extra collision/trace/cache premise remains: visible post safety supplies
the precise verifier exception, and the executed verifier supplies the trace.
The generated-root wrapper separately derives the named key/pool identities. -/
theorem accepted (references : Fin 113 → ReferenceOpening)
    (supported : first ∈ [55, 56, 57, 58])
    (secrets : ProbComp (Fin 113 → Item)) (key : ByteChainSecurity.Key)
    (safe : SourceViewSafety.Safe enough pool first pub fits outside alpha contexts nonces visible)
    (verified : visible.2.2.1.1.2.1 = true)
    (poolEq : pool = referencePool (OraclePrimitives.algorithms tables).scriptHash references)
    (publicKey : key.2 = fun index => embedTerminal (pool index)) (unique : Function.Injective pool) :
    emitted.2 = after.2 ∧ emitted.2.failed = false ∧
      BaseClassifier.accepted enough secrets
        (liftFull (CompletionExecution.byteSource (by omega) emitted.2, terminal))
        (key, some (emitted.1.1.1, emitted.1.1.2, Requests.empty)) := by
  have actualEq := phases large pool first pub pubFits fits alpha beta outside terminal contexts components pre nonces post coins raw index oracle answers safe.1
  have afterGood := (IdlePhaseAlignment.good_iff enough pool first pub fits alpha beta outside terminal contexts components pre nonces checkedPost oracle answers).mp safe.1
  have good : actual.2.failed = false := by rw [actualEq]; exact afterGood
  have verifiedPost : after.1.1.2.1 = true := by
    rw [IdlePhaseAlignment.post_eq] at verified
    exact verified
  have accepts : actual.1.1.2.1 = true := by
    rw [actualEq]
    exact verifiedPost
  have replay := CompletionExecution.byte_replay (by omega : 32 ≤ bound) alpha beta flat
    (OracleScript.compile terminal (SourcePostCompletion.checked large terminal pool first pub pubFits coins
      (raw ∘ (Prod.snd : SourceExecution.Prior bound Before × Value → Value)) (index ∘ Prod.snd) original)) good
  have returned := (congrArg (evalWithAnswerFn (QueryImpl.ofFn tables.1))
    (SourcePostCompletion.checked_compile large terminal pool first pub pubFits coins
      (raw ∘ (Prod.snd : SourceExecution.Prior bound Before × Value → Value)) (index ∘ Prod.snd) original)).symm.trans
    (congrArg Prod.fst replay)
  have tableAccepted : (evalWithAnswerFn (QueryImpl.ofFn tables.1)
      (RawAcceptedPrefix.complete large terminal pool first pub pubFits coins
        (fun value : SourceExecution.Prior bound Before × Value => ⟨raw value.2, index value.2⟩)
        (OracleScript.compile terminal original))).2.1 = true := by
    exact (congrArg (fun result => result.2.1) returned).trans accepts
  obtain ⟨proof⟩ := (VerifierSuffixEvidence.evidence large tables references pool poolEq supported pub pubFits coins
    (fun value : SourceExecution.Prior bound Before × Value => ⟨raw value.2, index value.2⟩)
    (OracleScript.compile terminal original) tableAccepted).resolve_left
      (suffix_safe large pool first pub pubFits fits alpha beta outside terminal contexts components pre nonces post coins raw index oracle answers safe)
  have decodedEq := IdleCheckedAcceptance.decode_from_evidence large alpha beta flat terminal references pool supported pub pubFits coins
    (raw ∘ (Prod.snd : SourceExecution.Prior bound Before × Value → Value)) (index ∘ Prod.snd) original good poolEq proof
  have programEq := congrArg (fun client =>
    let observed := PrefixCounting.observation alpha beta flat
      (SourceExecution.compileTyped enough terminal client) (empty _ _)
    (observed.1.1, observed.2))
    (IdlePostCompletion.decoded_physical large terminal pool first pub pubFits fits contexts components pre nonces post coins raw index)
  have decodedEq := programEq.symm.trans decodedEq
  have cacheEq := congrArg Prod.snd decodedEq
  have pairEq := congrArg Prod.fst decodedEq
  refine ⟨cacheEq.trans (congrArg Prod.snd actualEq), cacheEq ▸ good, ?_⟩
  rw [cacheEq]
  change (fullScheme bound enough (PatchedWitnessDecoder.base secrets)).verify (liftFull tables) key.2
    emitted.1.1.1 emitted.1.1.2 = true ∧
    (emitted.1.1.1, emitted.1.1.2) ∉ (fullScheme bound enough (PatchedWitnessDecoder.base secrets)).mall
      (liftFull tables) key.2 Requests.empty
  rw [show (emitted.1.1.1, emitted.1.1.2) = emitted.1.1 from rfl, pairEq]
  constructor
  · rw [PublicOfferedWitness.full_verify, publicKey]
    exact IdleAcceptedWitness.permissive_verified (OraclePrimitives.algorithms tables) pool unique
      proof.reported.prepared.context first pub proof.reported.witness
      (WitnessPayloadDecoder.bounded_of_items _ proof.bounded) proof.trace (by simpa only [← poolEq] using proof.valid) secrets
  · rw [Scheme.mall_empty]
    exact Set.notMem_empty _

end PQSBImprove.Security.IdleSourceBase
