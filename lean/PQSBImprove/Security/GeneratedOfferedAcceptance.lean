/- The exact qualified offered source base event is an actual accepted
outcome of the public honest-request interpreter. Every source, prefix,
patch preparation, verifier witness and decoder cache fact is derived from
the same generated execution. The caller supplies no semantic event bridge. -/
import PQSBImprove.Security.OfferedDecodedExecution
import PQSBImprove.Security.OfferedVerifiedEvidence

noncomputable section
namespace PQSBImprove.Security.GeneratedOfferedAcceptance
open OracleComp OracleSpec Selection Segwit Sighash CanonicalFields Transaction
open TypedHashChain ByteOracleDomains ByteDoubleHash LazyDoubleHash CausalByteHistory
open Generator SigningWordFibers Introspection.Malleable WitnessBaseReduction
open scoped Classical

variable {bound count : Nat} {Before Value : Type}
    (large : 4000000 ≤ bound) (level : SourceSimulation.Level) (pool : Bytecode.CommitmentPool) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (cells : Equiv.Perm KeyMaterial.Cell) (offsets : KeyMaterial.Cell → KeyMaterial.Offset)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (terminal : Input bound → Terminal)
local notation "enough" => (Nat.le_trans (by decide : 520 ≤ 4000000) large)
variable (fits : blockBound pool (55 + level.val) pub ≤ bound)
    (outside : CanonicalBlocks.Other bound pool (55 + level.val) pub fits → Curve.DigestSampling.Word)
    (contexts : Before → Context) (builders : ∀ before, GeneratedSourceExecution.Builder (contexts before))
    (pre : OracleComp (SharedBaseQueries.RawSpec bound) Before)
    (nonces : Fin count → SourceByteBounds.Nonce)
    (publicPost : SourceExecution.Prior bound Before → SourceExecution.Release count GeneralPayload.Payload →
      OracleComp (SharedBaseQueries.RawSpec bound) Value)
    (coins : UtxoSet) (raw : Value → Bytes) (index : Value → Nat)
    (answers : AdaptiveBlocks.Answers Fields) (selected : Fin count) (payload : GeneralPayload.Payload) (words : WordBlock)

local notation "components" => GeneratedSourceExecution.components enough contexts builders
local notation "references" => ReferenceKeys.references cells offsets
local notation "oracle" => liftTable (HonestOracleLocality.view enough alpha (GeneratedRecovered.terminalBytes terminal))
local notation "key" => HonestOracleLocality.key enough alpha (GeneratedRecovered.terminalBytes terminal) cells offsets
local notation "candidate" => (fun value => RawAcceptedPrefix.Candidate.mk (raw value) (index value))
local notation "postProgram" => OfferedFreshClassification.post large pool (55 + level.val) pub pubFits terminal publicPost coins raw index
local notation "original" => PrefixCounting.flat bound pool (55 + level.val) pub fits outside answers
local notation "split" => SourceExecution.compileTyped enough terminal (OracleComp.withQueryLog (SourceSigningPrephase.enrich enough contexts components pre))
local notation "before" => PrefixCounting.observation alpha beta original split (empty (Outside32 bound) Middle)
local notation "labels" => OfferedRestoredExecution.labels enough pool (55 + level.val) pub fits alpha beta outside terminal contexts components pre nonces answers selected
local notation "current" => OfferedRestoredExecution.current enough pool (55 + level.val) pub fits alpha beta outside terminal contexts components pre nonces answers selected words
local notation "cache" => PrefixCounting.observation alpha beta original (RoutingPrefix.scan labels) (Prod.snd before)
local notation "client" => SourceExecution.compileTyped enough terminal (postProgram (Prod.fst (Prod.fst before)) (some (selected, payload, words)))
local notation "actualResult" => PrefixCounting.observation alpha beta current client (RestoredPostCache.restore alpha beta current (RoutingSafety.capture (Prod.snd cache)))
local notation "sourceTables" => (CompletionExecution.byteSource (by omega : 32 ≤ bound) (Prod.snd actualResult), terminal)
local notation "sourceView" => OfferedFreshClassification.view large pool (55 + level.val) pub pubFits fits alpha beta outside terminal contexts builders pre nonces publicPost coins raw index oracle answers selected payload words
local notation "preStrategy" => SourceSigningPrephase.preStrategy enough pool (55 + level.val) pub fits alpha beta outside terminal contexts components pre
local notation "indices" => SourceSigningPrephase.indices enough pool (55 + level.val) pub fits outside contexts nonces
local notation "postStrategy" => SourceExecution.postStrategy enough pool (55 + level.val) pub fits contexts nonces postProgram alpha beta outside terminal

local notation "fields" => SourceComponentLocality.label bound enough pool (55 + level.val) pub fits outside
  (contexts before.1.1.1.1) before.1.1.1.2 (nonces selected)
local notation "selectedInputs" => (fun gate => CanonicalBlocks.input bound pool (55 + level.val) pub fits (fields, gate))
local notation "patch" => PublicPatchRouting.patch alpha selectedInputs words
local notation "rawPost" => publicPost before.1.1 (some (selected, payload, words))

local notation "output" => (fun prior release => CompletedWitnessBase.output large terminal pool (55 + level.val) pub pubFits coins raw index (publicPost prior release))
local notation "decoded" => PrefixCounting.observation alpha beta original
  (SourceExecution.compileTyped enough terminal (RecoveredWitnessBase.patchedDecoder enough patch
    (output before.1.1 (some (selected, payload, words))))) cache.2

/-- The physical interpreter preserves the actual full request record and
returns its accepted pair at its actual final good cache. -/
theorem accepted
    (generatedPool : pool = GeneratedSourceExecution.pool enough alpha terminal cells offsets)
    (publicPre : Bytecode.CommitmentPool → OracleComp (SharedBaseQueries.RawSpec bound) Before)
    (generated : pre = GeneratedSourcePrephase.generated (by omega : 60 ≤ bound) cells offsets terminal publicPre)
    (secrets : ProbComp (Fin 113 → Item))
    (tree : FixedScheduleSimulation.RequestTree) (bounded : tree.Within 0)
    (returned : tree.run (ConstructionRequests.base secrets) oracle key Requests.empty =
      some ((payload, words), payload.full))
    (occurs : GeneratedOfferedProbability.BaseEvent large level pool pub pubFits cells offsets alpha beta terminal fits outside
      contexts builders pre nonces publicPost coins raw index answers selected payload words secrets) :
    let result := (simulateQ (DeferredPrivateTables.answer alpha beta original)
      (SourceExecution.compileTyped enough terminal
        (OfferedBaseProgram.physical enough pool (55 + level.val) pub fits contexts components pre nonces output
          key (some (selected, FullSourceSimulation.liftTree enough tree)) Requests.empty))).run (empty _ _)
    result.2.failed = false ∧
      BaseClassifier.accepted enough secrets
        (liftFull (CompletionExecution.byteSource (by omega : 32 ≤ bound) result.2, terminal)) (key, result.1) := by
  obtain ⟨proof⟩ := OfferedVerifiedEvidence.qualified large level pool pub pubFits cells offsets alpha beta terminal fits outside
    contexts builders pre nonces publicPost coins raw index answers selected payload words generatedPool publicPre generated occurs.1
  have safe := occurs.1.2.2.1.2
  have good := (OfferedRestoredExecution.good_iff enough pool (55 + level.val) pub fits alpha beta outside terminal contexts components pre
    nonces postProgram oracle answers selected payload words).mp safe.1
  have roots := OfferedRecoveredRoots.recovered enough pool (55 + level.val) pub fits cells offsets alpha beta outside terminal contexts components
    publicPre pre nonces postProgram answers selected payload words generated good
  have poolEq := RecoveredOfferedRequests.source_pool enough cells offsets alpha sourceTables.1 terminal roots
  have ready := OfferedPreparedExecution.candidate_ready enough pool (55 + level.val) pub fits contexts components pre nonces selected
    alpha beta outside terminal answers postProgram oracle payload words safe.1
  have consistent := OfferedRestoredExecution.cache_consistent enough pool (55 + level.val) pub fits alpha beta outside terminal
    contexts components pre nonces answers selected
  have invariant := OfferedRestoredExecution.cache_invariant enough pool (55 + level.val) pub fits alpha beta outside terminal
    contexts components pre nonces answers selected
  have injective : Function.Injective selectedInputs := by
    intro left right same
    exact congrArg Prod.snd ((CanonicalBlocks.input_injective bound pool (55 + level.val) pub fits) same)
  have patchedFlat : LocalPatchCache.flatPatch selectedInputs (PublicPatchRouting.values words) original = current :=
    PublicPatchRouting.flatPatch_block pool (55 + level.val) pub fits outside answers fields words
  have accepted := RestoredDecodedAcceptance.accepted large alpha beta original terminal selectedInputs words injective
    pool (OfferedRetainedProbability.first_supported level) pub pubFits coins raw index rawPost cache.2 consistent invariant
    (fun gate => (ready gate).1) (fun gate => (ready gate).2)
    (by rw [patchedFlat]; exact good) references
  rw [patchedFlat] at accepted
  have win := occurs.2
  unfold GeneratedOfferedWitness.BaseWin at win
  simp only [SourceExecution.forget_observation] at win
  have accepted := accepted (generatedPool.trans poolEq.symm) proof secrets key payload.full win
  have executed := OfferedDecodedExecution.run large level pool pub pubFits fits cells offsets alpha beta terminal outside
    contexts builders publicPre pre generated nonces publicPost coins raw index answers selected payload words secrets tree bounded returned safe.1
  dsimp only
  rw [executed]
  exact ⟨accepted.2.1, accepted.2.2⟩

end PQSBImprove.Security.GeneratedOfferedAcceptance
