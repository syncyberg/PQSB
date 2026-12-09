/- Generated offered-spend classification reaches the public local-patch
base event using the actual prefix cache and actual restored evidence.
Selected-address readiness, root values, prior honesty and tag separation
are all derived from that same offered execution. Whole-program public
interpreter alignment is a subsequent composition, not assumed here. -/
import PQSBImprove.Security.GeneratedFreshClassification
import PQSBImprove.Security.OfferedTagSafety
import PQSBImprove.Security.RestoredWitnessBase
import PQSBImprove.Security.OfferedPreparedExecution

noncomputable section
namespace PQSBImprove.Security.GeneratedOfferedWitness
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

/-- This is the public decoder's ordinary base winning event under the
original recovered source of the actual locally patched post execution. -/
def BaseWin (secrets : ProbComp (Fin 113 → Item)) : Prop :=
  let old := (simulateQ (DeferredPrivateTables.answer alpha beta original)
    (SourceExecution.compileTyped enough terminal
      (PublicWitnessPrograms.execute (by omega : 32 ≤ bound) patch
        (postProgram before.1.1 (some (selected, payload, words)))))).run cache.2
  WinsFrom (fullScheme bound (by omega) (PatchedWitnessDecoder.base secrets))
    (liftFull (CompletionExecution.byteSource (by omega : 32 ≤ bound) old.2, terminal)) key
    (PublicOfferedWitness.finish (RecoveredWitnessBase.patchedDecoder enough patch
      (RawWitnessAdapter.program pool coins candidate rawPost))) payload.full

/-- The generated setup, visible safety and actual offer supply every
source and cache fact required by the public decoder reduction. -/
theorem nonderived
    (generatedPool : pool = GeneratedSourceExecution.pool enough alpha terminal cells offsets)
    (publicPre : Bytecode.CommitmentPool → OracleComp (SharedBaseQueries.RawSpec bound) Before)
    (generated : pre = GeneratedSourcePrephase.generated (by omega : 60 ≤ bound) cells offsets terminal publicPre)
    (secrets : ProbComp (Fin 113 → Item))
    (checker : (Fin 113 → Item) → WordBlock → GeneralPayload.Payload → Bool)
    (tree : FixedScheduleSimulation.RequestTree) (supported : tree ∈ support (SourceSimulation.simulator level key.2))
    (returned : (SourceSimulation.construction secrets level checker).simOut oracle key tree = some (payload, words))
    (guarded : GuardedSigning.Guard oracle key)
    (safe : SourceViewSafety.Safe enough pool (55 + level.val) pub fits outside alpha contexts nonces sourceView)
    (evidence : RestoredAcceptedSpend.Evidence (by omega : 32 ≤ bound) sourceTables references (55 + level.val) pub coins candidate
      actualResult.1.1 (unlabel (by omega : 32 ≤ bound) actualResult.1.2))
    (notDerived : ¬ (WitnessPayloadDecoder.decode (OraclePrimitives.algorithms sourceTables) pool evidence.checked.reported.witness).Derivable
      (OraclePrimitives.algorithms sourceTables) payload.full) :
    BaseWin large level pool pub pubFits cells offsets alpha beta terminal fits outside contexts builders pre nonces publicPost
      coins raw index answers selected payload words secrets := by
  have good := (OfferedRestoredExecution.good_iff enough pool (55 + level.val) pub fits alpha beta outside terminal contexts components pre
    nonces postProgram oracle answers selected payload words).mp safe.1
  have roots := OfferedRecoveredRoots.recovered enough pool (55 + level.val) pub fits cells offsets alpha beta outside terminal contexts components
    publicPre pre nonces postProgram answers selected payload words generated good
  have facts := GeneratedFreshClassification.disclosure enough secrets level checker cells offsets alpha sourceTables.1 terminal
    roots tree supported payload words returned
  have unique : Function.Injective pool := by
    rw [generatedPool]
    exact (GeneratedSourceExecution.guard_iff enough alpha terminal cells offsets).mp guarded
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
  have publicKey : key.2 = fun position => embedTerminal (pool position) := by
    rw [generatedPool]
    rfl
  have outsideRoots : ∀ position, (bytes (key.1 position)).length ≠ 32 := by
    intro position
    simp only [HonestOracleLocality.key, HonestOracleLocality.roots, bytes_referenceItem,
      ReferenceKeys.references_bytes_length]
    decide
  have rootValues : ∀ position, (PatchedWitnessDecoder.typed sourceTables).1 (key.1 position) =
      GeneratedPool.tags (by omega : 60 ≤ bound) cells offsets alpha position := by
    intro position
    simp only [PatchedWitnessDecoder.typed, OracleDisclosure.tables, OraclePrimitives.algorithms,
      dite_eq_left ((bytes_bound (key.1 position)).trans enough)]
    have sameInput : ofBytes (bytes (key.1 position)) ((bytes_bound _).trans enough) =
        (GeneratedPool.root (by omega : 60 ≤ bound) cells offsets position).val :=
      bytes_injective bound (by rw [bytes_ofBytes, GeneratedPool.root_bytes]; rfl)
    rw [sameInput]
    exact roots position
  have different := OfferedTagSafety.view_disjoint enough pool (55 + level.val) pub fits alpha beta outside terminal
    cells offsets publicPre contexts components pre generated nonces postProgram oracle answers selected payload words safe.2
  have applied := RestoredWitnessBase.evidence large alpha beta original terminal selectedInputs words injective
    pool (55 + level.val) pub pubFits coins raw index rawPost cache.2 consistent invariant
    (fun gate => (ready gate).1) (fun gate => (ready gate).2)
    (by rw [patchedFlat]; exact good) references secrets key payload.full
  dsimp only at applied
  rw [patchedFlat] at applied
  exact applied (generatedPool.trans facts.1.symm) evidence publicKey unique outsideRoots facts.2.1.1 notDerived
    (GeneratedPool.tags (by omega : 60 ≤ bound) cells offsets alpha) rootValues different

/-- Actual visible acceptance and transaction novelty reach the two charged
curve/window events or the public local-patch base win. The same generated
setup and supported offer discharge all intermediate source premises. -/
theorem accepted
    (generatedPool : pool = GeneratedSourceExecution.pool enough alpha terminal cells offsets)
    (publicPre : Bytecode.CommitmentPool → OracleComp (SharedBaseQueries.RawSpec bound) Before)
    (generated : pre = GeneratedSourcePrephase.generated (by omega : 60 ≤ bound) cells offsets terminal publicPre)
    (secrets : ProbComp (Fin 113 → Item))
    (checker : (Fin 113 → Item) → WordBlock → GeneralPayload.Payload → Bool)
    (tree : FixedScheduleSimulation.RequestTree) (supported : tree ∈ support (SourceSimulation.simulator level key.2))
    (returned : (SourceSimulation.construction secrets level checker).simOut oracle key tree = some (payload, words))
    (guarded : GuardedSigning.Guard oracle key)
    (uncached : ¬ FreshReleasedLabel.Cached indices
      (IndexedOfferedSimulation.afterRelease oracle preStrategy indices postStrategy answers (selected, payload, words)))
    (safe : SourceViewSafety.Safe enough pool (55 + level.val) pub fits outside alpha contexts nonces sourceView)
    (verified : sourceView.2.2.1.1.2.1 = true)
    (fresh : SpendingNovelty.Fresh (raw sourceView.2.2.1.1.1) (index sourceView.2.2.1.1.1) coins
      (some ((contexts sourceView.1.1.1.1).withNonce (nonces selected).1 (nonces selected).2))) :
    OfferedFreshClassification.Window large pool (55 + level.val) pub pubFits fits alpha beta outside terminal contexts builders pre nonces publicPost coins raw index answers selected payload words ∨
    OfferedFreshClassification.Counted large pool (55 + level.val) pub pubFits fits alpha beta outside terminal contexts builders pre
      nonces publicPost coins raw index answers selected payload words references (OfferedRetainedProbability.first_supported level)
      (CurveForgerBound.openingSet payload) (CurveForgerBound.tagSet payload) ∨
    BaseWin large level pool pub pubFits cells offsets alpha beta terminal fits outside contexts builders pre nonces publicPost
      coins raw index answers selected payload words secrets := by
  have classified := GeneratedFreshClassification.accepted large level pool pub pubFits cells offsets alpha beta terminal
    fits outside contexts builders pre nonces publicPost coins raw index answers selected payload words
    generatedPool publicPre generated secrets checker tree supported returned guarded uncached safe verified fresh
  rcases classified with window | ⟨evidence, notDerived | counted⟩
  · exact Or.inl window
  · exact Or.inr (Or.inr (nonderived large level pool pub pubFits cells offsets alpha beta terminal fits outside contexts builders pre
      nonces publicPost coins raw index answers selected payload words generatedPool publicPre generated secrets checker tree supported
      returned guarded safe evidence notDerived))
  · exact Or.inr (Or.inl counted)

end PQSBImprove.Security.GeneratedOfferedWitness
