/- Actual generated root receipts determine the restored post's public pool
and the exact supported offer's disclosure record. These facts specialize
the visible accepted-spend classification without a supplied oracle equality
or prior-honesty premise. -/
import PQSBImprove.Security.OfferedFreshEvents
import PQSBImprove.Security.OfferedRecoveredRoots

set_option maxRecDepth 4096

namespace PQSBImprove.Security.GeneratedFreshClassification
open OracleComp OracleSpec Selection Segwit Sighash CanonicalFields Transaction
open TypedHashChain ByteOracleDomains ByteDoubleHash LazyDoubleHash CausalByteHistory
open Generator SigningWordFibers Introspection.Malleable Introspection.Script
open ConstructionRequests ReleasedContextHistory
open scoped Classical

/-- Source-local disclosure transport retains the exact payload and full
challenge returned by the supported request tree. -/
theorem disclosure {bound : Nat} (enough : 520 ≤ bound)
    (secrets : ProbComp (Fin 113 → Item)) (level : SourceSimulation.Level)
    (checker : (Fin 113 → Item) → WordBlock → GeneralPayload.Payload → Bool)
    (cells : Equiv.Perm KeyMaterial.Cell) (offsets : KeyMaterial.Cell → KeyMaterial.Offset)
    (alpha : Outside32 bound → Middle) (source : Input bound → Middle) (terminal : Input bound → Terminal)
    (roots : ∀ position, source (GeneratedPool.root (by omega : 60 ≤ bound) cells offsets position).val =
      GeneratedPool.tags (by omega : 60 ≤ bound) cells offsets alpha position)
    (tree : FixedScheduleSimulation.RequestTree)
    (supported : tree ∈ support (SourceSimulation.simulator level
      (HonestOracleLocality.key enough alpha (GeneratedRecovered.terminalBytes terminal) cells offsets).2))
    (payload : GeneralPayload.Payload) (words : WordBlock)
    (returned : (SourceSimulation.construction secrets level checker).simOut
      (liftTable (HonestOracleLocality.view enough alpha (GeneratedRecovered.terminalBytes terminal)))
      (HonestOracleLocality.key enough alpha (GeneratedRecovered.terminalBytes terminal) cells offsets) tree = some (payload, words)) :
    referencePool (OraclePrimitives.algorithms (source, terminal)).scriptHash (ReferenceKeys.references cells offsets) =
      GeneratedSourceExecution.pool enough alpha terminal cells offsets ∧
    RecoveredOfferedRequests.Facts (OracleDisclosure.tables (OraclePrimitives.algorithms (source, terminal)))
      (OracleDisclosure.secrets (ReferenceKeys.references cells offsets)) payload := by
  obtain ⟨assignment, present, family, observed, _, facts⟩ := RecoveredOfferedRequests.source_tree enough secrets level
    cells offsets alpha source terminal roots tree supported
  change (tree.run (base secrets)
    (liftTable (HonestOracleLocality.view enough alpha (GeneratedRecovered.terminalBytes terminal)))
    (HonestOracleLocality.key enough alpha (GeneratedRecovered.terminalBytes terminal) cells offsets) Requests.empty).map Prod.fst = _ at returned
  rw [observed] at returned
  have same := congrArg Prod.fst (Option.some.inj returned)
  dsimp only at same
  exact ⟨RecoveredOfferedRequests.source_pool enough cells offsets alpha source terminal roots, same ▸ facts⟩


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

/-- The source-local stage needs only generated root-cell agreement. The
actual-prefix specialization below supplies that agreement from execution. -/
theorem accepted_of_roots
    (generatedPool : pool = GeneratedSourceExecution.pool enough alpha terminal cells offsets)
    (roots : ∀ position : Fin 113, (CompletionExecution.byteSource (by omega : 32 ≤ bound) actualResult.2) (GeneratedPool.root (by omega : 60 ≤ bound) cells offsets position).val =
      GeneratedPool.tags (by omega : 60 ≤ bound) cells offsets alpha position)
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
    ∃ evidence : RestoredAcceptedSpend.Evidence (by omega : 32 ≤ bound) sourceTables references (55 + level.val) pub coins candidate
        actualResult.1.1 (unlabel (by omega : 32 ≤ bound) actualResult.1.2),
      (¬ (WitnessPayloadDecoder.decode (OraclePrimitives.algorithms sourceTables) pool evidence.checked.reported.witness).Derivable
        (OraclePrimitives.algorithms sourceTables) payload.full) ∨
      OfferedFreshClassification.Counted large pool (55 + level.val) pub pubFits fits alpha beta outside terminal contexts builders pre
        nonces publicPost coins raw index answers selected payload words references (OfferedRetainedProbability.first_supported level)
        (CurveForgerBound.openingSet payload) (CurveForgerBound.tagSet payload) := by
  have facts := disclosure enough secrets level checker cells offsets alpha sourceTables.1 terminal roots tree supported payload words returned
  have unique : Function.Injective pool := by
    rw [generatedPool]
    exact (GeneratedSourceExecution.guard_iff enough alpha terminal cells offsets).mp guarded
  exact OfferedFreshClassification.accepted large pool (55 + level.val) pub pubFits fits alpha beta outside terminal contexts builders pre
    nonces publicPost coins raw index oracle answers selected payload words references (OfferedRetainedProbability.first_supported level)
    unique payload.full (CurveForgerBound.openingSet payload) (CurveForgerBound.tagSet payload)
    facts.2.1 (generatedPool.trans facts.1.symm) uncached safe verified fresh


/-- Actual generated setup and restored final goodness discharge every
root, recovered-pool and disclosure-honesty obligation. The two setup
identities merely name the literal loader and its alpha-derived pool; they
are reflexive at the concrete joint experiment. -/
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
    ∃ evidence : RestoredAcceptedSpend.Evidence (by omega : 32 ≤ bound) sourceTables references (55 + level.val) pub coins candidate
        actualResult.1.1 (unlabel (by omega : 32 ≤ bound) actualResult.1.2),
      (¬ (WitnessPayloadDecoder.decode (OraclePrimitives.algorithms sourceTables) pool evidence.checked.reported.witness).Derivable
        (OraclePrimitives.algorithms sourceTables) payload.full) ∨
      OfferedFreshClassification.Counted large pool (55 + level.val) pub pubFits fits alpha beta outside terminal contexts builders pre
        nonces publicPost coins raw index answers selected payload words references (OfferedRetainedProbability.first_supported level)
        (CurveForgerBound.openingSet payload) (CurveForgerBound.tagSet payload) := by
  have good := (OfferedRestoredExecution.good_iff enough pool (55 + level.val) pub fits alpha beta outside terminal contexts components pre
    nonces postProgram oracle answers selected payload words).mp safe.1
  change actualResult.2.failed = false at good
  have roots := OfferedRecoveredRoots.recovered enough pool (55 + level.val) pub fits cells offsets alpha beta outside terminal contexts components
    publicPre pre nonces postProgram answers selected payload words generated good
  exact accepted_of_roots large level pool pub pubFits cells offsets alpha beta terminal fits outside contexts builders pre nonces publicPost
    coins raw index answers selected payload words generatedPool roots secrets checker tree supported returned guarded uncached safe verified fresh

end PQSBImprove.Security.GeneratedFreshClassification
