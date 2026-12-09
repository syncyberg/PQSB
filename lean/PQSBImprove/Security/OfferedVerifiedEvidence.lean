/- Extract the actual accepted witness and all completion receipts directly
from the visible offered execution. The verifier result and visible raw
collision exclusion suffice; no curve/counting classification, no-prediction
branch or nonderivability premise is needed. Actual generated root receipts
supply the recovered public pool in the generated endpoint. -/
import PQSBImprove.Security.GeneratedOfferedProbability
import PQSBImprove.Security.VisibleVerifierSafety

namespace PQSBImprove.Security.OfferedVerifiedEvidence
open OracleComp OracleSpec Selection Segwit Sighash CanonicalFields Transaction
open TypedHashChain ByteOracleDomains ByteDoubleHash LazyDoubleHash CausalByteHistory
open Generator SigningWordFibers Introspection.Malleable Introspection.Script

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

/-- The visible post collision guard eliminates the actual differing-script
alternative of the charged raw verifier. The resulting evidence includes
its parsed witness, all checks, metadata and both SHA receipts per request. -/
theorem of_pool
    (poolEq : pool = referencePool (OraclePrimitives.algorithms sourceTables).scriptHash references)
    (safe : SourceViewSafety.Safe enough pool (55 + level.val) pub fits outside alpha contexts nonces sourceView)
    (verified : sourceView.2.2.1.1.2.1 = true) :
    Nonempty (RestoredAcceptedSpend.Evidence (by omega : 32 ≤ bound) sourceTables references (55 + level.val) pub coins candidate
      actualResult.1.1 (unlabel (by omega : 32 ≤ bound) actualResult.1.2)) := by
  have good := (OfferedRestoredExecution.good_iff enough pool (55 + level.val) pub fits alpha beta outside terminal contexts components pre
    nonces postProgram oracle answers selected payload words).mp safe.1
  change actualResult.2.failed = false at good
  have observed := OfferedRestoredExecution.post_eq enough pool (55 + level.val) pub fits alpha beta outside terminal contexts components pre
    nonces postProgram oracle answers selected payload words
  change sourceView.2.2 = (actualResult.1, PostRouting.state actualResult.2) at observed
  have noCollision := VisibleVerifierSafety.post_safe enough pool (55 + level.val) pub fits outside alpha contexts nonces sourceView safe.2
  rw [observed] at verified noCollision
  have checked := RestoredAcceptedSpend.recovered large terminal references pool
    (OfferedRetainedProbability.first_supported level) pub pubFits coins candidate
    (OracleScript.compile terminal (publicPost before.1.1 (some (selected, payload, words))))
    alpha beta current cache.2
    (OfferedRestoredExecution.cache_invariant enough pool (55 + level.val) pub fits alpha beta outside terminal contexts components pre nonces answers selected)
    (OfferedRestoredExecution.cache_consistent enough pool (55 + level.val) pub fits alpha beta outside terminal contexts components pre nonces answers selected).first
  dsimp only at checked
  have completed : compile bound (by omega : 32 ≤ bound)
      (RawAcceptedPrefix.complete large terminal pool (55 + level.val) pub pubFits coins candidate
        (OracleScript.compile terminal (publicPost before.1.1 (some (selected, payload, words))))) = client :=
    OfferedFreshClassification.completed_eq large pool (55 + level.val) pub pubFits terminal publicPost coins raw index selected payload words before.1.1
  rw [completed] at checked
  exact (checked good verified poolEq).resolve_left noCollision

/-- The actual generated loader and final restored goodness establish the
pool used by the verifier. Neither a hidden source equality nor an honest
request transcript is assumed to extract this witness. -/
theorem generated
    (generatedPool : pool = GeneratedSourceExecution.pool enough alpha terminal cells offsets)
    (publicPre : Bytecode.CommitmentPool → OracleComp (SharedBaseQueries.RawSpec bound) Before)
    (generated : pre = GeneratedSourcePrephase.generated (by omega : 60 ≤ bound) cells offsets terminal publicPre)
    (safe : SourceViewSafety.Safe enough pool (55 + level.val) pub fits outside alpha contexts nonces sourceView)
    (verified : sourceView.2.2.1.1.2.1 = true) :
    Nonempty (RestoredAcceptedSpend.Evidence (by omega : 32 ≤ bound) sourceTables references (55 + level.val) pub coins candidate
      actualResult.1.1 (unlabel (by omega : 32 ≤ bound) actualResult.1.2)) := by
  have good := (OfferedRestoredExecution.good_iff enough pool (55 + level.val) pub fits alpha beta outside terminal contexts components pre
    nonces postProgram oracle answers selected payload words).mp safe.1
  change actualResult.2.failed = false at good
  have roots := OfferedRecoveredRoots.recovered enough pool (55 + level.val) pub fits cells offsets alpha beta outside terminal contexts components
    publicPre pre nonces postProgram answers selected payload words generated good
  have poolEq := RecoveredOfferedRequests.source_pool enough cells offsets alpha sourceTables.1 terminal roots
  exact of_pool large level pool pub pubFits cells offsets alpha beta terminal fits outside contexts builders pre nonces publicPost
    coins raw index answers selected payload words (generatedPool.trans poolEq.symm) safe verified

/-- The exact qualified residual event supplies this evidence even when
its visible safety predicate takes the observable-window branch. -/
theorem qualified
    (generatedPool : pool = GeneratedSourceExecution.pool enough alpha terminal cells offsets)
    (publicPre : Bytecode.CommitmentPool → OracleComp (SharedBaseQueries.RawSpec bound) Before)
    (generated : pre = GeneratedSourcePrephase.generated (by omega : 60 ≤ bound) cells offsets terminal publicPre)
    (occurs : GeneratedOfferedProbability.Qualified large level pool pub pubFits cells offsets alpha beta terminal fits outside
      contexts builders pre nonces publicPost coins raw index answers selected payload words) :
    Nonempty (RestoredAcceptedSpend.Evidence (by omega : 32 ≤ bound) sourceTables references (55 + level.val) pub coins candidate
      actualResult.1.1 (unlabel (by omega : 32 ≤ bound) actualResult.1.2)) := by
  exact OfferedVerifiedEvidence.generated large level pool pub pubFits cells offsets alpha beta terminal fits outside contexts builders pre
    nonces publicPost coins raw index answers selected payload words generatedPool publicPre generated occurs.2.2.1.2 occurs.2.2.1.1

end PQSBImprove.Security.OfferedVerifiedEvidence
