/- The actual generated prephase, its full offered scan labels, and the
restored post retain each generated root response. Final goodness supplies
all earlier good flags; no source/pool/root agreement is a premise. -/
import PQSBImprove.Security.GeneratedOfferedRoots
import PQSBImprove.Security.RootCacheRetention
import PQSBImprove.Security.OfferedRestoredExecution

namespace PQSBImprove.Security.OfferedRecoveredRoots
open OracleComp OracleSpec Selection Segwit Sighash CanonicalFields
open TypedHashChain ByteOracleDomains ByteDoubleHash LazyDoubleHash Generator SigningWordFibers

variable {bound count : Nat} {Before After : Type}
    (enough : 520 ≤ bound) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound)
    (cells : Equiv.Perm KeyMaterial.Cell) (offsets : KeyMaterial.Cell → KeyMaterial.Offset)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
    (terminal : Input bound → Terminal) (contexts : Before → Context)
    (components : ∀ before, FullChallengeProgram.ComponentFits bound (contexts before))
    (publicPre : Bytecode.CommitmentPool → OracleComp (SharedBaseQueries.RawSpec bound) Before)
    (pre : OracleComp (SharedBaseQueries.RawSpec bound) Before)
    (nonces : Fin count → SourceByteBounds.Nonce)
    (post : SourceExecution.Prior bound Before → SourceExecution.Release count GeneralPayload.Payload →
      OracleComp (SharedBaseQueries.RawSpec bound) After)
    (answers : AdaptiveBlocks.Answers Fields) (selected : Fin count) (payload : GeneralPayload.Payload) (words : WordBlock)

local notation "original" => PrefixCounting.flat bound pool first pub fits outside answers
local notation "split" => SourceExecution.compileTyped enough terminal (OracleComp.withQueryLog (SourceSigningPrephase.enrich enough contexts components pre))
local notation "before" => PrefixCounting.observation alpha beta original split (empty (Outside32 bound) Middle)
local notation "labels" => OfferedRestoredExecution.labels enough pool first pub fits alpha beta outside terminal contexts components pre nonces answers selected
local notation "current" => OfferedRestoredExecution.current enough pool first pub fits alpha beta outside terminal contexts components pre nonces answers selected words
local notation "cache" => PrefixCounting.observation alpha beta original (RoutingPrefix.scan labels) (Prod.snd before)
local notation "client" => SourceExecution.compileTyped enough terminal (post (Prod.fst (Prod.fst before)) (some (selected, payload, words)))
local notation "actual" => PrefixCounting.observation alpha beta current client (RestoredPostCache.restore alpha beta current (RoutingSafety.capture (Prod.snd cache)))

/-- This statement keeps the executed observation explicit, avoiding any
conversion that unfolds the113-query loader through an alias projection. -/
theorem recovered
    (generated : pre = GeneratedSourcePrephase.generated (by omega : 60 ≤ bound) cells offsets terminal publicPre)
    (good : actual.2.failed = false) (position : Fin 113) :
    CompletionExecution.byteSource (by omega : 32 ≤ bound) actual.2
      (GeneratedPool.root (by omega : 60 ≤ bound) cells offsets position).val =
      GeneratedPool.tags (by omega : 60 ≤ bound) cells offsets alpha position := by
  exact RootCacheRetention.after_scan (by omega) alpha beta original beta current before.2
    (OfferedRestoredExecution.before_invariant enough pool first pub fits alpha beta outside terminal contexts components pre answers)
    (OfferedRestoredExecution.before_consistent enough pool first pub fits alpha beta outside terminal contexts components pre answers)
    labels client (GeneratedPool.root (by omega) cells offsets position)
    (fun priorGood => GeneratedOfferedRoots.pre_stored_eq enough terminal
      (GeneratedSourcePrephase.rootInputs (by omega) cells offsets)
      (GeneratedSetup.publicPool (GeneratedRecovered.terminalBytes terminal)) publicPre pre generated
      contexts components alpha beta original priorGood (GeneratedPool.root (by omega) cells offsets position)
      (List.mem_ofFn.mpr ⟨position, rfl⟩)) good

end PQSBImprove.Security.OfferedRecoveredRoots
