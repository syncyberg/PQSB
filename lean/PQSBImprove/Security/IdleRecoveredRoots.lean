/- The actual generated root cache survives the full idle label scan and
completed post. Final goodness derives every preceding good flag. The
recovered source is the same post source used by the accepted witness. -/
import PQSBImprove.Security.IdleSourceBase
import PQSBImprove.Security.GeneratedOfferedRoots

namespace PQSBImprove.Security.IdleRecoveredRoots
open OracleComp OracleSpec Selection Segwit Sighash CanonicalFields
open TypedHashChain ByteOracleDomains ByteDoubleHash LazyDoubleHash Generator
open DeferredPrivateTables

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
    (answers : AdaptiveBlocks.Answers Fields)

local notation "flat" => PrefixCounting.flat bound pool first pub fits outside answers
local notation "before" => IdlePhaseAlignment.before enough pool first pub fits alpha beta outside terminal contexts components pre answers
local notation "labels" => IdlePhaseAlignment.labels enough pool first pub fits alpha beta outside terminal contexts components pre nonces answers
local notation "cache" => IdlePhaseAlignment.cache enough pool first pub fits alpha beta outside terminal contexts components pre nonces answers
local notation "client" => SourceExecution.compileTyped enough terminal (post before.1.1 none)
local notation "actual" => IdlePhaseAlignment.actual enough pool first pub fits alpha beta outside terminal contexts components pre nonces post answers

/-- This endpoint uses actual stored root entries, not an assumed global
oracle/source equality or a new public setup interface. -/
theorem recovered
    (generated : pre = GeneratedSourcePrephase.generated (by omega : 60 ≤ bound) cells offsets terminal publicPre)
    (good : actual.2.failed = false) (position : Fin 113) :
    CompletionExecution.byteSource (by omega : 32 ≤ bound) actual.2
      (GeneratedPool.root (by omega : 60 ≤ bound) cells offsets position).val =
      GeneratedPool.tags (by omega : 60 ≤ bound) cells offsets alpha position := by
  have cacheValid := IdlePhaseAlignment.cache_invariant enough pool first pub fits alpha beta outside terminal contexts components pre nonces answers
  have cacheConsistent := IdlePhaseAlignment.cache_consistent enough pool first pub fits alpha beta outside terminal contexts components pre nonces answers
  have beforeValid := IdlePhaseAlignment.before_invariant enough pool first pub fits alpha beta outside terminal contexts components pre answers
  have beforeConsistent := IdlePhaseAlignment.before_consistent enough pool first pub fits alpha beta outside terminal contexts components pre answers
  have cacheGood := RestoredGeneratedSource.observation_good alpha beta flat client cache cacheValid cacheConsistent.flat good
  have beforeGood := RestoredGeneratedSource.observation_good alpha beta flat (RoutingPrefix.scan labels) before.2
    beforeValid beforeConsistent.flat cacheGood
  have stored := GeneratedOfferedRoots.pre_stored_eq enough terminal
    (GeneratedSourcePrephase.rootInputs (by omega) cells offsets)
    (GeneratedSetup.publicPool (GeneratedRecovered.terminalBytes terminal)) publicPre pre generated
    contexts components alpha beta flat beforeGood (GeneratedPool.root (by omega) cells offsets position)
    (List.mem_ofFn.mpr ⟨position, rfl⟩)
  have scanned := RestoredPostCache.prior_cached alpha beta flat (RoutingPrefix.scan labels) before.2
    beforeValid beforeConsistent.flat cacheGood (.inl (GeneratedPool.root (by omega) cells offsets position)) _ stored
  have recovered := RestoredPostCache.recovered_prior alpha beta flat client cache cacheValid cacheConsistent.flat zeroHash
    good (.inl (GeneratedPool.root (by omega) cells offsets position)) _ scanned
  unfold CompletionExecution.byteSource
  rw [Function.comp_apply, queryEquiv_outside]
  exact recovered

end PQSBImprove.Security.IdleRecoveredRoots
