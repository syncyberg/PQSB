/- Discharge the retained accepted-spend source and boundary from the actual
113-root setup prefix. Only the restored post is replayed by its reconstructed
source. The original prefix may use another beta/flat table, and no common
source or independently sampled public pool is assumed. -/
import PQSBImprove.Security.RetainedCountedSpend

namespace PQSBImprove.Security.GeneratedRetainedSpend
open OracleComp OracleSpec Selection Segwit Sighash CanonicalFields Transaction Generator
open TypedHashChain ByteOracleDomains ByteDoubleHash LazyDoubleHash CausalByteHistory
open Curve.DigestSampling FixedQueries

variable {bound : Nat} {Before Previous Value : Type}
    (large : 4000000 ≤ bound) (terminal : Input bound → Terminal)
    (cells : Equiv.Perm KeyMaterial.Cell) (offsets : KeyMaterial.Cell → KeyMaterial.Offset)
    (previous : List Middle → OracleComp (byteSpec bound) Previous)
    (alpha : Outside32 bound → Middle) (oldBeta : Middle → Middle) (oldFlat : Outside32 bound → Middle)
    (cache : Cache (Outside32 bound) Middle)
    (returned : cache = (PrefixCounting.observation alpha oldBeta oldFlat
      (compile bound (by omega) (GeneratedRecovered.client (by omega) cells offsets previous)) (empty _ _)).2)

attribute [local irreducible] PrefixCounting.observation ByteDoubleHash.compile GeneratedRecovered.client
  Cache.Invariant GeneratedPool.rawScan GeneratedPool.root

include returned in
theorem invariant (beta : Middle → Middle) (flat : Outside32 bound → Middle) :
    (RestoredPostCache.restore alpha beta flat (RoutingSafety.capture cache)).Invariant := by
  apply RestoredPostCache.invariant alpha beta flat cache
  · have valid := RestoredGeneratedSource.prefix_invariant (by omega : 60 ≤ bound) cells offsets previous alpha oldBeta oldFlat
    rw [← returned] at valid
    exact valid
  · have valid := RestoredGeneratedSource.prefix_consistent (by omega : 60 ≤ bound) cells offsets previous alpha oldBeta oldFlat
    rw [← returned] at valid
    exact valid.first

include returned in
/-- The actual retained root receipts identify this post-only source's
public commitments with the same alpha/terminal-generated pool. -/
theorem reference_pool (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (post : OracleComp (byteSpec bound) Value)
    (good : (PrefixCounting.observation alpha beta flat (compile bound (by omega) post)
      (RestoredPostCache.restore alpha beta flat (RoutingSafety.capture cache))).2.failed = false) :
    let result := PrefixCounting.observation alpha beta flat (compile bound (by omega) post)
      (RestoredPostCache.restore alpha beta flat (RoutingSafety.capture cache))
    referencePool (OraclePrimitives.algorithms (CompletionExecution.byteSource (by omega) result.2, terminal)).scriptHash
      (ReferenceKeys.references cells offsets) =
      GeneratedPool.pool (by omega) cells offsets alpha (GeneratedRecovered.terminalBytes terminal) := by
  have same := RestoredGeneratedSource.recovered_pool (by omega : 60 ≤ bound) cells offsets previous
    alpha oldBeta oldFlat beta flat post (by simpa only [returned] using good) (GeneratedRecovered.terminalBytes terminal)
  rw [← returned] at same
  exact same

variable (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound) (beta : Middle → Middle)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Word)
    (pre : OracleComp (splitSpec bound) Before)
    (labels : VirtualScanPrefix.Observation bound Before → List (Bool × (Outside32 bound ⊕ Middle)))
    (released : VirtualScanPrefix.Observation bound Before → Fields)
    (coins : UtxoSet) (candidate : Value → RawAcceptedPrefix.Candidate)
    (offered : AllWords) (answers : AdaptiveBlocks.Answers Fields)

include returned in
/-- Actual generated setup plus actual post acceptance reaches the retained
counted branch or a named authenticated/raw exception. Pool agreement and
boundary invariance are conclusions of the setup receipts, not extra premises. -/
theorem accepted (supported : first ∈ [55, 56, 57, 58]) (pubFits : pub.length ≤ 75)
    (clients : VirtualScanPrefix.Observation bound Before → OracleComp (byteSpec bound) Value)
    (generated : pool = GeneratedPool.pool (by omega) cells offsets alpha (GeneratedRecovered.terminalBytes terminal))
    (located : RetainedCountingRun.shadow bound pool first pub fits alpha beta outside pre labels answers = RoutingSafety.capture cache)
    (retained : ∀ prior, RetainedScanPrefix.KeepsOuter (labels prior))
    (unchanged : RoutingPrefix.observe alpha beta
      (RetainedCountedSpend.flat pool first pub fits alpha beta outside pre released offered answers)
      pre (PostRouting.state (empty _ _)) = VirtualScanPrefix.before bound pool first pub fits alpha beta outside pre answers) :
    let post := RetainedCountedSpend.completedPost pool first pub coins candidate large terminal pubFits clients
    let result := RetainedCountedSpend.actual pool first pub fits alpha beta outside pre labels released coins candidate post offered answers
    let tables : FullTables bound := (CompletionExecution.byteSource (by omega) result.2, terminal)
    result.2.failed = false → result.1.1.2.1 = true →
      RawCollisionBound.Collision (unlabel (by omega) result.1.2) ∨
        RetainedCountedSpend.Concluded pool first pub fits alpha beta outside pre labels released coins candidate post offered answers
          (by omega) tables (ReferenceKeys.references cells offsets) supported := by
  dsimp only
  intro good accepted
  let current := RetainedCountedSpend.flat pool first pub fits alpha beta outside pre released offered answers
  let prior := VirtualScanPrefix.before bound pool first pub fits alpha beta outside pre answers
  let post := RawAcceptedPrefix.complete large terminal pool first pub pubFits coins candidate (clients prior)
  have valid : (RestoredPostCache.restore alpha beta current
      (RetainedCountingRun.shadow bound pool first pub fits alpha beta outside pre labels answers)).Invariant := by
    rw [located]
    exact invariant large cells offsets previous alpha oldBeta oldFlat cache returned beta current
  apply RetainedCountedSpend.accepted pool first pub fits alpha beta outside pre labels released coins candidate offered answers
    large terminal (ReferenceKeys.references cells offsets) supported pubFits clients retained unchanged valid good accepted
  have same := reference_pool large terminal cells offsets previous alpha oldBeta oldFlat cache returned beta current post
    (by simpa only [RetainedCountedSpend.actual, RetainedCountedSpend.completedPost, located] using good)
  apply generated.trans
  symm
  simpa only [RetainedCountedSpend.actual, RetainedCountedSpend.completedPost, located] using same

end PQSBImprove.Security.GeneratedRetainedSpend
