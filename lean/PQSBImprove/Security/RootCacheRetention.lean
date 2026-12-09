/- Root entries from an actual good prefix survive a discarded label scan
and a restored post. Final goodness derives the required preceding good
flags. Only the first-layer table is shared across restoration. -/
import PQSBImprove.Security.RestoredGeneratedSource
import PQSBImprove.Security.RoutingPrefix

namespace PQSBImprove.Security.RootCacheRetention
open OracleComp OracleSpec Sighash TypedHashChain ByteDoubleHash LazyDoubleHash DeferredPrivateTables

variable {bound : Nat} {Result : Type}

theorem after_scan (enough : 32 ≤ bound)
    (alpha : Outside32 bound → Middle) (oldBeta : Middle → Middle) (oldFlat : Outside32 bound → Middle)
    (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (initial : Cache (Outside32 bound) Middle) (invariant : initial.Invariant)
    (consistent : Consistent alpha oldBeta oldFlat initial)
    (labels : List (Outside32 bound ⊕ Middle)) (post : OracleComp (splitSpec bound) Result)
    (root : Outside32 bound)
    (known : initial.failed = false → initial.first root = some (alpha root)) :
    let cache := (PrefixCounting.observation alpha oldBeta oldFlat (RoutingPrefix.scan labels) initial).2
    let actual := PrefixCounting.observation alpha beta flat post
      (RestoredPostCache.restore alpha beta flat (RoutingSafety.capture cache))
    actual.2.failed = false → CompletionExecution.byteSource enough actual.2 root.val = alpha root := by
  dsimp only
  intro good
  let cache := (PrefixCounting.observation alpha oldBeta oldFlat (RoutingPrefix.scan labels) initial).2
  have scanValid : cache.Invariant := RestoredGeneratedSource.observation_invariant alpha oldBeta oldFlat
    (RoutingPrefix.scan labels) initial invariant consistent.flat
  have scanConsistent : Consistent alpha oldBeta oldFlat cache := RestoredGeneratedSource.observation_consistent alpha oldBeta oldFlat
    (RoutingPrefix.scan labels) initial consistent
  have scanGood := RestoredGeneratedSource.restored_good alpha beta flat post cache scanValid scanConsistent.first good
  have initialGood := RestoredGeneratedSource.observation_good alpha oldBeta oldFlat
    (RoutingPrefix.scan labels) initial invariant consistent.flat scanGood
  have firstKnown : cache.first root = some (alpha root) := RestoredPostCache.prior_cached alpha oldBeta oldFlat
    (RoutingPrefix.scan labels) initial invariant consistent.flat scanGood (.inl root) (alpha root) (known initialGood)
  have restoredKnown : (RestoredPostCache.restore alpha beta flat (RoutingSafety.capture cache)).raw (.inl root) = some (alpha root) := by
    change (if (cache.first root).isSome then some (alpha root) else none) = _
    rw [firstKnown]
    rfl
  have recovered := RestoredPostCache.recovered_prior alpha beta flat post
    (RestoredPostCache.restore alpha beta flat (RoutingSafety.capture cache))
    (RestoredPostCache.invariant alpha beta flat cache scanValid scanConsistent.first)
    (RestoredPostCache.consistent alpha beta flat (RoutingSafety.capture cache)).flat zeroHash good
    (.inl root) (alpha root) restoredKnown
  unfold CompletionExecution.byteSource
  rw [Function.comp_apply, queryEquiv_outside]
  exact recovered

end PQSBImprove.Security.RootCacheRetention
