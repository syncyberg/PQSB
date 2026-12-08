/- Restore a genuine deterministic lazy-SHA cache from the query-presence
and ownership shadow. Cached answers are reinterpreted using the chosen
alpha/beta/flat tables, while presence and failure are retained. This makes
post-only replay meaningful after programming a challenge table; it does
not assert that an unpatched prefix and patched suffix form one globally
consistent execution. Coherence keeps the same alpha as the original
first-layer assignments, with that compatibility stated explicitly. -/
import PQSBImprove.Security.RoutingSafety
import PQSBImprove.Security.CompletionExecution

namespace PQSBImprove.Security.RestoredPostCache
open OracleComp OracleSpec LazyDoubleHash DeferredPrivateTables RoutingSafety

section Generic
variable {Outer Middle Result : Type}

def restore (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (shadow : Shadow Outer Middle) : Cache Outer Middle where
  first outer := if shadow.routing.seen outer then some (alpha outer) else none
  owner := shadow.routing.owner
  second middle := if shadow.second middle then some (match shadow.routing.owner middle with
    | none => beta middle | some outer => flat outer) else none
  flat outer := if shadow.flat outer then some (flat outer) else none
  failed := shadow.failed

private theorem presence {A B : Type} (seen : A → Bool) (values : A → B) :
    (fun input => (if seen input then some (values input) else none).isSome) = seen := by
  funext input
  cases seen input <;> rfl

/-- No consistency or good-run premise is needed to retain the shadow. -/
theorem capture_restore (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (shadow : Shadow Outer Middle) : capture (restore alpha beta flat shadow) = shadow := by
  rcases shadow with ⟨⟨seen, owner⟩, second, cached, failed⟩
  unfold capture restore PostRouting.state
  simp only [presence]

theorem routing_restore (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (shadow : Shadow Outer Middle) : PostRouting.state (restore alpha beta flat shadow) = shadow.routing :=
  congrArg Shadow.routing (capture_restore alpha beta flat shadow)

/-- Each restored cached answer agrees with its selected table. Ownership
chooses the flat answer exactly where the actual raw handler would do so. -/
theorem consistent (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (shadow : Shadow Outer Middle) : Consistent alpha beta flat (restore alpha beta flat shadow) := by
  constructor
  · intro outer value known
    by_cases seen : shadow.routing.seen outer = true
    · simpa only [restore, seen, ite_true, Option.some.injEq] using known
    · simp only [restore, seen] at known
      cases known
  · intro middle value unowned known
    change shadow.routing.owner middle = none at unowned
    by_cases seen : shadow.second middle = true
    · simpa only [restore, seen, ite_true, unowned, Option.some.injEq] using known
    · simp only [restore, seen] at known
      cases known
  · intro outer value known
    by_cases seen : shadow.flat outer = true
    · simpa only [restore, seen, ite_true, Option.some.injEq] using known
    · simp only [restore, seen] at known
      cases known

/-- Retained ownership requires the same first-layer table. Later tables
may be replaced without requiring old cached values to agree with them. -/
def FirstCompatible (alpha : Outer → Middle) (cache : Cache Outer Middle) : Prop :=
  ∀ outer value, cache.first outer = some value → alpha outer = value

theorem firstCompatible {alpha : Outer → Middle} {beta : Middle → Middle} {flat : Outer → Middle}
    {cache : Cache Outer Middle} (valid : Consistent alpha beta flat cache) : FirstCompatible alpha cache := valid.first

theorem coherent (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (cache : Cache Outer Middle) (coherent : cache.Coherent) (first : FirstCompatible alpha cache) :
    (restore alpha beta flat (capture cache)).Coherent := by
  constructor
  · intro outer middle
    have inverse := coherent.inverse outer middle
    cases known : cache.first outer with
    | none => simpa only [restore, capture, PostRouting.state, known, Option.isSome_none,
        Bool.false_eq_true, ite_false] using inverse
    | some value =>
      have selected := first outer value known
      simpa only [restore, capture, PostRouting.state, known, Option.isSome_some,
        ite_true, selected] using inverse
  · intro middle outer owned
    change cache.owner middle = some outer at owned
    have mirror := congrArg Option.isSome (coherent.mirror middle outer owned)
    simp only [restore, capture, PostRouting.state, owned, mirror]
  · intro outer unused
    cases known : cache.first outer with
    | none =>
      simp only [restore, capture, coherent.unused outer known, Option.isSome_none,
        Bool.false_eq_true, ite_false]
    | some value =>
      simp only [restore, capture, PostRouting.state, known, Option.isSome_some, ite_true] at unused
      cases unused

theorem invariant (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (cache : Cache Outer Middle) (valid : cache.Invariant) (first : FirstCompatible alpha cache) :
    (restore alpha beta flat (capture cache)).Invariant := by
  intro good
  exact coherent alpha beta flat cache (valid good) first

variable [DecidableEq Outer] [DecidableEq Middle]

/-- The routed post client sees exactly the restored full-cache execution,
including its complete original raw-query log and returned value. -/
theorem observations (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (shadow : Shadow Outer Middle) (client : OracleComp (spec Outer Middle) Result) :
    evalWithAnswerFn (QueryImpl.ofFn flat) (PostRouting.compile alpha beta client.withQueryLog shadow.routing) =
      let actual := PrefixCounting.observation alpha beta flat client (restore alpha beta flat shadow)
      (actual.1, PostRouting.state actual.2) := by
  rw [← routing_restore alpha beta flat shadow]
  exact PostRouting.observations_eq alpha beta flat client (restore alpha beta flat shadow)
    (consistent alpha beta flat shadow)

/-- The full post failure state is replayed from the same post observations,
with the actual prefix shadow retained rather than resetting the flag. -/
theorem failure (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (shadow : Shadow Outer Middle) (client : OracleComp (spec Outer Middle) Result) :
    let actual := PrefixCounting.observation alpha beta flat client (restore alpha beta flat shadow)
    actual.2.failed = (RoutingSafety.replay alpha shadow (actual.1.2.map Sigma.fst)).failed := by
  simpa only [capture_restore] using RoutingSafety.failure_observation alpha beta flat client
    (restore alpha beta flat shadow)

/-- All returned values and raw replies can be reproduced from routing
alone, while the replayed shadow additionally supplies the full failure bit. -/
theorem full_shadow (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (shadow : Shadow Outer Middle) (client : OracleComp (spec Outer Middle) Result) :
    let actual := PrefixCounting.observation alpha beta flat client (restore alpha beta flat shadow)
    capture actual.2 = RoutingSafety.replay alpha shadow (actual.1.2.map Sigma.fst) := by
  simpa only [capture_restore] using RoutingSafety.replay_observation alpha beta flat client
    (restore alpha beta flat shadow)

section Replay
variable [SampleableType Middle]

/-- Good post receipts are cached in the same final restored execution.
The initial cache can be arbitrary and already contain prequeries. -/
theorem logged_cached (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (client : OracleComp (spec Outer Middle) Result) (cache : Cache Outer Middle)
    (valid : cache.Invariant) (agrees : FlatAgreement.Consistent flat cache)
    (good : (PrefixCounting.observation alpha beta flat client cache).2.failed = false) :
    let actual := PrefixCounting.observation alpha beta flat client cache
    ∀ entry ∈ actual.1.2, actual.2.raw entry.1 = some entry.2 :=
  FlatAgreement.logged_cached flat client cache valid agrees _
    (InnerSelector.run_supported alpha beta flat client.withQueryLog cache) good

/-- Reconstruct one ordinary answer table from this post execution's final
cache. Structural replay retains its exact adaptive branch and whole log;
no source table or consistency of a differently programmed prefix is assumed. -/
theorem recovered_replay (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (client : OracleComp (spec Outer Middle) Result) (cache : Cache Outer Middle)
    (valid : cache.Invariant) (agrees : FlatAgreement.Consistent flat cache) (fallback : Middle)
    (good : (PrefixCounting.observation alpha beta flat client cache).2.failed = false) :
    let actual := PrefixCounting.observation alpha beta flat client cache
    (evalWithAnswerFn (QueryImpl.ofFn (CompletionExecution.recovered fallback actual.2)) client,
      tableQueryLog client (CompletionExecution.recovered fallback actual.2)) = actual.1 := by
  apply CompletionExecution.replay
  have recorded := logged_cached alpha beta flat client cache valid agrees good
  intro entry member
  change (_ : Option Middle).getD fallback = entry.2
  rw [recorded entry member]
  rfl

/-- A cache captured from any coherent same-alpha prefix can be restored
under new beta/flat values and replayed as one genuine post source. -/
theorem restored_replay (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (client : OracleComp (spec Outer Middle) Result) (cache : Cache Outer Middle)
    (valid : cache.Invariant) (first : FirstCompatible alpha cache) (fallback : Middle)
    (good : (PrefixCounting.observation alpha beta flat client (restore alpha beta flat (capture cache))).2.failed = false) :
    let actual := PrefixCounting.observation alpha beta flat client (restore alpha beta flat (capture cache))
    (evalWithAnswerFn (QueryImpl.ofFn (CompletionExecution.recovered fallback actual.2)) client,
      tableQueryLog client (CompletionExecution.recovered fallback actual.2)) = actual.1 :=
  recovered_replay alpha beta flat client _ (invariant alpha beta flat cache valid first)
    (consistent alpha beta flat (capture cache)).flat fallback good

/-- Good post execution preserves every already cached raw answer. This
includes setup roots that the post verifier does not need to query again. -/
theorem prior_cached (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (client : OracleComp (spec Outer Middle) Result) (cache : Cache Outer Middle)
    (valid : cache.Invariant) (agrees : FlatAgreement.Consistent flat cache)
    (good : (PrefixCounting.observation alpha beta flat client cache).2.failed = false) :
    FlatAgreement.Extends cache (PrefixCounting.observation alpha beta flat client cache).2 :=
  ((FlatAgreement.run_facts flat client.withQueryLog cache valid agrees _
    (InnerSelector.run_supported alpha beta flat client.withQueryLog cache)).2.2 good).2

theorem recovered_prior (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (client : OracleComp (spec Outer Middle) Result) (cache : Cache Outer Middle)
    (valid : cache.Invariant) (agrees : FlatAgreement.Consistent flat cache) (fallback : Middle)
    (good : (PrefixCounting.observation alpha beta flat client cache).2.failed = false)
    (query : Outer ⊕ Middle) (value : Middle) (known : cache.raw query = some value) :
    CompletionExecution.recovered fallback (PrefixCounting.observation alpha beta flat client cache).2 query = value := by
  unfold CompletionExecution.recovered
  rw [prior_cached alpha beta flat client cache valid agrees good query value known]
  rfl

end Replay
end Generic

open TypedHashChain ByteDoubleHash CausalByteHistory Sighash

/-- Byte-domain replay from an arbitrary invariant initial cache. The
recovered table describes this post execution and retains its exact log. -/
theorem byte_replay {bound : Nat} {Result : Type} (enough : 32 ≤ bound)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (client : OracleComp (byteSpec bound) Result) (cache : Cache (Outside32 bound) Middle)
    (valid : cache.Invariant) (agrees : FlatAgreement.Consistent flat cache)
    (good : (PrefixCounting.observation alpha beta flat (compile bound enough client) cache).2.failed = false) :
    let actual := PrefixCounting.observation alpha beta flat (compile bound enough client) cache
    let source := CompletionExecution.byteSource enough actual.2
    (evalWithAnswerFn (QueryImpl.ofFn source) client, relabel enough (tableQueryLog client source)) = actual.1 := by
  dsimp only
  let actual := PrefixCounting.observation alpha beta flat (compile bound enough client) cache
  let source := CompletionExecution.byteSource enough actual.2
  have replayed := recovered_replay alpha beta flat (compile bound enough client) cache valid agrees zeroHash good
  change (evalWithAnswerFn (QueryImpl.ofFn (CompletionExecution.recovered zeroHash actual.2)) _,
    tableQueryLog _ (CompletionExecution.recovered zeroHash actual.2)) = actual.1 at replayed
  rw [← CompletionExecution.split_byteSource enough actual.2, compile_eval, compile_log] at replayed
  have renamed := actual_relabel enough client source
  exact (congrArg (Prod.mk (evalWithAnswerFn (QueryImpl.ofFn source) client)) renamed.symm).trans replayed

/-- The byte verifier uses one recovered source after restoring the captured
prefix. It does not reuse a source whose cached challenge values were erased. -/
theorem restored_byte_replay {bound : Nat} {Result : Type} (enough : 32 ≤ bound)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (client : OracleComp (byteSpec bound) Result) (cache : Cache (Outside32 bound) Middle)
    (valid : cache.Invariant) (first : FirstCompatible alpha cache)
    (good : (PrefixCounting.observation alpha beta flat (compile bound enough client)
      (restore alpha beta flat (capture cache))).2.failed = false) :
    let actual := PrefixCounting.observation alpha beta flat (compile bound enough client)
      (restore alpha beta flat (capture cache))
    let source := CompletionExecution.byteSource enough actual.2
    (evalWithAnswerFn (QueryImpl.ofFn source) client, relabel enough (tableQueryLog client source)) = actual.1 :=
  byte_replay enough alpha beta flat client _ (invariant alpha beta flat cache valid first)
    (consistent alpha beta flat (capture cache)).flat good

end PQSBImprove.Security.RestoredPostCache
