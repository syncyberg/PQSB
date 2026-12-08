/- The lazy simulator's failure flag is reconstructible from chronological
query labels and alpha, without exposing cached challenge values. Retaining
only presence bits and ownership is sufficient even on already-failed runs.
This is a deterministic observation theorem, not an independence assumption
about adaptive labels or a consistency theorem for a programmed hybrid. -/
import PQSBImprove.Security.PostRouting

namespace PQSBImprove.Security.RoutingSafety
open OracleComp OracleSpec LazyDoubleHash DeferredPrivateTables

variable {Outer Middle Result : Type} [DecidableEq Outer] [DecidableEq Middle]

structure Shadow (Outer Middle : Type) where
  routing : PostRouting.State Outer Middle
  second : Middle → Bool
  flat : Outer → Bool
  failed : Bool

def capture (cache : Cache Outer Middle) : Shadow Outer Middle :=
  ⟨PostRouting.state cache, fun middle => (cache.second middle).isSome,
    fun outer => (cache.flat outer).isSome, cache.failed⟩

def first (shadow : Shadow Outer Middle) (outer : Outer) (middle : Middle) : Shadow Outer Middle :=
  { shadow with
    routing := ⟨Function.update shadow.routing.seen outer true,
      Function.update shadow.routing.owner middle (some outer)⟩
    failed := shadow.failed || (shadow.routing.owner middle).isSome || shadow.second middle }

def second (shadow : Shadow Outer Middle) (middle : Middle) : Shadow Outer Middle :=
  { shadow with
    second := Function.update shadow.second middle true
    flat := match shadow.routing.owner middle with
      | none => shadow.flat
      | some outer => Function.update shadow.flat outer true }

def advance (alpha : Outer → Middle) (shadow : Shadow Outer Middle) : Outer ⊕ Middle → Shadow Outer Middle
  | .inl outer => if shadow.routing.seen outer then shadow else first shadow outer (alpha outer)
  | .inr middle => match shadow.routing.owner middle with
    | none => if shadow.second middle then shadow else second shadow middle
    | some outer => if shadow.flat outer then shadow else second shadow middle

private theorem presence_update {A B : Type} [DecidableEq A]
    (values : A → Option B) (input : A) (value : B) :
    (fun other => (Function.update values input (some value) other).isSome) =
      Function.update (fun other => (values other).isSome) input true := by
  funext other
  by_cases same : other = input <;> simp [same]

theorem capture_first (cache : Cache Outer Middle) (outer : Outer) (middle : Middle) :
    capture (recordFirst cache outer middle) = first (capture cache) outer middle := by
  unfold capture first
  rw [PostRouting.state_first]
  rfl

theorem capture_second (cache : Cache Outer Middle) (middle value : Middle) :
    capture (recordSecond cache middle value) = second (capture cache) middle := by
  unfold capture second
  rw [PostRouting.state_second]
  change Shadow.mk (PostRouting.state cache)
    (fun other => (Function.update cache.second middle (some value) other).isSome)
    (fun outer => ((match cache.owner middle with
      | none => cache.flat
      | some owner => Function.update cache.flat owner (some value)) outer).isSome) cache.failed = _
  rw [presence_update]
  simp only [PostRouting.state]
  cases cache.owner middle with
  | none => rfl
  | some outer => rw [presence_update]

/-- The state transition never inspects beta, flat, or cached answer values. -/
theorem answer_shadow (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (query : Outer ⊕ Middle) (cache : Cache Outer Middle) :
    capture ((answer alpha beta flat query).run cache).2 = advance alpha (capture cache) query := by
  cases query with
  | inl outer =>
    cases known : cache.first outer with
    | none => simpa only [answer, StateT.run, known, advance, capture, PostRouting.state,
        Option.isSome_none, Bool.false_eq_true, ite_false] using capture_first cache outer (alpha outer)
    | some value => simp [answer, StateT.run, known, advance, capture, PostRouting.state]
  | inr middle =>
    cases owned : cache.owner middle with
    | none =>
      cases known : cache.second middle with
      | none => simpa only [answer, StateT.run, owned, known, advance, capture, PostRouting.state,
          Option.isSome_none, Bool.false_eq_true, ite_false] using capture_second cache middle (beta middle)
      | some value => simp [answer, StateT.run, owned, known, advance, capture, PostRouting.state]
    | some outer =>
      cases known : cache.flat outer with
      | none => simpa only [answer, StateT.run, owned, known, advance, capture, PostRouting.state,
          Option.isSome_none, Bool.false_eq_true, ite_false] using capture_second cache middle (flat outer)
      | some value => simp [answer, StateT.run, owned, known, advance, capture, PostRouting.state]

def replay (alpha : Outer → Middle) (shadow : Shadow Outer Middle) (labels : List (Outer ⊕ Middle)) :
    Shadow Outer Middle := labels.foldl (advance alpha) shadow

theorem replay_append (alpha : Outer → Middle) (shadow : Shadow Outer Middle)
    (prior suffix : List (Outer ⊕ Middle)) :
    replay alpha shadow (prior ++ suffix) = replay alpha (replay alpha shadow prior) suffix :=
  List.foldl_append

/-- The complete actual raw execution supplies its own chronological labels.
No hidden rejected-word array is required to reconstruct the failure flag. -/
theorem replay_observation (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (client : OracleComp (spec Outer Middle) Result) (cache : Cache Outer Middle) :
    let actual := PrefixCounting.observation alpha beta flat client cache
    capture actual.2 = replay alpha (capture cache) (actual.1.2.map Sigma.fst) := by
  induction client using OracleComp.inductionOn generalizing cache with
  | pure result => rfl
  | query_bind query next ih =>
    rw [PrefixCounting.observation_query]
    let actual := (answer alpha beta flat query).run cache
    change capture (PrefixCounting.observation alpha beta flat (next actual.1) actual.2).2 =
      replay alpha (advance alpha (capture cache) query)
        ((PrefixCounting.observation alpha beta flat (next actual.1) actual.2).1.2.map Sigma.fst)
    rw [← answer_shadow alpha beta flat query cache]
    exact ih actual.1 actual.2

theorem failure_observation (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (client : OracleComp (spec Outer Middle) Result) (cache : Cache Outer Middle) :
    let actual := PrefixCounting.observation alpha beta flat client cache
    actual.2.failed = (replay alpha (capture cache) (actual.1.2.map Sigma.fst)).failed :=
  congrArg Shadow.failed (replay_observation alpha beta flat client cache)

end PQSBImprove.Security.RoutingSafety
