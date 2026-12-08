/- Post-signing queries with an unchanged original prequery cache.
Cached cells are answered purely, but the returned observation retains
every original query and reply, including cached repeats. Successful
first-search conditioning is transferred through this exact compiler.
The statements are conditional on a witnessed feasible signing outcome;
unconditional games must average these laws over their actual observations. -/
import PQSBImprove.Security.CacheRefresh

namespace PQSBImprove.Security.CachedContinuation
open OracleComp OracleSpec Introspection.Script
open scoped ENNReal

variable {X V Domain Value Return : Type}

def program (cache : Domain → Option Value) :
    Strategy X V Domain Value Return → List (Domain × Value) →
      Strategy X V Domain Value (Return × List (Domain × Value))
  | .done result, before => .done (result, before.reverse)
  | .hash query next, before => .hash query (fun value => program cache (next value) before)
  | .chal query next, before =>
    match cache query with
    | some value => program cache (next value) ((query, value) :: before)
    | none => .chal query (fun value => program cache (next value) ((query, value) :: before))

theorem within_succ (strategy : Strategy X V Domain Value Return) (queries : Nat)
    (bounded : strategy.Within (fun _ _ => True) queries) :
    strategy.Within (fun _ _ => True) (queries + 1) := by
  induction bounded with
  | done result queries _ => exact .done result (queries + 1) trivial
  | chal query next queries _ ih => exact .chal query next (queries + 1) ih
  | hash query next queries _ ih => exact .hash query next (queries + 1) ih

theorem program_budget (cache : Domain → Option Value) (strategy : Strategy X V Domain Value Return)
    (queries : Nat) (bounded : strategy.Within (fun _ _ => True) queries)
    (before : List (Domain × Value)) :
    (program cache strategy before).Within (fun _ _ => True) queries := by
  induction bounded generalizing before with
  | done result queries _ => exact .done _ queries trivial
  | hash query next queries _ ih => exact .hash query _ queries (fun value => ih value before)
  | chal query next queries _ ih =>
    cases stored : cache query with
    | none =>
      simp only [program, stored]
      exact .chal query _ queries (fun value => ih value ((query, value) :: before))
    | some value =>
      simp only [program, stored]
      exact within_succ _ queries (ih value ((query, value) :: before))

theorem program_run (cache : Domain → Option Value) (oracle : X → V)
    (table : Domain → Value) (strategy : Strategy X V Domain Value Return)
    (before : List (Domain × Value)) :
    (program cache strategy before).run oracle table =
      (strategy.run oracle (completeTable (QueryCache.ofFn cache) table),
        before.reverse ++ AdaptiveResidual.transcript oracle
          (completeTable (QueryCache.ofFn cache) table) strategy) := by
  induction strategy generalizing before with
  | done result => simp [program, Strategy.run, AdaptiveResidual.transcript, Strategy.labels]
  | hash query next ih => exact ih (oracle query) before
  | chal query next ih =>
    have answered : completeTable (QueryCache.ofFn cache) table query = (cache query).getD (table query) := rfl
    cases stored : cache query with
    | none =>
      simpa only [program, stored, Strategy.run, Strategy.labels, AdaptiveResidual.transcript,
        answered, Option.getD_none, List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append] using
        ih (table query) ((query, table query) :: before)
    | some value =>
      simpa only [program, stored, Strategy.run, Strategy.labels, AdaptiveResidual.transcript,
        answered, Option.getD_some, List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append] using
        ih value ((query, value) :: before)

theorem program_observation (cache : Domain → Option Value) (oracle : X → V)
    (table : Domain → Value) (strategy : Strategy X V Domain Value Return) :
    (RejectedQueries.observe oracle table (program cache strategy [])).1 =
      RejectedQueries.observe oracle (completeTable (QueryCache.ofFn cache) table) strategy := by
  simpa only [RejectedQueries.observe, List.reverse_nil, List.nil_append] using
    program_run cache oracle table strategy []

section Success
variable {K P N S Nonce Payload : Type} {components count : Nat}
  [DecidableEq Domain] [Fintype Domain] [Fintype Value] [SampleableType Value]
  (construction : Construction X V K P N S components Value Payload)
  (oracle : X → V) (key : K) (indices : Fin count → Domain)
  (schedule : Fin count → Nonce) (distinct : Function.Injective schedule)
  (chosen : Fin count) (value : Value) (payload : Payload)
  (accepted : construction.search oracle key value = some payload)
  (witness : Domain → Value)
  (released : construction.rounds oracle key (List.ofFn fun index => (schedule index, witness (indices index))) =
    some (schedule chosen, payload, value))

def Release (table : Domain → Value) : Prop :=
  construction.rounds oracle key (List.ofFn fun index => (schedule index, table (indices index))) =
    some (schedule chosen, payload, value)

omit [DecidableEq Domain] [Fintype Domain] [Fintype Value] [SampleableType Value] in
theorem trivial_observed (table : Domain → Value) :
    AdaptiveResidual.Observed construction oracle key witness (.done ()) (fun _ => indices)
      schedule chosen value payload table ↔
        Release construction oracle key indices schedule chosen value payload table := by
  simp only [AdaptiveResidual.Observed, AdaptiveResidual.transcript, Strategy.labels, List.map_nil,
    true_and, Release]

def afterCache (cache : Domain → Option Value) : Domain → Option Value :=
  fun query => (cache query).or (if query = indices chosen then some value else none)

omit [Fintype Domain] [Fintype Value] [SampleableType Value] in
theorem cache_preserved (cache : Domain → Option Value) (query : Domain) (stored : Value)
    (atCache : cache query = some stored) : afterCache indices chosen value cache query = some stored := by
  rw [afterCache, atCache]
  rfl

omit [Fintype Domain] [Fintype Value] [SampleableType Value] in
theorem accepted_cached (cache : Domain → Option Value)
    (compatible : ∀ stored, cache (indices chosen) = some stored → stored = value) :
    afterCache indices chosen value cache (indices chosen) = some value := by
  cases stored : cache (indices chosen) with
  | none => simp [afterCache, stored]
  | some saved => simpa only [compatible saved stored] using cache_preserved indices chosen value cache _ saved stored

omit [Fintype Domain] [Fintype Value] [SampleableType Value] in
theorem completed_after (cache : Domain → Option Value) (table : Domain → Value) :
    completeTable (QueryCache.ofFn cache)
      (completeTable (QueryCache.ofFn (ObservedQueries.cache oracle witness (.done ()) (fun _ => indices) chosen value)) table) =
        completeTable (QueryCache.ofFn (afterCache indices chosen value cache)) table := by
  funext query
  by_cases selected : query = indices chosen
  · subst query
    cases stored : cache (indices chosen) <;>
      simp [afterCache, stored, completeTable, QueryCache.ofFn, ObservedQueries.cache,
        ObservedQueries.outcomeCache]
  · cases stored : cache query <;>
      simp [afterCache, selected, stored, completeTable, QueryCache.ofFn, ObservedQueries.cache,
        ObservedQueries.outcomeCache, AdaptiveResidual.traceCache, Strategy.labels]

include distinct accepted released in
theorem success_le (cache : Domain → Option Value) (postquery : Strategy X V Domain Value Return)
    (queries : Nat) (bounded : postquery.Within (fun _ _ => True) queries)
    (event : Return × List (Domain × Value) → Prop) :
    Pr{let table ← $ᵗ (Domain → Value)}[
      Release construction oracle key indices schedule chosen value payload table ∧
        event (RejectedQueries.observe oracle (completeTable (QueryCache.ofFn cache) table) postquery)] /
    Pr{let table ← $ᵗ (Domain → Value)}[Release construction oracle key indices schedule chosen value payload table] ≤
    Pr{let table ← $ᵗ (Domain → Value)}[
      event (RejectedQueries.observe oracle (completeTable (QueryCache.ofFn (afterCache indices chosen value cache)) table) postquery)] +
      queries * Pr{let candidate ← $ᵗ Value}[(construction.search oracle key candidate).isSome = true] := by
  have actual := (trivial_observed construction oracle key indices schedule chosen value payload witness witness).mpr released
  have estimate := ScheduleContinuation.continuation_le construction oracle key witness (.done ()) (fun _ => indices)
    schedule distinct chosen value payload accepted witness actual (program cache postquery []) queries
    (program_budget cache postquery queries bounded []) (fun result => event result.1)
  have observedEq := trivial_observed construction oracle key indices schedule chosen value payload witness
  rw [prEvent_congr _ _ _ observedEq] at estimate
  simp only [observedEq, program_observation] at estimate
  have completedEq := completed_after (oracle := oracle) (indices := indices) (chosen := chosen)
    (value := value) (witness := witness) cache
  have freshEq := prEvent_congr ($ᵗ (Domain → Value))
    (fun table => event (RejectedQueries.observe oracle (completeTable (QueryCache.ofFn cache)
      (completeTable (QueryCache.ofFn (ObservedQueries.cache oracle witness (.done ()) (fun _ => indices) chosen value)) table)) postquery))
    (fun table => event (RejectedQueries.observe oracle (completeTable (QueryCache.ofFn (afterCache indices chosen value cache)) table) postquery))
    (fun table => by rw [completedEq table])
  rw [freshEq] at estimate
  exact estimate

include distinct accepted released in
theorem fresh_le_success (cache : Domain → Option Value) (postquery : Strategy X V Domain Value Return)
    (queries : Nat) (bounded : postquery.Within (fun _ _ => True) queries)
    (event : Return × List (Domain × Value) → Prop) :
    Pr{let table ← $ᵗ (Domain → Value)}[
      event (RejectedQueries.observe oracle (completeTable (QueryCache.ofFn (afterCache indices chosen value cache)) table) postquery)] ≤
    Pr{let table ← $ᵗ (Domain → Value)}[
      Release construction oracle key indices schedule chosen value payload table ∧
        event (RejectedQueries.observe oracle (completeTable (QueryCache.ofFn cache) table) postquery)] /
    Pr{let table ← $ᵗ (Domain → Value)}[Release construction oracle key indices schedule chosen value payload table] +
      queries * Pr{let candidate ← $ᵗ Value}[(construction.search oracle key candidate).isSome = true] := by
  have actual := (trivial_observed construction oracle key indices schedule chosen value payload witness witness).mpr released
  have estimate := ScheduleContinuation.uniform_le_continuation construction oracle key witness (.done ()) (fun _ => indices)
    schedule distinct chosen value payload accepted witness actual (program cache postquery []) queries
    (program_budget cache postquery queries bounded []) (fun result => event result.1)
  have observedEq := trivial_observed construction oracle key indices schedule chosen value payload witness
  rw [prEvent_congr _ _ _ observedEq] at estimate
  simp only [observedEq, program_observation] at estimate
  have completedEq := completed_after (oracle := oracle) (indices := indices) (chosen := chosen)
    (value := value) (witness := witness) cache
  have freshEq := prEvent_congr ($ᵗ (Domain → Value))
    (fun table => event (RejectedQueries.observe oracle (completeTable (QueryCache.ofFn cache)
      (completeTable (QueryCache.ofFn (ObservedQueries.cache oracle witness (.done ()) (fun _ => indices) chosen value)) table)) postquery))
    (fun table => event (RejectedQueries.observe oracle (completeTable (QueryCache.ofFn (afterCache indices chosen value cache)) table) postquery))
    (fun table => by rw [completedEq table])
  rw [freshEq] at estimate
  exact estimate

end Success

end PQSBImprove.Security.CachedContinuation
