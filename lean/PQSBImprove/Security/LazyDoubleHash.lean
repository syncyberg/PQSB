/- Lazy two-layer hashing with raw access to both disjoint input domains.
The first-layer cache assigns intermediate values to outer byte inputs.
The owner map records those assignments, and the second-layer cache records
raw intermediate-input queries. A fresh assignment is bad if its intermediate
value already has an owner or a second-layer answer. The ideal handler routes
an owned second-layer input to the same flat digest cell.

This module begins with an abstract disjoint outer/inner interface. Its
applicability to fixed BIP143 byte families is separate from adaptively formed
component hashes, arbitrary additional SHA inputs and quantum queries. -/
import PQSBImprove.Security.DoubleHashCandidates
import VCVio.OracleComp.SimSemantics.StateT.UntilBad

namespace PQSBImprove.Security.LazyDoubleHash
open OracleComp OracleSpec
open scoped ENNReal

structure Cache (Outer Middle : Type) where
  first : Outer → Option Middle
  owner : Middle → Option Outer
  second : Middle → Option Middle
  flat : Outer → Option Middle
  failed : Bool

def empty (Outer Middle : Type) : Cache Outer Middle :=
  ⟨fun _ => none, fun _ => none, fun _ => none, fun _ => none, false⟩

structure Cache.Coherent {Outer Middle : Type} (cache : Cache Outer Middle) : Prop where
  inverse : ∀ outer middle, cache.first outer = some middle ↔ cache.owner middle = some outer
  mirror : ∀ middle outer, cache.owner middle = some outer → cache.flat outer = cache.second middle
  unused : ∀ outer, cache.first outer = none → cache.flat outer = none

def Cache.Invariant {Outer Middle : Type} (cache : Cache Outer Middle) : Prop :=
  cache.failed = false → cache.Coherent

theorem empty_coherent (Outer Middle : Type) : (empty Outer Middle).Coherent := by
  constructor <;> simp [empty]

theorem empty_invariant (Outer Middle : Type) : (empty Outer Middle).Invariant :=
  fun _ => empty_coherent Outer Middle

section Updates
variable {Outer Middle : Type} [DecidableEq Outer] [DecidableEq Middle]

def recordFirst (cache : Cache Outer Middle) (outer : Outer) (middle : Middle) : Cache Outer Middle :=
  { cache with
    first := Function.update cache.first outer (some middle)
    owner := Function.update cache.owner middle (some outer)
    failed := cache.failed || (cache.owner middle).isSome || (cache.second middle).isSome }

def recordSecond (cache : Cache Outer Middle) (middle value : Middle) : Cache Outer Middle :=
  { cache with
    second := Function.update cache.second middle (some value)
    flat := match cache.owner middle with
      | none => cache.flat
      | some outer => Function.update cache.flat outer (some value) }

theorem recordFirst_coherent {cache : Cache Outer Middle} (coherent : cache.Coherent)
    (outer : Outer) (middle : Middle) (fresh : cache.first outer = none)
    (unowned : cache.owner middle = none) (unqueried : cache.second middle = none) :
    (recordFirst cache outer middle).Coherent := by
  constructor
  · intro other value
    by_cases sameOuter : other = outer
    · subst other
      by_cases sameMiddle : value = middle
      · subst value
        simp [recordFirst]
      · have absent : cache.owner value ≠ some outer := by
          intro owner
          have known := (coherent.inverse outer value).mpr owner
          rw [fresh] at known
          cases known
        simp [recordFirst, sameMiddle, Ne.symm sameMiddle, absent]
    · by_cases sameMiddle : value = middle
      · subst value
        have absent : cache.first other ≠ some middle := by
          intro first
          have known := (coherent.inverse other middle).mp first
          rw [unowned] at known
          cases known
        simp [recordFirst, sameOuter, Ne.symm sameOuter, absent]
      · simpa [recordFirst, sameOuter, sameMiddle] using coherent.inverse other value
  · intro value other owner
    by_cases same : value = middle
    · subst value
      have otherEq : other = outer := by simpa [recordFirst] using owner.symm
      subst other
      simpa [recordFirst, unqueried] using coherent.unused outer fresh
    · exact coherent.mirror value other (by simpa [recordFirst, same] using owner)
  · intro other first
    by_cases same : other = outer
    · subst other
      simp [recordFirst] at first
    · exact coherent.unused other (by simpa [recordFirst, same] using first)

theorem recordSecond_coherent {cache : Cache Outer Middle} (coherent : cache.Coherent)
    (middle value : Middle) : (recordSecond cache middle value).Coherent := by
  constructor
  · exact coherent.inverse
  · intro other outer owner
    change cache.owner other = some outer at owner
    cases assigned : cache.owner middle with
    | none =>
      have different : other ≠ middle := by intro same; subst other; rw [assigned] at owner; cases owner
      simpa [recordSecond, assigned, different] using coherent.mirror other outer owner
    | some target =>
      by_cases same : other = middle
      · subst other
        have equal : outer = target := Option.some.inj (owner.symm.trans assigned)
        subst outer
        simp [recordSecond, assigned]
      · have different : outer ≠ target := by
          intro equal
          subst outer
          have left := (coherent.inverse target other).mpr owner
          have right := (coherent.inverse target middle).mpr assigned
          exact same (Option.some.inj (left.symm.trans right))
        simpa [recordSecond, assigned, different, same] using coherent.mirror other outer owner
  · intro outer first
    change cache.first outer = none at first
    cases assigned : cache.owner middle with
    | none => simpa [recordSecond, assigned] using coherent.unused outer first
    | some target =>
      have different : outer ≠ target := by
        intro equal
        subst outer
        have known := (coherent.inverse target middle).mpr assigned
        rw [first] at known
        cases known
      simpa [recordSecond, assigned, different] using coherent.unused outer first

theorem recordFirst_invariant {cache : Cache Outer Middle} (invariant : cache.Invariant)
    (outer : Outer) (middle : Middle) (fresh : cache.first outer = none) :
    (recordFirst cache outer middle).Invariant := by
  intro good
  have parts : cache.failed = false ∧ cache.owner middle = none ∧ cache.second middle = none := by
    simpa [recordFirst, Bool.or_eq_false_iff, Option.isSome_eq_false_iff, and_assoc] using good
  exact recordFirst_coherent (invariant parts.1) outer middle fresh parts.2.1 parts.2.2

theorem recordSecond_invariant {cache : Cache Outer Middle} (invariant : cache.Invariant)
    (middle value : Middle) : (recordSecond cache middle value).Invariant :=
  fun good => recordSecond_coherent (invariant good) middle value

theorem recordFirst_failed {cache : Cache Outer Middle} (failed : cache.failed = true)
    (outer : Outer) (middle : Middle) : (recordFirst cache outer middle).failed = true := by
  simp [recordFirst, failed]

theorem recordSecond_failed (cache : Cache Outer Middle) (middle value : Middle) :
    (recordSecond cache middle value).failed = cache.failed := rfl

/-- Failure is exactly an assigned intermediate or a prequeried inner input,
not a postulated failure of the target soundness theorem. -/
theorem recordFirst_new_failure {cache : Cache Outer Middle} (good : cache.failed = false)
    (outer : Outer) (middle : Middle) :
    (recordFirst cache outer middle).failed = true ↔
      (cache.owner middle).isSome = true ∨ (cache.second middle).isSome = true := by
  simp only [recordFirst, good, Bool.false_or, Bool.or_eq_true]

theorem recordFirst_good_iff {cache : Cache Outer Middle} (good : cache.failed = false)
    (outer : Outer) (middle : Middle) :
    (recordFirst cache outer middle).failed = false ↔
      cache.owner middle = none ∧ cache.second middle = none := by
  simp only [recordFirst, good, Bool.false_or, Bool.or_eq_false_iff,
    Option.isSome_eq_false_iff, Option.isNone_iff_eq_none]

end Updates

section Handlers
variable {Outer Middle : Type} [DecidableEq Outer] [DecidableEq Middle]

abbrev spec (Outer Middle : Type) : OracleSpec (Outer ⊕ Middle) := OracleSpec.ofFn (fun _ => Middle)

def Cache.raw (cache : Cache Outer Middle) : (spec Outer Middle).QueryCache :=
  ⟨Sum.elim cache.first cache.second⟩

theorem raw_recordFirst (cache : Cache Outer Middle) (outer : Outer) (middle : Middle) :
    (recordFirst cache outer middle).raw = cache.raw.cacheQuery (.inl outer) middle := by
  apply QueryCache.ext
  intro query
  cases query with
  | inl other =>
    by_cases same : other = outer
    · subst other
      rw [QueryCache.cacheQuery_self]
      exact Function.update_self _ _ _
    · rw [QueryCache.cacheQuery_of_ne cache.raw middle (by simp [same])]
      exact Function.update_of_ne same _ _
  | inr inner =>
    rw [QueryCache.cacheQuery_of_ne cache.raw middle (by simp)]
    rfl

theorem raw_recordSecond (cache : Cache Outer Middle) (middle value : Middle) :
    (recordSecond cache middle value).raw = cache.raw.cacheQuery (.inr middle) value := by
  apply QueryCache.ext
  intro query
  cases query with
  | inl outer =>
    rw [QueryCache.cacheQuery_of_ne cache.raw value (by simp)]
    rfl
  | inr other =>
    by_cases same : other = middle
    · subst other
      rw [QueryCache.cacheQuery_self]
      exact Function.update_self _ _ _
    · rw [QueryCache.cacheQuery_of_ne cache.raw value (by simp [same])]
      exact Function.update_of_ne same _ _

omit [DecidableEq Outer] [DecidableEq Middle] in
@[simp] theorem raw_empty : (empty Outer Middle).raw = ∅ := by
  apply QueryCache.ext
  intro query
  cases query <;> rfl

variable [SampleableType Middle]

def firstStep (outer : Outer) : StateT (Cache Outer Middle) ProbComp Middle :=
  fun cache => match cache.first outer with
    | some middle => pure (middle, cache)
    | none => (fun middle => (middle, recordFirst cache outer middle)) <$> ($ᵗ Middle)

def realSecond (middle : Middle) : StateT (Cache Outer Middle) ProbComp Middle :=
  fun cache => match cache.second middle with
    | some value => pure (value, cache)
    | none => (fun value => (value, recordSecond cache middle value)) <$> ($ᵗ Middle)

def idealSecond (middle : Middle) : StateT (Cache Outer Middle) ProbComp Middle :=
  fun cache => match cache.owner middle with
    | none => realSecond middle cache
    | some outer => match cache.flat outer with
      | some value => pure (value, cache)
      | none => (fun value => (value, recordSecond cache middle value)) <$> ($ᵗ Middle)

def real : QueryImpl (spec Outer Middle) (StateT (Cache Outer Middle) ProbComp) :=
  ⟨Sum.elim firstStep realSecond⟩

def ideal : QueryImpl (spec Outer Middle) (StateT (Cache Outer Middle) ProbComp) :=
  ⟨Sum.elim firstStep idealSecond⟩

/-- Erasing only bookkeeping gives the ordinary lazy random oracle on the
disjoint union of actual input domains, even after failure was detected. -/
theorem real_step_projection (query : Outer ⊕ Middle) (cache : Cache Outer Middle) :
    Prod.map id Cache.raw <$> (real query).run cache =
      (randomOracle query).run cache.raw := by
  cases query with
  | inl outer =>
    change Prod.map id Cache.raw <$> firstStep outer cache = _
    rw [randomOracle.run_eq]
    rw [show cache.raw (.inl outer) = cache.first outer from rfl]
    cases found : cache.first outer with
    | some middle =>
      simp only [firstStep, found, map_pure, Prod.map_apply, id_eq]
    | none =>
      simp only [firstStep, found, Functor.map_map, Prod.map_apply, id_eq, raw_recordFirst]
      rw [map_eq_bind_pure_comp]
      rfl
  | inr middle =>
    change Prod.map id Cache.raw <$> realSecond middle cache = _
    rw [randomOracle.run_eq]
    rw [show cache.raw (.inr middle) = cache.second middle from rfl]
    cases found : cache.second middle with
    | some value =>
      simp only [realSecond, found, map_pure, Prod.map_apply, id_eq]
    | none =>
      simp only [realSecond, found, Functor.map_map, Prod.map_apply, id_eq, raw_recordSecond]
      rw [map_eq_bind_pure_comp]
      rfl

theorem real_run_projection {Result : Type} (client : OracleComp (spec Outer Middle) Result)
    (cache : Cache Outer Middle) :
    Prod.map id Cache.raw <$> (simulateQ real client).run cache =
      (simulateQ randomOracle client).run cache.raw :=
  map_run_simulateQ_eq_of_query_map_eq real randomOracle Cache.raw real_step_projection client cache

theorem real_return_eq {Result : Type} (client : OracleComp (spec Outer Middle) Result)
    (cache : Cache Outer Middle) :
    (simulateQ real client).run' cache = (simulateQ randomOracle client).run' cache.raw :=
  run'_simulateQ_eq_of_query_map_eq real randomOracle Cache.raw real_step_projection client cache

theorem second_agree {cache : Cache Outer Middle} (coherent : cache.Coherent) (middle : Middle) :
    realSecond middle cache = idealSecond middle cache := by
  unfold idealSecond
  cases assigned : cache.owner middle with
  | none => rfl
  | some outer =>
    dsimp only
    rw [coherent.mirror middle outer assigned]
    rfl

theorem step_agree (query : Outer ⊕ Middle) (cache : Cache Outer Middle)
    (invariant : cache.Invariant) (good : cache.failed = false) :
    (real query).run cache = (ideal query).run cache := by
  cases query with
  | inl outer => rfl
  | inr middle => exact second_agree (invariant good) middle

theorem firstStep_preserves (property : Cache Outer Middle → Prop)
    (kept : ∀ cache, property cache → ∀ outer middle, cache.first outer = none →
      property (recordFirst cache outer middle)) (outer : Outer) :
    StateT.PreservesInv (firstStep outer) property := by
  intro cache valid result member
  cases found : cache.first outer with
  | some middle =>
    simp only [firstStep, found, StateT.run, mem_support_pure_iff] at member
    subst result
    exact valid
  | none =>
    simp only [firstStep, found, StateT.run, support_map, Set.mem_image] at member
    obtain ⟨middle, _, rfl⟩ := member
    exact kept cache valid outer middle found

theorem realSecond_preserves (property : Cache Outer Middle → Prop)
    (kept : ∀ cache, property cache → ∀ middle value, property (recordSecond cache middle value))
    (middle : Middle) : StateT.PreservesInv (realSecond middle) property := by
  intro cache valid result member
  cases found : cache.second middle with
  | some value =>
    simp only [realSecond, found, StateT.run, mem_support_pure_iff] at member
    subst result
    exact valid
  | none =>
    simp only [realSecond, found, StateT.run, support_map, Set.mem_image] at member
    obtain ⟨value, _, rfl⟩ := member
    exact kept cache valid middle value

theorem idealSecond_preserves (property : Cache Outer Middle → Prop)
    (kept : ∀ cache, property cache → ∀ middle value, property (recordSecond cache middle value))
    (middle : Middle) : StateT.PreservesInv (idealSecond middle) property := by
  intro cache valid result member
  cases assigned : cache.owner middle with
  | none =>
    apply realSecond_preserves property kept middle cache valid result
    simpa only [idealSecond, assigned, StateT.run] using member
  | some outer =>
    cases found : cache.flat outer with
    | some value =>
      simp only [idealSecond, assigned, found, StateT.run, mem_support_pure_iff] at member
      subst result
      exact valid
    | none =>
      simp only [idealSecond, assigned, found, StateT.run, support_map, Set.mem_image] at member
      obtain ⟨value, _, rfl⟩ := member
      exact kept cache valid middle value

theorem real_invariant : QueryImpl.PreservesInv (real (Outer := Outer) (Middle := Middle)) Cache.Invariant := by
  intro query
  cases query with
  | inl outer => exact firstStep_preserves _ (fun _ valid => recordFirst_invariant valid) outer
  | inr middle => exact realSecond_preserves _ (fun _ valid => recordSecond_invariant valid) middle

theorem ideal_invariant : QueryImpl.PreservesInv (ideal (Outer := Outer) (Middle := Middle)) Cache.Invariant := by
  intro query
  cases query with
  | inl outer => exact firstStep_preserves _ (fun _ valid => recordFirst_invariant valid) outer
  | inr middle => exact idealSecond_preserves _ (fun _ valid => recordSecond_invariant valid) middle

theorem real_failed : QueryImpl.PreservesInv (real (Outer := Outer) (Middle := Middle))
    (fun cache => cache.failed = true) := by
  intro query
  cases query with
  | inl outer => exact firstStep_preserves _ (fun _ failed outer middle _ =>
      recordFirst_failed failed outer middle) outer
  | inr middle => exact realSecond_preserves _ (fun _ failed _ _ => failed) middle

theorem ideal_failed : QueryImpl.PreservesInv (ideal (Outer := Outer) (Middle := Middle))
    (fun cache => cache.failed = true) := by
  intro query
  cases query with
  | inl outer => exact firstStep_preserves _ (fun _ failed outer middle _ =>
      recordFirst_failed failed outer middle) outer
  | inr middle => exact idealSecond_preserves _ (fun _ failed _ _ => failed) middle

theorem real_dominated : QueryImpl.DominatedUntilBad
    (real (Outer := Outer) (Middle := Middle)) ideal id Cache.Invariant (fun cache => cache.failed = true) := by
  intro query cache invariant good event
  rw [step_agree query cache invariant (Bool.eq_false_of_not_eq_true good)]
  simpa only [id_eq, Prod.mk.eta] using prEvent_and_le_left ((ideal query).run cache)
    event (fun result => ¬ result.2.failed = true)

theorem ideal_dominated : QueryImpl.DominatedUntilBad
    (ideal (Outer := Outer) (Middle := Middle)) real id Cache.Invariant (fun cache => cache.failed = true) := by
  intro query cache invariant good event
  rw [← step_agree query cache invariant (Bool.eq_false_of_not_eq_true good)]
  simpa only [id_eq, Prod.mk.eta] using prEvent_and_le_left ((real query).run cache)
    event (fun result => ¬ result.2.failed = true)

/-- Every adaptive client has exactly the same joint output/cache law away
from the explicit assignment failure. WithQueryLog also preserves every raw
query and response, including repeated queries and intermediate disclosure. -/
theorem good_event_eq {Result : Type} (client : OracleComp (spec Outer Middle) Result)
    (event : Result × Cache Outer Middle → Prop) :
    Pr{let result ← (simulateQ real client).run (empty Outer Middle)}[
      event result ∧ result.2.failed = false] =
      Pr{let result ← (simulateQ ideal client).run (empty Outer Middle)}[
        event result ∧ result.2.failed = false] := by
  have forward := real_dominated.prEvent_simulateQ_run_map_and_not_bad_le
    real_invariant real_failed client (empty Outer Middle) (empty_invariant Outer Middle)
    (fun result => event result ∧ result.2.failed = false)
  have backward := ideal_dominated.prEvent_simulateQ_run_map_and_not_bad_le
    ideal_invariant ideal_failed client (empty Outer Middle) (empty_invariant Outer Middle)
    (fun result => event result ∧ result.2.failed = false)
  simp only [id_eq, Prod.mk.eta, Bool.not_eq_true, and_self, and_assoc] at forward backward
  exact le_antisymm forward backward

/-- The real experiment transfers to the flat-cache simulator with its bad
event retained. This does not yet assign a numeric bound to that bad event. -/
theorem event_bound {Result : Type} (client : OracleComp (spec Outer Middle) Result)
    (event : Result × Cache Outer Middle → Prop) :
    Pr{let result ← (simulateQ real client).run (empty Outer Middle)}[event result] ≤
      Pr{let result ← (simulateQ ideal client).run (empty Outer Middle)}[event result] +
        Pr{let result ← (simulateQ ideal client).run (empty Outer Middle)}[result.2.failed = true] := by
  have bound := ideal_dominated.prEvent_simulateQ_run_le_map_or_bad
    ideal_invariant ideal_failed client (empty Outer Middle) (empty_invariant Outer Middle) event
  refine (show Pr{let result ← (simulateQ real client).run (empty Outer Middle)}[event result] ≤
    Pr{let result ← (simulateQ ideal client).run (empty Outer Middle)}[
      event result ∨ result.2.failed = true] from ?_).trans (prEvent_or_le _ _ _)
  simpa only [id_eq, Prod.mk.eta] using bound

end Handlers
end PQSBImprove.Security.LazyDoubleHash
