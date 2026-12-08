/- Conditional continuation after literal fixed-schedule exhaustion.
Every scheduled address is constrained to a rejection; cached post-query
replies remain unchanged and the complete original post-query observation
is retained. Feasibility comes from an actual exhausted witness table.
The empty schedule is handled exactly, without requiring a rejection
sampler. These conditional laws require averaging for an unconditional game. -/
import PQSBImprove.Security.CachedContinuation

namespace PQSBImprove.Security.ExhaustedContinuation
open OracleComp OracleSpec Introspection.Script
open scoped ENNReal

variable {X V Domain Value Return K P N S Nonce Payload : Type} {components count : Nat}

noncomputable def mask (indices : Fin count → Domain) (query : Domain) : Bool := by
  classical
  exact decide (∃ index, indices index = query)

def Exhausted (construction : Construction X V K P N S components Value Payload)
    (oracle : X → V) (key : K) (indices : Fin count → Domain)
    (schedule : Fin count → Nonce) (table : Domain → Value) : Prop :=
  construction.rounds oracle key (List.ofFn fun index => (schedule index, table (indices index))) = none

theorem exhausted_iff_allowed (construction : Construction X V K P N S components Value Payload)
    (oracle : X → V) (key : K) (indices : Fin count → Domain)
    (schedule : Fin count → Nonce) (table : Domain → Value) :
    Exhausted construction oracle key indices schedule table ↔
      ∀ query, MaskedResidual.Allowed (fun value => (construction.search oracle key value).isSome)
        (fun _ => none) (mask indices) query (table query) := by
  classical
  rw [Exhausted, FirstSuccessResidual.rounds_eq_none_iff]
  constructor
  · intro failed query selected
    obtain ⟨index, rfl⟩ : ∃ index, indices index = query := by
      simpa only [mask, decide_eq_true_eq] using selected
    simp [failed index]
  · intro allowed index
    have rejected := allowed (indices index) (by simp [mask])
    cases accepted : construction.search oracle key (table (indices index)) <;> simp_all

section Probability
variable [DecidableEq Domain] [Fintype Domain] [Fintype Value] [SampleableType Value]
  (construction : Construction X V K P N S components Value Payload)
  (oracle : X → V) (key : K) (indices : Fin count → Domain)
  (schedule : Fin count → Nonce) (witness : Domain → Value)
  (exhausted : Exhausted construction oracle key indices schedule witness)

omit [DecidableEq Domain] [Fintype Domain] [Fintype Value] [SampleableType Value] in
include exhausted in
/-- A feasible nonempty exhausted schedule supplies a concrete rejected
value, so the rejection sampler is constructed instead of assumed. -/
theorem rejected_exists (positive : 0 < count) : ∃ value, construction.search oracle key value = none := by
  have failures := (FirstSuccessResidual.rounds_eq_none_iff construction oracle key schedule
    (fun index => witness (indices index))).mp exhausted
  exact ⟨witness (indices ⟨0, positive⟩), failures ⟨0, positive⟩⟩

include exhausted in
theorem conditional_event
    [SampleableType (RejectedSampling.Rejected (fun value => (construction.search oracle key value).isSome))]
    (event : (Domain → Value) → Prop) :
    Pr{let table ← $ᵗ (Domain → Value)}[
      Exhausted construction oracle key indices schedule table ∧ event table] /
    Pr{let table ← $ᵗ (Domain → Value)}[Exhausted construction oracle key indices schedule table] =
    Pr{let original ← $ᵗ (Domain → Value)
       let replacement ← $ᵗ (Domain → RejectedSampling.Rejected (fun value => (construction.search oracle key value).isSome))}[
      event (fun query => if mask indices query then (replacement query).val else original query)] := by
  classical
  let accepted := fun value => (construction.search oracle key value).isSome
  let : Nonempty (MaskedResidual.Family accepted (fun _ : Domain => none) (mask indices)) :=
    ⟨fun query => ⟨witness query, (exhausted_iff_allowed construction oracle key indices schedule witness).mp exhausted query⟩⟩
  let sampler : SampleableType (MaskedResidual.Family accepted (fun _ : Domain => none) (mask indices)) :=
    SampleableType.ofFintype _
  have numerator := prEvent_congr ($ᵗ (Domain → Value))
    (fun table => Exhausted construction oracle key indices schedule table ∧ event table)
    (fun table => (∀ query, MaskedResidual.Allowed accepted (fun _ => none) (mask indices) query (table query)) ∧ event table)
    (fun table => and_congr (exhausted_iff_allowed construction oracle key indices schedule table) Iff.rfl)
  have denominator := prEvent_congr ($ᵗ (Domain → Value))
    (fun table => Exhausted construction oracle key indices schedule table)
    (fun table => ∀ query, MaskedResidual.Allowed accepted (fun _ => none) (mask indices) query (table query))
    (exhausted_iff_allowed construction oracle key indices schedule)
  rw [numerator, denominator, MaskedResidual.conditional_event accepted (fun _ => none) (mask indices) sampler event]
  rfl

include exhausted in
/-- Both continuation-event directions after feasible exhaustion cost at
most Q times the one-cell success mass. Cached replies and repeated query
records are retained. There is no search-length term. -/
theorem event_bounds (cache : Domain → Option Value) (postquery : Strategy X V Domain Value Return)
    (queries : Nat) (bounded : postquery.Within (fun _ _ => True) queries)
    (event : Return × List (Domain × Value) → Prop) :
    let conditioned := Pr{let table ← $ᵗ (Domain → Value)}[
      Exhausted construction oracle key indices schedule table ∧
        event (RejectedQueries.observe oracle (completeTable (QueryCache.ofFn cache) table) postquery)] /
      Pr{let table ← $ᵗ (Domain → Value)}[Exhausted construction oracle key indices schedule table]
    let fresh := Pr{let table ← $ᵗ (Domain → Value)}[
      event (RejectedQueries.observe oracle (completeTable (QueryCache.ofFn cache) table) postquery)]
    let error := queries * Pr{let value ← $ᵗ Value}[(construction.search oracle key value).isSome = true]
    conditioned ≤ fresh + error ∧ fresh ≤ conditioned + error := by
  classical
  dsimp only
  by_cases empty : count = 0
  · subst count
    have always (table : Domain → Value) : Exhausted construction oracle key indices schedule table := by
      rw [Exhausted, FirstSuccessResidual.rounds_eq_none_iff]
      intro index
      exact Fin.elim0 index
    have numerator := prEvent_congr ($ᵗ (Domain → Value))
      (fun table => Exhausted construction oracle key indices schedule table ∧
        event (RejectedQueries.observe oracle (completeTable (QueryCache.ofFn cache) table) postquery))
      (fun table => event (RejectedQueries.observe oracle (completeTable (QueryCache.ofFn cache) table) postquery))
      (fun table => and_iff_right (always table))
    have denominator := (SampleableType.prEvent_uniformSample_eq_one_iff
      (Exhausted construction oracle key indices schedule)).mpr always
    rw [numerator, denominator, div_one]
    exact ⟨le_add_of_nonneg_right zero_le, le_add_of_nonneg_right zero_le⟩
  · obtain ⟨value, rejected⟩ := rejected_exists construction oracle key indices schedule witness exhausted (by omega)
    let accepted := fun value => (construction.search oracle key value).isSome
    let : Nonempty (RejectedSampling.Rejected accepted) := ⟨⟨value, by simp [accepted, rejected]⟩⟩
    let : SampleableType (RejectedSampling.Rejected accepted) := SampleableType.ofFintype _
    let continuing := fun table => event (RejectedQueries.observe oracle
      (completeTable (QueryCache.ofFn cache) table) postquery)
    have law := conditional_event construction oracle key indices schedule witness exhausted continuing
    rw [law]
    have left := RejectedQueries.residual_event_le accepted oracle
      (CachedContinuation.program cache postquery []) (mask indices) ∅ queries
      (CachedContinuation.program_budget cache postquery queries bounded []) (fun result => event result.1)
    have right := RejectedQueries.uniform_event_le accepted oracle
      (CachedContinuation.program cache postquery []) (mask indices) ∅ queries
      (CachedContinuation.program_budget cache postquery queries bounded []) (fun result => event result.1)
    constructor
    · simpa only [completeTable_empty, CachedContinuation.program_observation] using left
    · simpa only [completeTable_empty, CachedContinuation.program_observation] using right

end Probability

end PQSBImprove.Security.ExhaustedContinuation
