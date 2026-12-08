/- Exact table conditioning after an adaptive deterministic prequery phase.
The observed transcript records ordered challenge queries and full answers.
For a fixed base oracle, matching this transcript is equivalent to agreeing
with its induced cache; the returned value then agrees automatically.

The conditional completion law is proved from this execution equivalence.
No cache-distribution premise or independence of an adaptive query list is
assumed. This is still a finite ideal challenge-table statement. -/
import PQSBImprove.Security.FirstSuccessResidual

namespace PQSBImprove.Security.AdaptiveResidual
open OracleComp OracleSpec Introspection.Script
open scoped ENNReal

variable {X V Domain Value Return : Type}

def transcript (oracle : X → V) (table : Domain → Value)
    (strategy : Strategy X V Domain Value Return) : List (Domain × Value) :=
  (strategy.labels oracle table).map fun query => (query, table query)

def Agrees (oracle : X → V) (reference table : Domain → Value)
    (strategy : Strategy X V Domain Value Return) : Prop :=
  ∀ query ∈ strategy.labels oracle reference, table query = reference query

/-- Adaptive query choices are retained in order, and each reply is kept
in full. Agreement on those observed cells reconstructs the same path. -/
theorem transcript_eq_iff (oracle : X → V) (reference table : Domain → Value)
    (strategy : Strategy X V Domain Value Return) :
    transcript oracle table strategy = transcript oracle reference strategy ↔
      Agrees oracle reference table strategy := by
  constructor
  · intro same query member
    have observed : (query, reference query) ∈ transcript oracle table strategy := by
      rw [same]
      exact List.mem_map.mpr ⟨query, member, rfl⟩
    obtain ⟨actual, _, equal⟩ := List.mem_map.mp observed
    have queryEq : actual = query := congrArg Prod.fst equal
    subst actual
    exact congrArg Prod.snd equal
  · intro agrees
    have labels := (Strategy.run_congr oracle reference table strategy agrees).2
    unfold transcript
    rw [labels]
    apply List.map_congr_left
    intro query member
    exact Prod.ext rfl (agrees query member)

theorem run_eq_of_transcript (oracle : X → V) (reference table : Domain → Value)
    (strategy : Strategy X V Domain Value Return)
    (same : transcript oracle table strategy = transcript oracle reference strategy) :
    strategy.run oracle table = strategy.run oracle reference :=
  (Strategy.run_congr oracle reference table strategy ((transcript_eq_iff oracle reference table strategy).mp same)).1

/-- Recording the phase's complete return value adds no hidden condition
once the actual ordered transcript is fixed. -/
theorem transcript_return_iff (oracle : X → V) (reference table : Domain → Value)
    (strategy : Strategy X V Domain Value Return) :
    (transcript oracle table strategy, strategy.run oracle table) =
        (transcript oracle reference strategy, strategy.run oracle reference) ↔
      transcript oracle table strategy = transcript oracle reference strategy := by
  constructor
  · exact fun same => congrArg Prod.fst same
  · exact fun same => Prod.ext same (run_eq_of_transcript oracle reference table strategy same)

variable [DecidableEq Domain]

def traceCache (oracle : X → V) (reference : Domain → Value)
    (strategy : Strategy X V Domain Value Return) : Domain → Option Value :=
  fun query => if query ∈ strategy.labels oracle reference then some (reference query) else none

def CellMatches (cache : Domain → Option Value) (query : Domain) (candidate : Value) : Prop :=
  ∀ cached, cache query = some cached → candidate = cached

theorem cache_iff_agrees (oracle : X → V) (reference table : Domain → Value)
    (strategy : Strategy X V Domain Value Return) :
    (∀ query, CellMatches (traceCache oracle reference strategy) query (table query)) ↔
      Agrees oracle reference table strategy := by
  constructor
  · intro compatible query member
    exact compatible query (reference query) (by simp [traceCache, member])
  · intro agrees query cached stored
    by_cases member : query ∈ strategy.labels oracle reference
    · have same : reference query = cached := by simpa [traceCache, member] using stored
      exact (agrees query member).trans same
    · simp [traceCache, member] at stored

theorem transcript_eq_iff_cache (oracle : X → V) (reference table : Domain → Value)
    (strategy : Strategy X V Domain Value Return) :
    transcript oracle table strategy = transcript oracle reference strategy ↔
      ∀ query, CellMatches (traceCache oracle reference strategy) query (table query) :=
  (transcript_eq_iff oracle reference table strategy).trans (cache_iff_agrees oracle reference table strategy).symm

abbrev Completion (oracle : X → V) (reference : Domain → Value)
    (strategy : Strategy X V Domain Value Return) :=
  (query : Domain) → {candidate : Value // CellMatches (traceCache oracle reference strategy) query candidate}

theorem completion_nonempty (oracle : X → V) (reference : Domain → Value)
    (strategy : Strategy X V Domain Value Return) : Nonempty (Completion oracle reference strategy) := by
  have compatible := (transcript_eq_iff_cache oracle reference reference strategy).mp rfl
  exact ⟨fun query => ⟨reference query, compatible query⟩⟩

section Probability
variable [Fintype Domain] [Fintype Value] [SampleableType Value]

@[instance_reducible] noncomputable def completionSampler (oracle : X → V) (reference : Domain → Value)
    (strategy : Strategy X V Domain Value Return) : SampleableType (Completion oracle reference strategy) := by
  classical
  letI := completion_nonempty oracle reference strategy
  exact SampleableType.ofFintype _

/-- Adaptive transcript conditioning gives exactly the uniform dependent
product of compatible cell completions, for every event on the full table. -/
theorem conditional_transcript (oracle : X → V) (reference : Domain → Value)
    (strategy : Strategy X V Domain Value Return) (event : (Domain → Value) → Prop) :
    Pr{let table ← $ᵗ (Domain → Value)}[
        transcript oracle table strategy = transcript oracle reference strategy ∧ event table] /
      Pr{let table ← $ᵗ (Domain → Value)}[
        transcript oracle table strategy = transcript oracle reference strategy] =
      Pr{let family ← @uniformSample _ (completionSampler oracle reference strategy)}[
        event (fun query => (family query).val)] := by
  have numerator := prEvent_congr ($ᵗ (Domain → Value))
    (fun table => transcript oracle table strategy = transcript oracle reference strategy ∧ event table)
    (fun table => (∀ query, CellMatches (traceCache oracle reference strategy) query (table query)) ∧ event table)
    (fun table => and_congr (transcript_eq_iff_cache oracle reference table strategy) Iff.rfl)
  have denominator := prEvent_congr ($ᵗ (Domain → Value))
    (fun table => transcript oracle table strategy = transcript oracle reference strategy)
    (fun table => ∀ query, CellMatches (traceCache oracle reference strategy) query (table query))
    (fun table => transcript_eq_iff_cache oracle reference table strategy)
  rw [numerator, denominator]
  exact FirstSuccessResidual.conditional_product (CellMatches (traceCache oracle reference strategy))
    (inferInstance : SampleableType (Domain → Value)) (completionSampler oracle reference strategy) event

omit [Fintype Value] [DecidableEq Domain] in
theorem transcript_positive (oracle : X → V) (reference : Domain → Value)
    (strategy : Strategy X V Domain Value Return) :
    0 < Pr{let table ← $ᵗ (Domain → Value)}[
      transcript oracle table strategy = transcript oracle reference strategy] :=
  (SampleableType.prEvent_uniformSample_pos_iff _).mpr ⟨reference, rfl⟩

end Probability

section Signing
variable {Payload Nonce K P N S : Type} {components count : Nat}
  (construction : Construction X V K P N S components Value Payload)

/-- Local constraints after the prequery transcript and a signing outcome.
Queries outside the chosen schedule keep only their cache constraints. -/
def ScheduledAllowed (accept : Value → Option Payload) (cache : Domain → Option Value)
    (embed : Fin count → Domain) (chosen : Fin count) (value : Value)
    (query : Domain) (candidate : Value) : Prop :=
  CellMatches cache query candidate ∧
    ∀ index, embed index = query →
      (index < chosen → accept candidate = none) ∧ (index = chosen → candidate = value)

omit [DecidableEq Domain] in
theorem scheduled_allowed_iff (accept : Value → Option Payload) (cache : Domain → Option Value)
    (embed : Fin count → Domain) (chosen : Fin count) (value : Value) (table : Domain → Value) :
    (∀ query, ScheduledAllowed accept cache embed chosen value query (table query)) ↔
      (∀ query, CellMatches cache query (table query)) ∧ table (embed chosen) = value ∧
        ∀ index, index < chosen → accept (table (embed index)) = none := by
  constructor
  · intro allowed
    exact ⟨fun query => (allowed query).1,
      ((allowed (embed chosen)).2 chosen rfl).2 rfl,
      fun index => ((allowed (embed index)).2 index rfl).1⟩
  · rintro ⟨cached, selected, earlier⟩ query
    refine ⟨cached query, ?_⟩
    intro index same
    refine ⟨fun before => same ▸ earlier index before, ?_⟩
    intro atChosen
    subst index
    exact same ▸ selected

/-- The schedule's query embedding may be selected by the entire adaptive
prequery return value. Fixing the real transcript fixes that return value,
so no independence assumption on the chosen embedding is needed. -/
def Observed (oracle : X → V) (key : K) (reference : Domain → Value)
    (strategy : Strategy X V Domain Value Return) (choose : Return → Fin count → Domain)
    (schedule : Fin count → Nonce) (chosen : Fin count) (value : Value) (payload : Payload)
    (table : Domain → Value) : Prop :=
  transcript oracle table strategy = transcript oracle reference strategy ∧
    construction.rounds oracle key (List.ofFn fun index =>
      (schedule index, table (choose (strategy.run oracle table) index))) =
        some (schedule chosen, payload, value)

theorem observed_iff_allowed (oracle : X → V) (key : K) (reference : Domain → Value)
    (strategy : Strategy X V Domain Value Return) (choose : Return → Fin count → Domain)
    (schedule : Fin count → Nonce) (distinct : Function.Injective schedule)
    (chosen : Fin count) (value : Value) (payload : Payload)
    (accepted : construction.search oracle key value = some payload) (table : Domain → Value) :
    Observed construction oracle key reference strategy choose schedule chosen value payload table ↔
      ∀ query, ScheduledAllowed (construction.search oracle key) (traceCache oracle reference strategy)
        (choose (strategy.run oracle reference)) chosen value query (table query) := by
  rw [scheduled_allowed_iff]
  constructor
  · rintro ⟨traceEq, returned⟩
    have runEq := run_eq_of_transcript oracle reference table strategy traceEq
    rw [runEq] at returned
    obtain ⟨selected, _, earlier⟩ :=
      (FirstSuccessResidual.rounds_eq_some_iff construction oracle key schedule distinct
        (fun index => table (choose (strategy.run oracle reference) index)) chosen value payload).mp returned
    exact ⟨(transcript_eq_iff_cache oracle reference table strategy).mp traceEq, selected, earlier⟩
  · rintro ⟨cached, selected, earlier⟩
    have traceEq := (transcript_eq_iff_cache oracle reference table strategy).mpr cached
    refine ⟨traceEq, ?_⟩
    rw [run_eq_of_transcript oracle reference table strategy traceEq]
    exact (FirstSuccessResidual.rounds_eq_some_iff construction oracle key schedule distinct
      (fun index => table (choose (strategy.run oracle reference) index)) chosen value payload).mpr
      ⟨selected, accepted, earlier⟩

abbrev SigningCompletion (oracle : X → V) (key : K) (reference : Domain → Value)
    (strategy : Strategy X V Domain Value Return) (choose : Return → Fin count → Domain)
    (chosen : Fin count) (value : Value) :=
  (query : Domain) → {candidate : Value //
    ScheduledAllowed (construction.search oracle key) (traceCache oracle reference strategy)
      (choose (strategy.run oracle reference)) chosen value query candidate}

/-- A witnessed joint observation constructs its complete compatible
residual family. Feasibility is not an assumed conditional-distribution law. -/
theorem signingCompletion_nonempty (oracle : X → V) (key : K) (reference : Domain → Value)
    (strategy : Strategy X V Domain Value Return) (choose : Return → Fin count → Domain)
    (schedule : Fin count → Nonce) (distinct : Function.Injective schedule)
    (chosen : Fin count) (value : Value) (payload : Payload)
    (accepted : construction.search oracle key value = some payload)
    (witness : Domain → Value)
    (observed : Observed construction oracle key reference strategy choose schedule chosen value payload witness) :
    Nonempty (SigningCompletion construction oracle key reference strategy choose chosen value) := by
  have allowed := (observed_iff_allowed construction oracle key reference strategy choose schedule distinct
    chosen value payload accepted witness).mp observed
  exact ⟨fun query => ⟨witness query, allowed query⟩⟩

variable [Fintype Domain] [Fintype Value] [SampleableType Value]

@[instance_reducible] noncomputable def signingSampler (oracle : X → V) (key : K)
    (reference : Domain → Value) (strategy : Strategy X V Domain Value Return)
    (choose : Return → Fin count → Domain) (schedule : Fin count → Nonce)
    (distinct : Function.Injective schedule) (chosen : Fin count) (value : Value) (payload : Payload)
    (accepted : construction.search oracle key value = some payload) (witness : Domain → Value)
    (observed : Observed construction oracle key reference strategy choose schedule chosen value payload witness) :
    SampleableType (SigningCompletion construction oracle key reference strategy choose chosen value) := by
  classical
  letI := signingCompletion_nonempty construction oracle key reference strategy choose schedule distinct
    chosen value payload accepted witness observed
  exact SampleableType.ofFintype _

omit [Fintype Value] [DecidableEq Domain] in
theorem observed_positive (oracle : X → V) (key : K) (reference : Domain → Value)
    (strategy : Strategy X V Domain Value Return) (choose : Return → Fin count → Domain)
    (schedule : Fin count → Nonce) (chosen : Fin count) (value : Value) (payload : Payload)
    (witness : Domain → Value)
    (observed : Observed construction oracle key reference strategy choose schedule chosen value payload witness) :
    0 < Pr{let table ← $ᵗ (Domain → Value)}[
      Observed construction oracle key reference strategy choose schedule chosen value payload table] :=
  (SampleableType.prEvent_uniformSample_pos_iff _).mpr ⟨witness, observed⟩

/-- Exact complete-table law after an actual adaptive prequery transcript
and literal first-success outcome. Both the returned payload and accepted
full value are retained. Uniform completion samplers are interchangeable. -/
theorem conditional_signing (oracle : X → V) (key : K) (reference : Domain → Value)
    (strategy : Strategy X V Domain Value Return) (choose : Return → Fin count → Domain)
    (schedule : Fin count → Nonce) (distinct : Function.Injective schedule)
    (chosen : Fin count) (value : Value) (payload : Payload)
    (accepted : construction.search oracle key value = some payload)
    (sampler : SampleableType (SigningCompletion construction oracle key reference strategy choose chosen value))
    (event : (Domain → Value) → Prop) :
    Pr{let table ← $ᵗ (Domain → Value)}[
        Observed construction oracle key reference strategy choose schedule chosen value payload table ∧ event table] /
      Pr{let table ← $ᵗ (Domain → Value)}[
        Observed construction oracle key reference strategy choose schedule chosen value payload table] =
      Pr{let family ← @uniformSample _ sampler}[event (fun query => (family query).val)] := by
  let allowed := ScheduledAllowed (construction.search oracle key) (traceCache oracle reference strategy)
    (choose (strategy.run oracle reference)) chosen value
  have numerator := prEvent_congr ($ᵗ (Domain → Value))
    (fun table => Observed construction oracle key reference strategy choose schedule chosen value payload table ∧ event table)
    (fun table => (∀ query, allowed query (table query)) ∧ event table)
    (fun table => and_congr (observed_iff_allowed construction oracle key reference strategy choose schedule distinct
      chosen value payload accepted table) Iff.rfl)
  have denominator := prEvent_congr ($ᵗ (Domain → Value))
    (fun table => Observed construction oracle key reference strategy choose schedule chosen value payload table)
    (fun table => ∀ query, allowed query (table query))
    (fun table => observed_iff_allowed construction oracle key reference strategy choose schedule distinct
      chosen value payload accepted table)
  rw [numerator, denominator]
  exact FirstSuccessResidual.conditional_product allowed
    (inferInstance : SampleableType (Domain → Value)) sampler event

end Signing

end PQSBImprove.Security.AdaptiveResidual
