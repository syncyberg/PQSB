/- Query-limited coupling after an actual adaptive prequery transcript
and a literal first-success outcome. The observation is converted to a
fixed cache containing the accepted full value and a rejected-prefix mask.
The exact residual law is derived, not supplied as a cache assumption.
Only subsequently queried uncached prefix cells incur a coupling charge;
the unused suffix is unchanged. All statements use a finite ideal table. -/
import PQSBImprove.Security.MaskedResidual

namespace PQSBImprove.Security.ObservedQueries
open OracleComp OracleSpec Introspection.Script
open scoped ENNReal

variable {Domain Value Payload : Type} {count : Nat} [DecidableEq Domain]

noncomputable def prefixMask (embed : Fin count → Domain) (chosen : Fin count) (query : Domain) : Bool :=
  decide (∃ index, index < chosen ∧ embed index = query)

def outcomeCache (cache : Domain → Option Value) (selected : Domain) (value : Value) : Domain → Option Value :=
  Function.update cache selected (some value)

/-- A feasible observation fixes the accepted cell even if it was already
cached. Repeated schedule inputs remain one table coordinate. -/
theorem allowed_iff (accept : Value → Option Payload) (cache : Domain → Option Value)
    (embed : Fin count → Domain) (chosen : Fin count) (value : Value)
    (witness : Domain → Value)
    (valid : ∀ query, AdaptiveResidual.ScheduledAllowed accept cache embed chosen value query (witness query))
    (query : Domain) (candidate : Value) :
    MaskedResidual.Allowed (fun value => (accept value).isSome)
      (outcomeCache cache (embed chosen) value) (prefixMask embed chosen) query candidate ↔
        AdaptiveResidual.ScheduledAllowed accept cache embed chosen value query candidate := by
  classical
  by_cases selected : query = embed chosen
  · subst query
    have atChosen : witness (embed chosen) = value := ((valid (embed chosen)).2 chosen rfl).2 rfl
    have valueValid : AdaptiveResidual.ScheduledAllowed accept cache embed chosen value (embed chosen) value :=
      atChosen ▸ valid (embed chosen)
    have equivalent : candidate = value ↔
        AdaptiveResidual.ScheduledAllowed accept cache embed chosen value (embed chosen) candidate := by
      constructor
      · intro same
        simpa only [same] using valueValid
      · exact fun allowed => (allowed.2 chosen rfl).2 rfl
    simpa only [MaskedResidual.Allowed, outcomeCache, Function.update_self] using equivalent
  · cases stored : cache query with
    | some saved =>
      have witnessEq : witness query = saved := (valid query).1 saved stored
      have savedValid : AdaptiveResidual.ScheduledAllowed accept cache embed chosen value query saved :=
        witnessEq ▸ valid query
      have equivalent : candidate = saved ↔
          AdaptiveResidual.ScheduledAllowed accept cache embed chosen value query candidate := by
        constructor
        · intro same
          simpa only [same] using savedValid
        · exact fun allowed => allowed.1 saved stored
      simpa only [MaskedResidual.Allowed, outcomeCache, Function.update_of_ne selected, stored] using equivalent
    | none =>
      simp only [MaskedResidual.Allowed, outcomeCache, Function.update_of_ne selected, stored]
      constructor
      · intro allowed
        refine ⟨by simp [AdaptiveResidual.CellMatches, stored], ?_⟩
        intro index atQuery
        constructor
        · intro before
          have masked : prefixMask embed chosen query = true := by
            simp only [prefixMask, decide_eq_true_eq]
            exact ⟨index, before, atQuery⟩
          cases result : accept candidate <;> simp_all
        · intro atChosen
          subst index
          exact False.elim (selected atQuery.symm)
      · intro allowed masked
        obtain ⟨index, before, atQuery⟩ : ∃ index, index < chosen ∧ embed index = query := by
          simpa only [prefixMask, decide_eq_true_eq] using masked
        simp [((allowed.2 index atQuery).1 before)]

section Signing
variable {X V K P N S Nonce Before After : Type} {components : Nat}
  (construction : Construction X V K P N S components Value Payload)
  (oracle : X → V) (key : K) (reference : Domain → Value)
  (prequery : Strategy X V Domain Value Before) (choose : Before → Fin count → Domain)
  (schedule : Fin count → Nonce) (distinct : Function.Injective schedule)
  (chosen : Fin count) (value : Value) (payload : Payload)
  (accepted : construction.search oracle key value = some payload)
  (witness : Domain → Value)
  (observed : AdaptiveResidual.Observed construction oracle key reference prequery choose schedule chosen value payload witness)

abbrev cache := outcomeCache (AdaptiveResidual.traceCache oracle reference prequery)
  (choose (prequery.run oracle reference) chosen) value

noncomputable abbrev mask := prefixMask (choose (prequery.run oracle reference)) chosen

include distinct accepted observed in
theorem observed_iff_masked (table : Domain → Value) :
    AdaptiveResidual.Observed construction oracle key reference prequery choose schedule chosen value payload table ↔
      ∀ query, MaskedResidual.Allowed (fun value => (construction.search oracle key value).isSome)
        (cache oracle reference prequery choose chosen value)
        (mask oracle reference prequery choose chosen) query (table query) := by
  rw [AdaptiveResidual.observed_iff_allowed construction oracle key reference prequery choose schedule distinct chosen value payload accepted]
  apply forall_congr'
  intro query
  exact (allowed_iff (construction.search oracle key) (AdaptiveResidual.traceCache oracle reference prequery)
    (choose (prequery.run oracle reference)) chosen value witness
    ((AdaptiveResidual.observed_iff_allowed construction oracle key reference prequery choose schedule distinct chosen value payload accepted witness).mp observed)
    query (table query)).symm

variable [Fintype Domain] [Fintype Value] [SampleableType Value]

@[instance_reducible] noncomputable def familySampler :
    SampleableType (MaskedResidual.Family (fun value => (construction.search oracle key value).isSome)
      (cache oracle reference prequery choose chosen value) (mask oracle reference prequery choose chosen)) := by
  classical
  have valid := (observed_iff_masked construction oracle key reference prequery choose schedule distinct chosen value payload accepted witness observed witness).mp observed
  letI : Nonempty (MaskedResidual.Family (fun value => (construction.search oracle key value).isSome)
      (cache oracle reference prequery choose chosen value) (mask oracle reference prequery choose chosen)) :=
    ⟨fun query => ⟨witness query, valid query⟩⟩
  exact SampleableType.ofFintype _

variable [SampleableType (RejectedSampling.Rejected (fun value => (construction.search oracle key value).isSome))]

include distinct accepted observed in
/-- Exact full-table law after the observed prequery path and signing
result. Rejection sampling occurs only under the derived prefix mask. -/
theorem conditional_event (event : (Domain → Value) → Prop) :
    Pr{let table ← $ᵗ (Domain → Value)}[
      AdaptiveResidual.Observed construction oracle key reference prequery choose schedule chosen value payload table ∧ event table] /
    Pr{let table ← $ᵗ (Domain → Value)}[
      AdaptiveResidual.Observed construction oracle key reference prequery choose schedule chosen value payload table] =
    Pr{let original ← $ᵗ (Domain → Value); let replacement ← $ᵗ (Domain → RejectedSampling.Rejected (fun value => (construction.search oracle key value).isSome))}[
      event (completeTable (QueryCache.ofFn (cache oracle reference prequery choose chosen value))
        (fun query => if mask oracle reference prequery choose chosen query then (replacement query).val else original query))] := by
  have equivalent := observed_iff_masked construction oracle key reference prequery choose schedule distinct chosen value payload accepted witness observed
  have numerator := prEvent_congr ($ᵗ (Domain → Value))
    (fun table => AdaptiveResidual.Observed construction oracle key reference prequery choose schedule chosen value payload table ∧ event table)
    (fun table => (∀ query, MaskedResidual.Allowed (fun value => (construction.search oracle key value).isSome)
      (cache oracle reference prequery choose chosen value) (mask oracle reference prequery choose chosen) query (table query)) ∧ event table)
    (fun table => and_congr (equivalent table) Iff.rfl)
  have denominator := prEvent_congr ($ᵗ (Domain → Value))
    (fun table => AdaptiveResidual.Observed construction oracle key reference prequery choose schedule chosen value payload table)
    (fun table => ∀ query, MaskedResidual.Allowed (fun value => (construction.search oracle key value).isSome)
      (cache oracle reference prequery choose chosen value) (mask oracle reference prequery choose chosen) query (table query)) equivalent
  rw [numerator, denominator]
  exact MaskedResidual.conditional_event (fun value => (construction.search oracle key value).isSome)
    (cache oracle reference prequery choose chosen value) (mask oracle reference prequery choose chosen)
    (familySampler construction oracle key reference prequery choose schedule distinct chosen value payload accepted witness observed) event

include distinct accepted observed in
/-- After the actual transcript and full signing result, any bounded
adaptive continuation differs from fresh completion of the observed cache
by at most its query count times the one-draw signing success probability.
The accepted value is retained in both games, and unused suffix cells are
never replaced. No uniform nonce hypothesis is used. -/
theorem continuation_le (postquery : Strategy X V Domain Value After)
    (queries : Nat) (bounded : postquery.Within (fun _ _ => True) queries)
    (event : After × List (Domain × Value) → Prop) :
    Pr{let table ← $ᵗ (Domain → Value)}[
      AdaptiveResidual.Observed construction oracle key reference prequery choose schedule chosen value payload table ∧
        event (RejectedQueries.observe oracle table postquery)] /
    Pr{let table ← $ᵗ (Domain → Value)}[
      AdaptiveResidual.Observed construction oracle key reference prequery choose schedule chosen value payload table] ≤
    Pr{let table ← $ᵗ (Domain → Value)}[
      event (RejectedQueries.observe oracle
        (completeTable (QueryCache.ofFn (cache oracle reference prequery choose chosen value)) table) postquery)] +
      queries * Pr{let candidate ← $ᵗ Value}[(construction.search oracle key candidate).isSome = true] := by
  rw [conditional_event construction oracle key reference prequery choose schedule distinct chosen value payload accepted witness observed
    (fun table => event (RejectedQueries.observe oracle table postquery))]
  exact RejectedQueries.residual_event_le (fun candidate => (construction.search oracle key candidate).isSome)
    oracle postquery (mask oracle reference prequery choose chosen)
    (QueryCache.ofFn (cache oracle reference prequery choose chosen value)) queries bounded event

include distinct accepted observed in
/-- The same derived coupling gives the reverse all-event inequality;
both directions preserve the complete continuation and ordered answers. -/
theorem uniform_le_continuation (postquery : Strategy X V Domain Value After)
    (queries : Nat) (bounded : postquery.Within (fun _ _ => True) queries)
    (event : After × List (Domain × Value) → Prop) :
    Pr{let table ← $ᵗ (Domain → Value)}[
      event (RejectedQueries.observe oracle
        (completeTable (QueryCache.ofFn (cache oracle reference prequery choose chosen value)) table) postquery)] ≤
    Pr{let table ← $ᵗ (Domain → Value)}[
      AdaptiveResidual.Observed construction oracle key reference prequery choose schedule chosen value payload table ∧
        event (RejectedQueries.observe oracle table postquery)] /
    Pr{let table ← $ᵗ (Domain → Value)}[
      AdaptiveResidual.Observed construction oracle key reference prequery choose schedule chosen value payload table] +
      queries * Pr{let candidate ← $ᵗ Value}[(construction.search oracle key candidate).isSome = true] := by
  rw [conditional_event construction oracle key reference prequery choose schedule distinct chosen value payload accepted witness observed
    (fun table => event (RejectedQueries.observe oracle table postquery))]
  exact RejectedQueries.uniform_event_le (fun candidate => (construction.search oracle key candidate).isSome)
    oracle postquery (mask oracle reference prequery choose chosen)
    (QueryCache.ofFn (cache oracle reference prequery choose chosen value)) queries bounded event

end Signing
end PQSBImprove.Security.ObservedQueries
