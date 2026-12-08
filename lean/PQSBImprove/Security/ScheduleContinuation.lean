/- The actual first-success continuation bound without an assumed
nonempty rejection fiber. When a rejected value exists its finite uniform
sampler is constructed. Otherwise every feasible rejected prefix is empty,
and the exact remaining law is fresh completion of the observed cache.
The full accepted value, payload and ordered adaptive transcript remain
fixed in the conditioning event. -/
import PQSBImprove.Security.ObservedQueries

namespace PQSBImprove.Security.ScheduleContinuation
open OracleComp OracleSpec Introspection.Script
open scoped ENNReal

variable {Domain Value Payload X V K P N S Nonce Before After : Type} {components count : Nat}
  [DecidableEq Domain] [Fintype Domain] [Fintype Value] [SampleableType Value]
  (construction : Construction X V K P N S components Value Payload)
  (oracle : X → V) (key : K) (reference : Domain → Value)
  (prequery : Strategy X V Domain Value Before) (choose : Before → Fin count → Domain)
  (schedule : Fin count → Nonce) (distinct : Function.Injective schedule)
  (chosen : Fin count) (value : Value) (payload : Payload)
  (accepted : construction.search oracle key value = some payload)
  (witness : Domain → Value)
  (observed : AdaptiveResidual.Observed construction oracle key reference prequery choose schedule chosen value payload witness)

include distinct accepted observed in
/-- An empty rejected mask needs no rejection sampler at all. -/
theorem empty_mask_event (empty : ∀ query, ObservedQueries.mask oracle reference prequery choose chosen query = false)
    (event : (Domain → Value) → Prop) :
    Pr{let table ← $ᵗ (Domain → Value)}[
      AdaptiveResidual.Observed construction oracle key reference prequery choose schedule chosen value payload table ∧ event table] /
    Pr{let table ← $ᵗ (Domain → Value)}[
      AdaptiveResidual.Observed construction oracle key reference prequery choose schedule chosen value payload table] =
    Pr{let table ← $ᵗ (Domain → Value)}[
      event (completeTable (QueryCache.ofFn (ObservedQueries.cache oracle reference prequery choose chosen value)) table)] := by
  classical
  let cache := ObservedQueries.cache oracle reference prequery choose chosen value
  let mask := ObservedQueries.mask oracle reference prequery choose chosen
  have equivalent (table : Domain → Value) :
      AdaptiveResidual.Observed construction oracle key reference prequery choose schedule chosen value payload table ↔
        ∀ query, MaskedResidual.Allowed (fun _ : Value => false) cache mask query (table query) := by
    rw [ObservedQueries.observed_iff_masked construction oracle key reference prequery choose schedule distinct chosen value payload accepted witness observed]
    apply forall_congr'
    intro query
    cases stored : cache query <;> simp [MaskedResidual.Allowed, cache, mask, empty, stored]
  let : Nonempty (RejectedSampling.Rejected (fun _ : Value => false)) :=
    ⟨⟨Classical.choice (inferInstance : Nonempty Value), rfl⟩⟩
  let : SampleableType (RejectedSampling.Rejected (fun _ : Value => false)) := SampleableType.ofFintype _
  let : Nonempty (MaskedResidual.Family (fun _ : Value => false) cache mask) :=
    ⟨fun query => ⟨witness query, (equivalent witness).mp observed query⟩⟩
  let familySampler : SampleableType (MaskedResidual.Family (fun _ : Value => false) cache mask) :=
    SampleableType.ofFintype _
  have numerator := prEvent_congr ($ᵗ (Domain → Value))
    (fun table => AdaptiveResidual.Observed construction oracle key reference prequery choose schedule chosen value payload table ∧ event table)
    (fun table => (∀ query, MaskedResidual.Allowed (fun _ : Value => false) cache mask query (table query)) ∧ event table)
    (fun table => and_congr (equivalent table) Iff.rfl)
  have denominator := prEvent_congr ($ᵗ (Domain → Value))
    (fun table => AdaptiveResidual.Observed construction oracle key reference prequery choose schedule chosen value payload table)
    (fun table => ∀ query, MaskedResidual.Allowed (fun _ : Value => false) cache mask query (table query)) equivalent
  rw [numerator, denominator, MaskedResidual.conditional_event (fun _ : Value => false) cache mask familySampler event]
  have maskEmpty : mask = fun _ => false := funext empty
  rw [maskEmpty]
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact (SampleableType.prEvent_uniformSample_prod
    (fun pair : (Domain → Value) × (Domain → RejectedSampling.Rejected (fun _ : Value => false)) =>
      event (completeTable (QueryCache.ofFn cache) pair.1))).symm.trans
    (SampleableType.prEvent_uniformSample_fst
      (β := Domain → RejectedSampling.Rejected (fun _ : Value => false))
      (fun table : Domain → Value => event (completeTable (QueryCache.ofFn cache) table)))

omit [Fintype Domain] [Fintype Value] [SampleableType Value] in
include distinct accepted observed in
theorem empty_mask_of_no_rejections
    (none : ¬ ∃ candidate, construction.search oracle key candidate = none) :
    ∀ query, ObservedQueries.mask oracle reference prequery choose chosen query = false := by
  have allowed := (AdaptiveResidual.observed_iff_allowed construction oracle key reference prequery choose schedule distinct chosen value payload accepted witness).mp observed
  intro query
  apply Bool.eq_false_iff.mpr
  intro masked
  obtain ⟨index, before, atQuery⟩ :
      ∃ index, index < chosen ∧ choose (prequery.run oracle reference) index = query := by
    simpa only [ObservedQueries.mask, ObservedQueries.prefixMask, decide_eq_true_eq] using masked
  exact none ⟨witness query, ((allowed query).2 index atQuery).1 before⟩

include distinct accepted observed in
/-- Every feasible full signing observation obeys the q-times-success
continuation bound, including the always-success/empty-prefix edge case. -/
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
        (completeTable (QueryCache.ofFn (ObservedQueries.cache oracle reference prequery choose chosen value)) table) postquery)] +
      queries * Pr{let candidate ← $ᵗ Value}[(construction.search oracle key candidate).isSome = true] := by
  classical
  by_cases rejected : ∃ candidate, construction.search oracle key candidate = none
  · obtain ⟨candidate, fails⟩ := rejected
    let : Nonempty (RejectedSampling.Rejected (fun value => (construction.search oracle key value).isSome)) :=
      ⟨⟨candidate, by simp [fails]⟩⟩
    let : SampleableType (RejectedSampling.Rejected (fun value => (construction.search oracle key value).isSome)) :=
      SampleableType.ofFintype _
    exact ObservedQueries.continuation_le construction oracle key reference prequery choose schedule distinct chosen value payload accepted witness observed postquery queries bounded event
  · rw [empty_mask_event construction oracle key reference prequery choose schedule distinct chosen value payload accepted witness observed
      (empty_mask_of_no_rejections construction oracle key reference prequery choose schedule distinct chosen value payload accepted witness observed rejected)
      (fun table => event (RejectedQueries.observe oracle table postquery))]
    exact le_add_of_nonneg_right zero_le

include distinct accepted observed in
theorem uniform_le_continuation (postquery : Strategy X V Domain Value After)
    (queries : Nat) (bounded : postquery.Within (fun _ _ => True) queries)
    (event : After × List (Domain × Value) → Prop) :
    Pr{let table ← $ᵗ (Domain → Value)}[
      event (RejectedQueries.observe oracle
        (completeTable (QueryCache.ofFn (ObservedQueries.cache oracle reference prequery choose chosen value)) table) postquery)] ≤
    Pr{let table ← $ᵗ (Domain → Value)}[
      AdaptiveResidual.Observed construction oracle key reference prequery choose schedule chosen value payload table ∧
        event (RejectedQueries.observe oracle table postquery)] /
    Pr{let table ← $ᵗ (Domain → Value)}[
      AdaptiveResidual.Observed construction oracle key reference prequery choose schedule chosen value payload table] +
      queries * Pr{let candidate ← $ᵗ Value}[(construction.search oracle key candidate).isSome = true] := by
  classical
  by_cases rejected : ∃ candidate, construction.search oracle key candidate = none
  · obtain ⟨candidate, fails⟩ := rejected
    let : Nonempty (RejectedSampling.Rejected (fun value => (construction.search oracle key value).isSome)) :=
      ⟨⟨candidate, by simp [fails]⟩⟩
    let : SampleableType (RejectedSampling.Rejected (fun value => (construction.search oracle key value).isSome)) :=
      SampleableType.ofFintype _
    exact ObservedQueries.uniform_le_continuation construction oracle key reference prequery choose schedule distinct chosen value payload accepted witness observed postquery queries bounded event
  · rw [empty_mask_event construction oracle key reference prequery choose schedule distinct chosen value payload accepted witness observed
      (empty_mask_of_no_rejections construction oracle key reference prequery choose schedule distinct chosen value payload accepted witness observed rejected)
      (fun table => event (RejectedQueries.observe oracle table postquery))]
    exact le_add_of_nonneg_right zero_le

end PQSBImprove.Security.ScheduleContinuation
