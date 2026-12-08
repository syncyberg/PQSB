/- Exact uniform completion of a fixed cache and a rejected-cell mask.
A finite bijection separates the retained table from all discarded draws.
The resulting law keeps cached values fixed and samples only masked,
uncached cells from the rejection fiber; every other cell remains uniform.
This is a full-table identity used to connect actual first-success
conditioning to a query-limited continuation coupling. -/
import PQSBImprove.Security.RejectedQueries

namespace PQSBImprove.Security.MaskedResidual
open OracleComp OracleSpec Introspection.Script
open scoped ENNReal

variable {Domain Value : Type}

def Allowed (accepted : Value → Bool) (cache : Domain → Option Value)
    (mask : Domain → Bool) (query : Domain) (value : Value) : Prop :=
  match cache query with
  | some stored => value = stored
  | none => mask query = true → accepted value = false

abbrev Family (accepted : Value → Bool) (cache : Domain → Option Value)
    (mask : Domain → Bool) := (query : Domain) → {value : Value // Allowed accepted cache mask query value}

def Discarded (accepted : Value → Bool) (stored : Option Value) (masked : Bool) : Type :=
  match stored with
  | some _ => Value × RejectedSampling.Rejected accepted
  | none => if masked then Value else RejectedSampling.Rejected accepted

noncomputable def cellEquiv (accepted : Value → Bool) (stored : Option Value) (masked : Bool) :
    (Value × RejectedSampling.Rejected accepted) ≃
      {value : Value // match stored with
        | some saved => value = saved
        | none => masked = true → accepted value = false} × Discarded accepted stored masked := by
  cases stored with
  | some saved =>
    exact { toFun := fun pair => (⟨saved, rfl⟩, pair)
            invFun := fun pair => pair.2
            left_inv := fun _ => rfl
            right_inv := fun pair => by rcases pair with ⟨⟨value, rfl⟩, pair⟩; rfl }
  | none =>
    cases masked with
    | false =>
      exact { toFun := fun pair => (⟨pair.1, by simp⟩, pair.2)
              invFun := fun pair => (pair.1.val, pair.2)
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
    | true =>
      exact { toFun := fun pair => (⟨pair.2.val, fun _ => pair.2.property⟩, pair.1)
              invFun := fun pair => (pair.2, ⟨pair.1.val, pair.1.property rfl⟩)
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }

noncomputable def tableEquiv (accepted : Value → Bool) (cache : Domain → Option Value)
    (mask : Domain → Bool) :
    ((Domain → Value) × (Domain → RejectedSampling.Rejected accepted)) ≃
      Family accepted cache mask × ((query : Domain) → Discarded accepted (cache query) (mask query)) :=
  (Equiv.arrowProdEquivProdArrow Domain (fun _ => Value) (fun _ => RejectedSampling.Rejected accepted)).symm |>.trans
    ((Equiv.piCongrRight fun query => cellEquiv accepted (cache query) (mask query)).trans
      (Equiv.arrowProdEquivProdArrow Domain
        (fun query => {value : Value // Allowed accepted cache mask query value})
        (fun query => Discarded accepted (cache query) (mask query))))

theorem cellEquiv_value (accepted : Value → Bool) (stored : Option Value) (masked : Bool)
    (pair : Value × RejectedSampling.Rejected accepted) :
    (cellEquiv accepted stored masked pair).1.val =
      stored.getD (if masked then pair.2.val else pair.1) := by
  cases stored <;> cases masked <;> rfl

theorem tableEquiv_value (accepted : Value → Bool) (cache : Domain → Option Value)
    (mask : Domain → Bool) (pair : (Domain → Value) × (Domain → RejectedSampling.Rejected accepted))
    (query : Domain) :
    ((tableEquiv accepted cache mask pair).1 query).val =
      completeTable (QueryCache.ofFn cache) (fun index => if mask index then (pair.2 index).val else pair.1 index) query := by
  exact cellEquiv_value accepted (cache query) (mask query) (pair.1 query, pair.2 query)

section Probability
variable [Fintype Domain] [Fintype Value] [SampleableType Value]
  (accepted : Value → Bool) [SampleableType (RejectedSampling.Rejected accepted)]

/-- The extra variables in the bijection have finite, inhabited types;
they are discarded only after establishing the joint uniform law. -/
@[instance_reducible] noncomputable def discardedSampler (cache : Domain → Option Value) (mask : Domain → Bool) :
    SampleableType ((query : Domain) → Discarded accepted (cache query) (mask query)) := by
  classical
  letI : ∀ query, Fintype (Discarded accepted (cache query) (mask query)) := fun query => by
    unfold Discarded
    split <;> first | infer_instance | (split <;> infer_instance)
  letI : Nonempty ((query : Domain) → Discarded accepted (cache query) (mask query)) :=
    ⟨(tableEquiv accepted cache mask ((fun _ => Classical.choice inferInstance),
      (fun _ => Classical.choice inferInstance))).2⟩
  exact SampleableType.ofFintype _

/-- This all-event identity is derived by a bijection, rather than an
assumption about the distribution after rejection or cache disclosure. -/
theorem family_event (cache : Domain → Option Value) (mask : Domain → Bool)
    (sampler : SampleableType (Family accepted cache mask)) (event : (Domain → Value) → Prop) :
    Pr{let family ← @uniformSample _ sampler}[event (fun query => (family query).val)] =
      Pr{let original ← $ᵗ (Domain → Value); let replacement ← $ᵗ (Domain → RejectedSampling.Rejected accepted)}[
        event (completeTable (QueryCache.ofFn cache) (fun query => if mask query then (replacement query).val else original query))] := by
  let := sampler
  let := discardedSampler accepted cache mask
  have law := SampleableType.prEvent_uniformSample_comp_of_bijective
    (tableEquiv accepted cache mask).bijective
    (fun pair => event (fun query => (pair.1 query).val))
  have projected := SampleableType.prEvent_uniformSample_fst
    (β := (query : Domain) → Discarded accepted (cache query) (mask query))
    (fun family : Family accepted cache mask => event (fun query => (family query).val))
  rw [projected] at law
  rw [← law, SampleableType.prEvent_uniformSample_prod]
  apply prEvent_bind_congr_of_forall
  intro original
  apply prEvent_congr
  intro replacement
  have same := funext (tableEquiv_value accepted cache mask (original, replacement))
  exact iff_of_eq (congrArg event same)

/-- Conditioning the original uniform table on the exact cache and mask
constraints has the explicitly constructed cached masked-product law. -/
theorem conditional_event (cache : Domain → Option Value) (mask : Domain → Bool)
    (sampler : SampleableType (Family accepted cache mask)) (event : (Domain → Value) → Prop) :
    Pr{let table ← $ᵗ (Domain → Value)}[(∀ query, Allowed accepted cache mask query (table query)) ∧ event table] /
      Pr{let table ← $ᵗ (Domain → Value)}[∀ query, Allowed accepted cache mask query (table query)] =
      Pr{let original ← $ᵗ (Domain → Value); let replacement ← $ᵗ (Domain → RejectedSampling.Rejected accepted)}[
        event (completeTable (QueryCache.ofFn cache)
          (fun query => if mask query then (replacement query).val else original query))] :=
  (FirstSuccessResidual.conditional_product (Allowed accepted cache mask)
    (inferInstance : SampleableType (Domain → Value)) sampler event).trans
      (family_event accepted cache mask sampler event)

end Probability
end PQSBImprove.Security.MaskedResidual
