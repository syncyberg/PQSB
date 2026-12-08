/- Finite dependent-output uniform-table conditioning. This extends the
pinned Introspection.Malleable.Uniform argument to distinct response types,
using VCV's existing dependent-cell resampling theorem. -/
import PQSBImprove.Security.HeterogeneousForgery

namespace PQSBImprove.Security.DependentMix
open OracleComp OracleSpec Introspection.Malleable.CommitReveal
open scoped ENNReal

variable {Domain : Type} {Response : Domain → Type} [Finite Domain] [DecidableEq Domain]
  [∀ query, SampleableType (Response query)] [SampleableType (∀ query, Response query)]

/-- Redrawing one cell preserves every probabilistic continuation, even when
the response type depends on the selected query. -/
theorem resample (query : Domain) (continuation : (∀ query, Response query) → ProbComp Prop) :
    prEvent ($ᵗ (∀ query, Response query) >>= continuation) =
      prEvent ($ᵗ (Response query) >>= fun value => $ᵗ (∀ query, Response query) >>= fun table =>
        continuation (Function.update table query value)) := by
  let : ∀ query, MeasurableSpace (Response query) := fun _ => ⊤
  rw [prEvent_def, prEvent_def]
  exact congrArg (fun measure : MeasureTheory.Measure Prop => measure {True})
    (evalDist_bind_bind_update_dependent (R := Response) query
      ($ᵗ (Response query)) ($ᵗ (∀ query, Response query))
      SampleableType.evalDist_uniformSample SampleableType.evalDist_uniformSample continuation).symm

/-- Answers on the selected input list come from the first table; all other
answers come from the independent second table, at their original types. -/
def mix (selected : List Domain) (fixed fresh : ∀ query, Response query) : ∀ query, Response query :=
  fun query => if query ∈ selected then fixed query else fresh query

omit [Finite Domain] [∀ query, SampleableType (Response query)]
    [SampleableType (∀ query, Response query)] in
theorem mix_cons (query : Domain) (selected : List Domain) (fixed fresh : ∀ query, Response query) :
    mix (query :: selected) fixed fresh = Function.update (mix selected fixed fresh) query (fixed query) := by
  funext input
  by_cases same : input = query
  · subst input
    simp [mix]
  · simp [mix, same]

omit [Finite Domain] [∀ query, SampleableType (Response query)]
    [SampleableType (∀ query, Response query)] in
theorem update_mix_update (query : Domain) (selected : List Domain)
    (fixed fresh : ∀ query, Response query) (value : Response query) :
    Function.update (mix selected (Function.update fixed query value) fresh) query value =
      Function.update (mix selected fixed fresh) query value := by
  funext input
  by_cases same : input = query
  · subst input
    simp
  · simp [mix, same]

/-- A uniform dependent table can be conditioned on any fixed finite input
list by mixing two independent uniform tables. No width equality is required. -/
theorem uniform_mix (selected : List Domain)
    (continuation : (∀ query, Response query) → ProbComp Prop) :
    prEvent ($ᵗ (∀ query, Response query) >>= continuation) =
      prEvent ($ᵗ (∀ query, Response query) >>= fun fixed =>
        $ᵗ (∀ query, Response query) >>= fun fresh => continuation (mix selected fixed fresh)) := by
  induction selected generalizing continuation with
  | nil =>
    have empty : ∀ fixed fresh : ∀ query, Response query, mix [] fixed fresh = fresh := by
      intro fixed fresh
      funext query
      simp [mix]
    simp only [empty]
    exact (OracleComp.prEvent_bind_const _ _).symm
  | cons query selected induction =>
    simp only [mix_cons]
    rw [resample query (fun fixed => $ᵗ (∀ query, Response query) >>= fun fresh =>
      continuation (Function.update (mix selected fixed fresh) query (fixed query)))]
    simp only [Function.update_self, update_mix_update]
    rw [resample query continuation]
    exact prEvent_bind_congr' _ _ _
      (fun value => induction (fun table => continuation (Function.update table query value)))

end PQSBImprove.Security.DependentMix
