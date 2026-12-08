/- Collapse the completed prequery cache to one original uniform table.
The whole adaptive pre-observation is retained, and the independently sampled
signing table remains independent. Programming the accepted cell therefore
acts on that same original table; no extra exposure or statistical loss is
introduced. This is a finite ideal-table law, not a physical SHA claim. -/
import PQSBImprove.Security.SigningPatch

namespace PQSBImprove.Security.SigningPatchTable
open OracleComp OracleSpec Introspection.Script
open scoped ENNReal

variable {X V Domain Value Before After Result : Type} [DecidableEq Domain]

theorem completion_eq_keep (oracle : X → V) (pre : Strategy X V Domain Value Before)
    (original fresh : Domain → Value) :
    completeTable (QueryCache.ofFn (AdaptiveResidual.traceCache oracle original pre)) fresh =
      CacheRefresh.keep oracle pre (original, fresh) := by
  funext query
  by_cases queried : query ∈ pre.labels oracle original <;>
    simp only [completeTable, QueryCache.ofFn, AdaptiveResidual.traceCache,
      CacheRefresh.keep, queried, ↓reduceIte, Option.getD_some, Option.getD_none]

variable [Fintype Domain] [SampleableType Value]

/-- The completed table and the original full pre-observation have the same
joint law as one uniform table together with its actual pre-observation. -/
theorem completion_law (oracle : X → V) (pre : Strategy X V Domain Value Before) :
    (fun pair : (Domain → Value) × (Domain → Value) =>
      (CacheRefresh.observed oracle pre pair.1,
        completeTable (QueryCache.ofFn (AdaptiveResidual.traceCache oracle pair.1 pre)) pair.2)) <$>
      ($ᵗ ((Domain → Value) × (Domain → Value))) =ᵈ
    (fun pair : (Domain → Value) × (Domain → Value) =>
      (CacheRefresh.observed oracle pre pair.1, pair.1)) <$>
      ($ᵗ ((Domain → Value) × (Domain → Value))) := by
  have law := (SampleableType.map_uniformSample_evalDistEq_of_bijective
    (CacheRefresh.swapEquiv oracle pre).bijective).map
      (fun pair : (Domain → Value) × (Domain → Value) => (CacheRefresh.observed oracle pre pair.1, pair.1))
  have pointwise : (fun pair : (Domain → Value) × (Domain → Value) =>
      (CacheRefresh.observed oracle pre (CacheRefresh.swapEquiv oracle pre pair).1,
        (CacheRefresh.swapEquiv oracle pre pair).1)) =
      (fun pair : (Domain → Value) × (Domain → Value) =>
        (CacheRefresh.observed oracle pre pair.1,
          completeTable (QueryCache.ofFn (AdaptiveResidual.traceCache oracle pair.1 pre)) pair.2)) := by
    funext pair
    exact Prod.ext (CacheRefresh.keep_observed oracle pre pair) (completion_eq_keep oracle pre pair.1 pair.2).symm
  simpa only [Functor.map_map, Function.comp_def, pointwise] using law

/-- Arbitrary continuations can use both the complete observation and the
completed table. Independence of any separate signing randomness survives. -/
theorem completion_bind (oracle : X → V) (pre : Strategy X V Domain Value Before)
    (next : (Before × List (Domain × Value)) → (Domain → Value) → ProbComp Result) :
    (do let original ← $ᵗ (Domain → Value)
        let fresh ← $ᵗ (Domain → Value)
        next (CacheRefresh.observed oracle pre original)
          (completeTable (QueryCache.ofFn (AdaptiveResidual.traceCache oracle original pre)) fresh)) =ᵈ
      (do let original ← $ᵗ (Domain → Value)
          next (CacheRefresh.observed oracle pre original) original) := by
  have law := (completion_law oracle pre).bind_left (fun result => next result.1 result.2)
  simp only [bind_map_left,
    SampleableType.uniformSample_prod_eq_bind, bind_assoc, pure_bind] at law
  exact law.trans (EvalDistEq.bind_right ($ᵗ (Domain → Value))
    (fun original => EvalDistEq.bind_const ($ᵗ (Domain → Value))
      (next (CacheRefresh.observed oracle pre original) original)))

section Signing
variable {K P N S Payload : Type} {components count : Nat}
    (construction : Construction X V K P N S components Value Payload)

/-- One underlying uniform table answers the actual prephase and the
postphase, with only the accepted address programmed in the latter.
Signing still uses its independently sampled full challenge table. -/
noncomputable def single (oracle : X → V) (key : K) (pre : Strategy X V Domain Value Before)
    (indices : Before → Fin count → Domain)
    (post : Before → SigningPostGame.Outcome count Payload Value → Strategy X V Domain Value After)
    (event : SigningGame.Observation Before After Domain Value Payload count → Prop) : ProbComp Prop := do
  let original ← $ᵗ (Domain → Value)
  let before := CacheRefresh.observed oracle pre original
  let signing ← $ᵗ (Domain → Value)
  let released := SigningPostGame.outcome construction oracle key (indices before.1) signing
  pure (event (before, released, RejectedQueries.observe oracle
    (SigningPatch.patch (indices before.1) original released) (post before.1 released)))

theorem ideal_law (oracle : X → V) (key : K) (pre : Strategy X V Domain Value Before)
    (indices : Before → Fin count → Domain)
    (post : Before → SigningPostGame.Outcome count Payload Value → Strategy X V Domain Value After)
    (event : SigningGame.Observation Before After Domain Value Payload count → Prop) :
    SigningPatch.ideal construction oracle key pre indices post event =ᵈ
      single construction oracle key pre indices post event := by
  unfold SigningPatch.ideal single
  refine (EvalDistEq.bind_bind_swap ($ᵗ (Domain → Value)) ($ᵗ (Domain → Value)) _).trans ?_
  refine (EvalDistEq.bind_right ($ᵗ (Domain → Value)) (fun signing => ?_)).trans
    (EvalDistEq.bind_bind_swap ($ᵗ (Domain → Value)) ($ᵗ (Domain → Value)) _)
  exact completion_bind oracle pre (fun before original =>
    let released := SigningPostGame.outcome construction oracle key (indices before.1) signing
    pure (event (before, released, RejectedQueries.observe oracle
      (SigningPatch.patch (indices before.1) original released) (post before.1 released))))

theorem ideal_event (oracle : X → V) (key : K) (pre : Strategy X V Domain Value Before)
    (indices : Before → Fin count → Domain)
    (post : Before → SigningPostGame.Outcome count Payload Value → Strategy X V Domain Value After)
    (event : SigningGame.Observation Before After Domain Value Payload count → Prop) :
    prEvent (SigningPatch.ideal construction oracle key pre indices post event) =
      prEvent (single construction oracle key pre indices post event) := by
  simpa only [id_map] using (ideal_law construction oracle key pre indices post event).prEvent_eq id

variable [Fintype Value]

theorem actual_le_single (oracle : X → V) (key : K) (pre : Strategy X V Domain Value Before)
    (indices : Before → Fin count → Domain)
    (post : Before → SigningPostGame.Outcome count Payload Value → Strategy X V Domain Value After)
    (preQueries postQueries : Nat) (preBound : pre.Within (fun _ _ => True) preQueries)
    (postBound : ∀ before released, (post before released).Within (fun _ _ => True) postQueries)
    (event : SigningGame.Observation Before After Domain Value Payload count → Prop) :
    Pr{let table ← $ᵗ (Domain → Value)}[SigningGame.actual construction oracle key pre indices post event table] ≤
      prEvent (single construction oracle key pre indices post event) +
        (2 * (preQueries : ℝ≥0∞) + postQueries) *
          Pr{let value ← $ᵗ Value}[(construction.search oracle key value).isSome = true] := by
  rw [← ideal_event construction oracle key pre indices post event]
  exact SigningPatch.actual_le_ideal construction oracle key pre indices post preQueries postQueries preBound postBound event

end Signing

end PQSBImprove.Security.SigningPatchTable
