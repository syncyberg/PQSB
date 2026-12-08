/- Restrict the independent signing table along the actual injective schedule.
The schedule may depend on the complete prequery result. Position-indexed
draws nevertheless remain independent of the original pre/post table, since
restriction is justified separately at each original table before averaging.
The entire first-success outcome is retained, including exhaustion, index,
payload and challenge. No conditioning argument about the original table is
used, and no attempt-count exposure charge is introduced. -/
import PQSBImprove.Security.SigningPatchTable
import VCVio.EvalDist.Monad.UniformTable

namespace PQSBImprove.Security.IndexedSigningDraws
open OracleComp OracleSpec Introspection.Script
open scoped ENNReal

variable {X V Domain Value Before After Result K P N S Payload : Type}
    {components count : Nat} [DecidableEq Domain] [Fintype Domain]
    [Fintype Value] [SampleableType Value]

omit [DecidableEq Domain] in
/-- The law holds for the executable sampler instances actually used on the
two function spaces; only their uniform measures are identified. -/
theorem restriction (indices : Fin count → Domain)
    (injective : Function.Injective indices) :
    (fun table : Domain → Value => table ∘ indices) <$> ($ᵗ (Domain → Value)) =ᵈ
      ($ᵗ (Fin count → Value)) := by
  let : MeasurableSpace Value := ⊤
  exact EvalDistEq.of_evalDist_eq
    (evalDist_map_table_comp_injective ($ᵗ (Fin count → Value)) ($ᵗ (Domain → Value))
      SampleableType.evalDist_uniformSample SampleableType.evalDist_uniformSample injective)

variable (construction : Construction X V K P N S components Value Payload)

def release (oracle : X → V) (key : K) (draws : Fin count → Value) :
    SigningPostGame.Outcome count Payload Value :=
  SigningPostGame.outcome construction oracle key id draws

omit [DecidableEq Domain] [Fintype Domain] [Fintype Value] [SampleableType Value] in
theorem outcome_eq (oracle : X → V) (key : K) (indices : Fin count → Domain)
    (table : Domain → Value) :
    SigningPostGame.outcome construction oracle key indices table =
      release construction oracle key (table ∘ indices) := rfl

omit [DecidableEq Domain] in
/-- Arbitrary original-table-dependent address schedules are permitted.
Fresh signing draws move before the original table without fixing or
conditioning its adaptive prequery observation. -/
theorem adaptive_bind (oracle : X → V) (key : K)
    (indices : (Domain → Value) → Fin count → Domain)
    (injective : ∀ original, Function.Injective (indices original))
    (next : (Domain → Value) → SigningPostGame.Outcome count Payload Value → ProbComp Result) :
    (do let original ← $ᵗ (Domain → Value)
        let signing ← $ᵗ (Domain → Value)
        next original (SigningPostGame.outcome construction oracle key (indices original) signing)) =ᵈ
      (do let draws ← $ᵗ (Fin count → Value)
          let original ← $ᵗ (Domain → Value)
          next original (release construction oracle key draws)) := by
  refine (EvalDistEq.bind_right ($ᵗ (Domain → Value)) (fun original => ?_)).trans
    (EvalDistEq.bind_bind_swap ($ᵗ (Domain → Value)) ($ᵗ (Fin count → Value)) _)
  have law := (restriction (Value := Value) (indices original) (injective original)).bind_left
    (fun draws => next original (release construction oracle key draws))
  simpa only [bind_map_left, outcome_eq] using law

/-- After the independent indexed draw, the released position, payload and
word are fixed while the original table is still sampled uniformly. The
physical released address can still depend on its actual pre-observation. -/
noncomputable def indexed (oracle : X → V) (key : K)
    (pre : Strategy X V Domain Value Before) (indices : Before → Fin count → Domain)
    (post : Before → SigningPostGame.Outcome count Payload Value → Strategy X V Domain Value After)
    (event : SigningGame.Observation Before After Domain Value Payload count → Prop) : ProbComp Prop := do
  let draws ← $ᵗ (Fin count → Value)
  let released := release construction oracle key draws
  let original ← $ᵗ (Domain → Value)
  let before := CacheRefresh.observed oracle pre original
  pure (event (before, released, RejectedQueries.observe oracle
    (SigningPatch.patch (indices before.1) original released) (post before.1 released)))

theorem single_law (oracle : X → V) (key : K)
    (pre : Strategy X V Domain Value Before) (indices : Before → Fin count → Domain)
    (injective : ∀ before, Function.Injective (indices before))
    (post : Before → SigningPostGame.Outcome count Payload Value → Strategy X V Domain Value After)
    (event : SigningGame.Observation Before After Domain Value Payload count → Prop) :
    SigningPatchTable.single construction oracle key pre indices post event =ᵈ
      indexed construction oracle key pre indices post event :=
  adaptive_bind construction oracle key
    (fun original => indices (CacheRefresh.observed oracle pre original).1)
    (fun _ => injective _) (fun original released =>
      let before := CacheRefresh.observed oracle pre original
      pure (event (before, released, RejectedQueries.observe oracle
        (SigningPatch.patch (indices before.1) original released) (post before.1 released))))

theorem ideal_law (oracle : X → V) (key : K)
    (pre : Strategy X V Domain Value Before) (indices : Before → Fin count → Domain)
    (injective : ∀ before, Function.Injective (indices before))
    (post : Before → SigningPostGame.Outcome count Payload Value → Strategy X V Domain Value After)
    (event : SigningGame.Observation Before After Domain Value Payload count → Prop) :
    SigningPatch.ideal construction oracle key pre indices post event =ᵈ
      indexed construction oracle key pre indices post event :=
  (SigningPatchTable.ideal_law construction oracle key pre indices post event).trans
    (single_law construction oracle key pre indices injective post event)

theorem actual_le_indexed (oracle : X → V) (key : K)
    (pre : Strategy X V Domain Value Before) (indices : Before → Fin count → Domain)
    (injective : ∀ before, Function.Injective (indices before))
    (post : Before → SigningPostGame.Outcome count Payload Value → Strategy X V Domain Value After)
    (preQueries postQueries : Nat) (preBound : pre.Within (fun _ _ => True) preQueries)
    (postBound : ∀ before released, (post before released).Within (fun _ _ => True) postQueries)
    (event : SigningGame.Observation Before After Domain Value Payload count → Prop) :
    Pr{let table ← $ᵗ (Domain → Value)}[SigningGame.actual construction oracle key pre indices post event table] ≤
      prEvent (indexed construction oracle key pre indices post event) +
        (2 * (preQueries : ℝ≥0∞) + postQueries) *
          Pr{let value ← $ᵗ Value}[(construction.search oracle key value).isSome = true] := by
  have law := (single_law construction oracle key pre indices injective post event).prEvent_eq id
  simp only [id_map] at law
  rw [← law]
  exact SigningPatchTable.actual_le_single construction oracle key pre indices post
    preQueries postQueries preBound postBound event

end PQSBImprove.Security.IndexedSigningDraws
