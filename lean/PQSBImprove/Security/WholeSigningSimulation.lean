/- Include the exhaustion branch in the whole-observation signing bound.
When no attempt succeeds the accepted-cell patch is empty, so the indexed
comparison is bounded by its successful event plus the actual no-release
pre/post experiment on one uniform table. The existing exposure error is
paid once for the whole event, not separately for success and exhaustion.
The no-release event remains explicit for the subsequent base-game reduction. -/
import PQSBImprove.Security.IndexedOfferedSimulation

namespace PQSBImprove.Security.WholeSigningSimulation
open OracleComp OracleSpec Introspection.Script
open scoped ENNReal

variable {X V Domain Value Before After K P N S Payload : Type} {components count : Nat}
    [DecidableEq Domain] [Fintype Domain] [Fintype Value] [SampleableType Value]
    (construction : Construction X V K P N S components Value Payload)

def observe (oracle : X → V) (pre : Strategy X V Domain Value Before)
    (indices : Before → Fin count → Domain)
    (post : Before → SigningPostGame.Outcome count Payload Value → Strategy X V Domain Value After)
    (original : Domain → Value) (released : SigningPostGame.Outcome count Payload Value) :
    SigningGame.Observation Before After Domain Value Payload count :=
  let before := CacheRefresh.observed oracle pre original
  (before, released, RejectedQueries.observe oracle
    (SigningPatch.patch (indices before.1) original released) (post before.1 released))

def successful (event : SigningGame.Observation Before After Domain Value Payload count → Prop)
    (observation : SigningGame.Observation Before After Domain Value Payload count) : Prop :=
  observation.2.1.isSome = true ∧ event observation

noncomputable def idle (oracle : X → V) (pre : Strategy X V Domain Value Before)
    (post : Before → SigningPostGame.Outcome count Payload Value → Strategy X V Domain Value After)
    (event : SigningGame.Observation Before After Domain Value Payload count → Prop) : ProbComp Prop := do
  let original ← $ᵗ (Domain → Value)
  let before := CacheRefresh.observed oracle pre original
  pure (event (before, none, RejectedQueries.observe oracle original (post before.1 none)))

omit [Fintype Domain] [Fintype Value] [SampleableType Value] in
theorem observe_none (oracle : X → V) (pre : Strategy X V Domain Value Before)
    (indices : Before → Fin count → Domain)
    (post : Before → SigningPostGame.Outcome count Payload Value → Strategy X V Domain Value After)
    (original : Domain → Value) :
    observe oracle pre indices post original none =
      (CacheRefresh.observed oracle pre original, none,
        RejectedQueries.observe oracle original (post (CacheRefresh.observed oracle pre original).1 none)) := rfl

omit [Fintype Value] in
/-- Exhaustion is bounded by a complete explicit no-release experiment.
It is never assumed to have zero probability or silently conditioned away. -/
theorem indexed_split_bound (oracle : X → V) (key : K) (pre : Strategy X V Domain Value Before)
    (indices : Before → Fin count → Domain)
    (post : Before → SigningPostGame.Outcome count Payload Value → Strategy X V Domain Value After)
    (event : SigningGame.Observation Before After Domain Value Payload count → Prop) :
    prEvent (IndexedSigningDraws.indexed construction oracle key pre indices post event) ≤
      prEvent (IndexedSigningDraws.indexed construction oracle key pre indices post (successful event)) +
        prEvent (idle oracle pre post event) := by
  let joint : ProbComp ((Fin count → Value) × (Domain → Value)) := do
    let draws ← $ᵗ (Fin count → Value)
    let original ← $ᵗ (Domain → Value)
    pure (draws, original)
  let viewed := fun pair : (Fin count → Value) × (Domain → Value) =>
    observe oracle pre indices post pair.2 (IndexedSigningDraws.release construction oracle key pair.1)
  have estimate := prEvent_le_prEvent_add_prEvent_of_imp joint
    (p := fun pair => event (viewed pair))
    (q := fun pair => successful event (viewed pair))
    (r := fun pair => event (observe oracle pre indices post pair.2 none)) (by
      intro pair accepted absent
      cases released : IndexedSigningDraws.release construction oracle key pair.1 with
      | none => exact False.elim (absent (by simpa only [viewed, released] using accepted))
      | some value => exact ⟨by simp only [viewed, observe, released, Option.isSome_some], accepted⟩)
  have discarded := EvalDistEq.bind_const ($ᵗ (Fin count → Value)) (idle oracle pre post event)
  have discardedEvent := discarded.prEvent_eq id
  simp only [id_map, idle, prEvent_norm] at discardedEvent
  simpa only [joint, viewed, observe_none, prEvent_norm, IndexedSigningDraws.indexed,
    observe, SigningPatch.patch_none, idle, discardedEvent] using estimate

section Source
open TypedHashChain Generator SigningWordFibers ConstructionRequests

/-- Every full observation event, including signing exhaustion, obeys one
comparison bound. The public offered term concerns successful releases only;
the no-release term is kept separately for the actual base reduction. -/
theorem source_bound (secrets : ProbComp (Fin 113 → Item)) (level : SourceSimulation.Level)
    (checker : (Fin 113 → Item) → WordBlock → GeneralPayload.Payload → Bool)
    (oracle : UpstreamTable) (key : Key)
    (pre : Strategy UpstreamInput Item Domain WordBlock Before)
    (indices : Before → Fin count → Domain) (injective : ∀ before, Function.Injective (indices before))
    (post : Before → SigningPostGame.Outcome count GeneralPayload.Payload WordBlock →
      Strategy UpstreamInput Item Domain WordBlock After)
    (preQueries postQueries : Nat) (preBound : pre.Within (fun _ _ => True) preQueries)
    (postBound : ∀ before released, (post before released).Within (fun _ _ => True) postQueries)
    (event : IndexedOfferedSimulation.Observation Before After Domain count → Prop) :
    Pr{let table ← $ᵗ (Domain → WordBlock)}[
      SigningGame.actual (SourceSimulation.construction secrets level checker) oracle key pre indices post event table] ≤
      SigningSimulation.factor *
        prEvent (IndexedOfferedSimulation.offered secrets level checker oracle key pre indices post event) +
      prEvent (idle oracle pre post event) +
        (2 * (preQueries : ℝ≥0∞) + postQueries) * SigningRate.upperRate (SourceSimulation.lengths level) := by
  have exposure := IndexedSigningDraws.actual_le_indexed (SourceSimulation.construction secrets level checker)
    oracle key pre indices injective post preQueries postQueries preBound postBound event
  have split := indexed_split_bound (SourceSimulation.construction secrets level checker)
    oracle key pre indices post event
  have released := IndexedOfferedSimulation.indexed_bound secrets level checker oracle key pre indices post event
  exact exposure.trans (add_le_add
    (split.trans (add_le_add released le_rfl))
    (mul_le_mul_of_nonneg_left (SigningExposure.source_success_le secrets level checker oracle key) zero_le))

end Source
end PQSBImprove.Security.WholeSigningSimulation
