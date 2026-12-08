/- A successful independent signing release was already prequeried with
probability at most Qpre times the one-cell success rate. Restricting the
offered experiment to fresh releases therefore has an explicit query charge,
independent of the number of signing attempts. The full observed prelog is
used; freshness is proved probabilistically, not assumed as a protocol fact. -/
import PQSBImprove.Security.WholeSigningSimulation

namespace PQSBImprove.Security.FreshReleasedLabel
open OracleComp OracleSpec Introspection.Script Introspection.Malleable.CommitReveal
open scoped ENNReal

variable {X V Domain Value Before After K P N S Payload : Type} {components count : Nat}
    [DecidableEq Domain] [Fintype Domain] [Fintype Value] [SampleableType Value]
    (construction : Construction X V K P N S components Value Payload)

def Cached (indices : Before → Fin count → Domain)
    (observation : SigningGame.Observation Before After Domain Value Payload count) : Prop :=
  ∃ released, observation.2.1 = some released ∧
    indices observation.1.1 released.1 ∈ observation.1.2.map Prod.fst

omit [DecidableEq Domain] [Fintype Domain] [Fintype Value] [SampleableType Value] in
theorem observed_labels (oracle : X → V) (pre : Strategy X V Domain Value Before)
    (original : Domain → Value) :
    (CacheRefresh.observed oracle pre original).2.map Prod.fst = pre.labels oracle original := by
  simp [CacheRefresh.observed, AdaptiveResidual.transcript, List.map_map, Function.comp_def]

omit [DecidableEq Domain] [Fintype Domain] [Fintype Value] [SampleableType Value] in
theorem cached_success (oracle : X → V) (key : K) (pre : Strategy X V Domain Value Before)
    (indices : Before → Fin count → Domain) (original signing : Domain → Value)
    (after : After × List (Domain × Value))
    (cached : Cached indices (CacheRefresh.observed oracle pre original,
      SigningPostGame.outcome construction oracle key (indices (CacheRefresh.observed oracle pre original).1) signing,
      after)) :
    ∃ query ∈ pre.labels oracle original, (construction.search oracle key (signing query)).isSome = true := by
  obtain ⟨⟨position, payload, value⟩, returned, member⟩ := cached
  rw [observed_labels] at member
  obtain ⟨selected, accepted, _⟩ :=
    (FirstSuccessResidual.rounds_eq_some_iff construction oracle key
      (id : Fin count → Fin count) Function.injective_id
      (fun index => signing (indices (CacheRefresh.observed oracle pre original).1 index))
      position value payload).mp returned
  exact ⟨indices (CacheRefresh.observed oracle pre original).1 position, member,
    by simp only [selected, accepted, Option.isSome_some]⟩

omit [Fintype Value] in
theorem single_cached_le (oracle : X → V) (key : K)
    (pre : Strategy X V Domain Value Before) (indices : Before → Fin count → Domain)
    (post : Before → SigningPostGame.Outcome count Payload Value → Strategy X V Domain Value After)
    (queries : Nat) (bounded : pre.Within (fun _ _ => True) queries) :
    prEvent (SigningPatchTable.single construction oracle key pre indices post (Cached indices)) ≤
      queries * Pr{let value ← $ᵗ Value}[(construction.search oracle key value).isSome = true] := by
  unfold SigningPatchTable.single
  apply prEvent_bind_le
  intro original _
  let after := fun signing : Domain → Value =>
    let before := CacheRefresh.observed oracle pre original
    let released := SigningPostGame.outcome construction oracle key (indices before.1) signing
    RejectedQueries.observe oracle (SigningPatch.patch (indices before.1) original released) (post before.1 released)
  have estimate := (prEvent_mono ($ᵗ (Domain → Value)) _ _ (fun signing cached =>
    cached_success construction oracle key pre indices original signing (after signing) cached)).trans
    (SigningExposure.replacement_success_le (construction.search oracle key) oracle pre original queries bounded)
  simpa only [after, bind_pure_comp] using estimate

theorem indexed_cached_le (oracle : X → V) (key : K)
    (pre : Strategy X V Domain Value Before) (indices : Before → Fin count → Domain)
    (injective : ∀ before, Function.Injective (indices before))
    (post : Before → SigningPostGame.Outcome count Payload Value → Strategy X V Domain Value After)
    (queries : Nat) (bounded : pre.Within (fun _ _ => True) queries) :
    prEvent (IndexedSigningDraws.indexed construction oracle key pre indices post (Cached indices)) ≤
      queries * Pr{let value ← $ᵗ Value}[(construction.search oracle key value).isSome = true] := by
  have law := (IndexedSigningDraws.single_law construction oracle key pre indices injective post (Cached indices)).prEvent_eq id
  simp only [id_map] at law
  rw [← law]
  exact single_cached_le construction oracle key pre indices post queries bounded

omit [Fintype Value] in
theorem indexed_filter (oracle : X → V) (key : K)
    (pre : Strategy X V Domain Value Before) (indices : Before → Fin count → Domain)
    (post : Before → SigningPostGame.Outcome count Payload Value → Strategy X V Domain Value After)
    (event : SigningGame.Observation Before After Domain Value Payload count → Prop) :
    prEvent (IndexedSigningDraws.indexed construction oracle key pre indices post (WholeSigningSimulation.successful event)) ≤
      prEvent (IndexedSigningDraws.indexed construction oracle key pre indices post
        (WholeSigningSimulation.successful (fun observation => ¬ Cached indices observation ∧ event observation))) +
      prEvent (IndexedSigningDraws.indexed construction oracle key pre indices post (Cached indices)) := by
  let joint := do
    let draws ← $ᵗ (Fin count → Value)
    let original ← $ᵗ (Domain → Value)
    pure (draws, original)
  let view := fun pair : (Fin count → Value) × (Domain → Value) =>
    WholeSigningSimulation.observe oracle pre indices post pair.2
      (IndexedSigningDraws.release construction oracle key pair.1)
  have split := prEvent_le_prEvent_add_prEvent_of_imp joint
    (p := fun pair => WholeSigningSimulation.successful event (view pair))
    (q := fun pair => WholeSigningSimulation.successful
      (fun observation => ¬ Cached indices observation ∧ event observation) (view pair))
    (r := fun pair => Cached indices (view pair))
    (fun _ accepted safe => ⟨accepted.1, safe, accepted.2⟩)
  simpa only [joint, view, WholeSigningSimulation.observe, IndexedSigningDraws.indexed, prEvent_norm] using split

section Source
open TypedHashChain Generator SigningWordFibers ConstructionRequests

/-- One extra prequery exposure term makes freshness explicit in the
successful offered event. Signing exhaustion retains the same idle term.
The same original whole-event comparison is used, with no conditioning. -/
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
      SigningSimulation.factor * prEvent (IndexedOfferedSimulation.offered secrets level checker oracle key pre indices post
        (fun observation => ¬ Cached indices observation ∧ event observation)) +
      prEvent (WholeSigningSimulation.idle oracle pre post event) +
        (3 * (preQueries : ℝ≥0∞) + postQueries) * SigningRate.upperRate (SourceSimulation.lengths level) := by
  let source := SourceSimulation.construction secrets level checker
  have exposure := IndexedSigningDraws.actual_le_indexed source oracle key pre indices injective post
    preQueries postQueries preBound postBound event
  have split := WholeSigningSimulation.indexed_split_bound source oracle key pre indices post event
  have filtered := indexed_filter source oracle key pre indices post event
  have cached := indexed_cached_le source oracle key pre indices injective post preQueries preBound
  have offered := IndexedOfferedSimulation.indexed_bound secrets level checker oracle key pre indices post
    (fun observation => ¬ Cached indices observation ∧ event observation)
  have rate := SigningExposure.source_success_le secrets level checker oracle key
  have estimate := exposure.trans (add_le_add
    (split.trans (add_le_add (filtered.trans (add_le_add offered
      (cached.trans (mul_le_mul_of_nonneg_left rate zero_le)))) le_rfl))
    (mul_le_mul_of_nonneg_left rate zero_le))
  convert estimate using 1; ring

end Source
end PQSBImprove.Security.FreshReleasedLabel
