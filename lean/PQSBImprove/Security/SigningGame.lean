/- Complete finite-table signing coupling with adaptive prequeries and a
release-dependent post-strategy. The full pre-observation, indexed literal
first-success release and full post-observation are retained. The comparison
game uses an independent signing table, then fresh uncached continuation
cells with the original precache retained. It pays query-count errors,
not the length of the deterministic nonce schedule. Address selection is
a function of the prequery return. Production raw component-dependent
schedule addresses still need their separate oracle-dependency refinement. -/
import PQSBImprove.Security.SigningPostGame
import PQSBImprove.Security.CacheRefreshGame
import VCVio.EvalDist.Monad.Disagreement.Measure

namespace PQSBImprove.Security.SigningGame
open OracleComp OracleSpec Introspection.Script SigningPostGame
open scoped ENNReal

private theorem bind_error {Source : Type} (sample : ProbComp Source)
    (left right : Source → ProbComp Prop) (error : ℝ≥0∞)
    (bounded : ∀ source, prEvent (left source) ≤ prEvent (right source) + error) :
    prEvent (sample >>= left) ≤ prEvent (sample >>= right) + error := by
  have estimate := prEvent_bind_le_sum_add_of_support (ι := Unit) sample left id
    (fun _ => right) error (fun source _ => by simpa only [Fintype.sum_unique, id_eq, id_map] using bounded source)
  simpa only [Fintype.sum_unique, id_eq, id_map] using estimate

variable {X V Domain Value Before After K P N S Payload : Type} {components count : Nat}
  [DecidableEq Domain] [Fintype Domain] [Fintype Value] [SampleableType Value]
  (construction : Construction X V K P N S components Value Payload)

abbrev Observation (Before After Domain Value Payload : Type) (count : Nat) :=
  (Before × List (Domain × Value)) × Outcome count Payload Value × (After × List (Domain × Value))

def actual (oracle : X → V) (key : K) (pre : Strategy X V Domain Value Before)
    (indices : Before → Fin count → Domain)
    (post : Before → Outcome count Payload Value → Strategy X V Domain Value After)
    (event : Observation Before After Domain Value Payload count → Prop) (table : Domain → Value) : Prop :=
  let before := CacheRefresh.observed oracle pre table
  let released := outcome construction oracle key (indices before.1) table
  event (before, released, RejectedQueries.observe oracle table (post before.1 released))

noncomputable def ideal (oracle : X → V) (key : K) (pre : Strategy X V Domain Value Before)
    (indices : Before → Fin count → Domain)
    (post : Before → Outcome count Payload Value → Strategy X V Domain Value After)
    (event : Observation Before After Domain Value Payload count → Prop) : ProbComp Prop := do
  let table ← $ᵗ (Domain → Value)
  let before := CacheRefresh.observed oracle pre table
  ConditionalAveraging.mixture ($ᵗ (Domain → Value))
    (outcome construction oracle key (indices before.1))
    (fresh oracle (indices before.1) (AdaptiveResidual.traceCache oracle table pre) (post before.1)
      (fun result => event (before, result.1, result.2)))

/-- Feasible success and exhaustion fibers are averaged before this final
prequery integration. The event may retain both full challenge transcripts
and the entire release, and the post-strategy may adapt to that release. -/
theorem actual_le_ideal (oracle : X → V) (key : K) (pre : Strategy X V Domain Value Before)
    (indices : Before → Fin count → Domain)
    (post : Before → Outcome count Payload Value → Strategy X V Domain Value After)
    (preQueries postQueries : Nat) (preBound : pre.Within (fun _ _ => True) preQueries)
    (postBound : ∀ before released, (post before released).Within (fun _ _ => True) postQueries)
    (event : Observation Before After Domain Value Payload count → Prop) :
    Pr{let table ← $ᵗ (Domain → Value)}[actual construction oracle key pre indices post event table] ≤
      prEvent (ideal construction oracle key pre indices post event) +
        (2 * (preQueries : ℝ≥0∞) + postQueries) *
          Pr{let value ← $ᵗ Value}[(construction.search oracle key value).isSome = true] := by
  let intermediate := fun table : Domain → Value =>
    let before := CacheRefresh.observed oracle pre table
    (SigningPostGame.actual construction oracle key (indices before.1)
      (AdaptiveResidual.traceCache oracle table pre) (post before.1)
      (fun result => event (before, result.1, result.2))) <$> ($ᵗ (Domain → Value))
  let comparison := fun table : Domain → Value =>
    let before := CacheRefresh.observed oracle pre table
    ConditionalAveraging.mixture ($ᵗ (Domain → Value))
      (outcome construction oracle key (indices before.1))
      (fresh oracle (indices before.1) (AdaptiveResidual.traceCache oracle table pre) (post before.1)
        (fun result => event (before, result.1, result.2)))
  have continuation : prEvent (($ᵗ (Domain → Value)) >>= intermediate) ≤
      prEvent (($ᵗ (Domain → Value)) >>= comparison) +
        postQueries * Pr{let value ← $ᵗ Value}[(construction.search oracle key value).isSome = true] := by
    apply bind_error
    intro table
    have bounds := SigningPostGame.event_bounds construction oracle key
      (indices (pre.run oracle table)) (AdaptiveResidual.traceCache oracle table pre) (post (pre.run oracle table))
      postQueries (postBound _) (fun result => event (CacheRefresh.observed oracle pre table, result.1, result.2))
    simpa only [intermediate, comparison, CacheRefresh.observed, prEvent_map] using bounds.1
  have initial := CacheRefreshGame.actual_le_completed construction oracle key pre indices (fun index => index)
    preQueries preBound (fun result =>
      event (result.1, result.2.2, RejectedQueries.observe oracle result.2.1 (post result.1.1 result.2.2)))
  change Pr{let table ← $ᵗ (Domain → Value)}[actual construction oracle key pre indices post event table] ≤
    Pr{let pair ← $ᵗ ((Domain → Value) × (Domain → Value))}[
      SigningPostGame.actual construction oracle key (indices (pre.run oracle pair.1))
        (AdaptiveResidual.traceCache oracle pair.1 pre) (post (pre.run oracle pair.1))
        (fun result => event (CacheRefresh.observed oracle pre pair.1, result.1, result.2)) pair.2] +
      2 * preQueries * Pr{let value ← $ᵗ Value}[(construction.search oracle key value).isSome = true] at initial
  rw [SampleableType.prEvent_uniformSample_prod] at initial
  have normalized : Pr{let table ← $ᵗ (Domain → Value)}[actual construction oracle key pre indices post event table] ≤
      prEvent (($ᵗ (Domain → Value)) >>= intermediate) +
        2 * preQueries * Pr{let value ← $ᵗ Value}[(construction.search oracle key value).isSome = true] := by
    simpa only [intermediate, CacheRefresh.observed, prEvent_norm] using initial
  have combined := normalized.trans (add_le_add continuation le_rfl)
  change _ ≤ prEvent (($ᵗ (Domain → Value)) >>= comparison) + _
  calc
    _ ≤ (prEvent (($ᵗ (Domain → Value)) >>= comparison) +
        postQueries * Pr{let value ← $ᵗ Value}[(construction.search oracle key value).isSome = true]) +
        2 * preQueries * Pr{let value ← $ᵗ Value}[(construction.search oracle key value).isSome = true] := combined
    _ = _ := by ring

section PublicRate
open TypedHashChain Generator ConstructionRequests SigningWordFibers

theorem source_bound (secrets : ProbComp (Fin 113 → Item)) (level : SourceSimulation.Level)
    (checker : (Fin 113 → Item) → WordBlock → GeneralPayload.Payload → Bool)
    (oracle : UpstreamTable) (key : Key) (pre : Strategy UpstreamInput Item Domain WordBlock Before)
    (indices : Before → Fin count → Domain)
    (post : Before → Outcome count GeneralPayload.Payload WordBlock → Strategy UpstreamInput Item Domain WordBlock After)
    (preQueries postQueries : Nat) (preBound : pre.Within (fun _ _ => True) preQueries)
    (postBound : ∀ before released, (post before released).Within (fun _ _ => True) postQueries)
    (event : Observation Before After Domain WordBlock GeneralPayload.Payload count → Prop) :
    Pr{let table ← $ᵗ (Domain → WordBlock)}[
      actual (SourceSimulation.construction secrets level checker) oracle key pre indices post event table] ≤
      prEvent (ideal (SourceSimulation.construction secrets level checker) oracle key pre indices post event) +
        (2 * (preQueries : ℝ≥0∞) + postQueries) * SigningRate.upperRate (SourceSimulation.lengths level) :=
  (actual_le_ideal _ oracle key pre indices post preQueries postQueries preBound postBound event).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (SigningExposure.source_success_le secrets level checker oracle key) zero_le))

end PublicRate

end PQSBImprove.Security.SigningGame
