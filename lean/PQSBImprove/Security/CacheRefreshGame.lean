/- Adaptive cache refresh retaining the entire original post-signing table.
The transformed pretable and signing table are independent, but the post
table is the original precache completed from the signing table. Therefore
this law preserves arbitrary subsequent deterministic execution, including
its full output and query record; refreshing that continuation still needs
the separate query-count bounds and supported-outcome averaging. -/
import PQSBImprove.Security.CacheRefresh

namespace PQSBImprove.Security.CacheRefreshGame
open OracleComp OracleSpec Introspection.Script
open scoped ENNReal

variable {X V Domain Value Return : Type} [DecidableEq Domain]

theorem keep_cache (oracle : X → V) (strategy : Strategy X V Domain Value Return)
    (pair : (Domain → Value) × (Domain → Value)) :
    AdaptiveResidual.traceCache oracle (CacheRefresh.keep oracle strategy pair) strategy =
      AdaptiveResidual.traceCache oracle pair.1 strategy := by
  funext query
  simp only [AdaptiveResidual.traceCache, (CacheRefresh.keep_path oracle strategy pair).2]
  by_cases member : query ∈ strategy.labels oracle pair.1 <;>
    simp only [CacheRefresh.keep, member, ↓reduceIte]

theorem reconstruct (oracle : X → V) (strategy : Strategy X V Domain Value Return)
    (pair : (Domain → Value) × (Domain → Value)) :
    completeTable (QueryCache.ofFn (AdaptiveResidual.traceCache oracle
      (CacheRefresh.keep oracle strategy pair) strategy)) (CacheRefresh.refresh oracle strategy pair) = pair.1 := by
  rw [keep_cache]
  funext query
  change (AdaptiveResidual.traceCache oracle pair.1 strategy query).getD
    (CacheRefresh.refresh oracle strategy pair query) = pair.1 query
  by_cases member : query ∈ strategy.labels oracle pair.1 <;>
    simp only [AdaptiveResidual.traceCache, CacheRefresh.refresh, member, ↓reduceIte,
      Option.getD_some, Option.getD_none]

variable [Fintype Domain] [SampleableType Value]

/-- The old post-query table is retained exactly, not identified with an
independent fresh table. Its correlation with the independent signing
table is the explicit completion of the actual original prequery cache. -/
theorem retained_law (oracle : X → V) (strategy : Strategy X V Domain Value Return) :
    (fun pair : (Domain → Value) × (Domain → Value) =>
      (CacheRefresh.observed oracle strategy pair.1, pair.1, CacheRefresh.refresh oracle strategy pair)) <$>
        ($ᵗ ((Domain → Value) × (Domain → Value))) =ᵈ
    (fun pair : (Domain → Value) × (Domain → Value) =>
      (CacheRefresh.observed oracle strategy pair.1,
        completeTable (QueryCache.ofFn (AdaptiveResidual.traceCache oracle pair.1 strategy)) pair.2, pair.2)) <$>
        ($ᵗ ((Domain → Value) × (Domain → Value))) := by
  let result := fun pair : (Domain → Value) × (Domain → Value) =>
    (CacheRefresh.observed oracle strategy pair.1,
      completeTable (QueryCache.ofFn (AdaptiveResidual.traceCache oracle pair.1 strategy)) pair.2, pair.2)
  have law := (SampleableType.map_uniformSample_evalDistEq_of_bijective
    (CacheRefresh.swapEquiv oracle strategy).bijective).map result
  have pointwise : (fun pair => result (CacheRefresh.swapEquiv oracle strategy pair)) =
      (fun pair : (Domain → Value) × (Domain → Value) =>
        (CacheRefresh.observed oracle strategy pair.1, pair.1, CacheRefresh.refresh oracle strategy pair)) := by
    funext pair
    exact Prod.ext (CacheRefresh.keep_observed oracle strategy pair)
      (Prod.ext (reconstruct oracle strategy pair) rfl)
  simpa only [Functor.map_map, Function.comp_def, pointwise] using law

theorem retained_event (oracle : X → V) (strategy : Strategy X V Domain Value Return)
    (event : (Return × List (Domain × Value)) × (Domain → Value) × (Domain → Value) → Prop) :
    Pr{let pair ← $ᵗ ((Domain → Value) × (Domain → Value))}[
      event (CacheRefresh.observed oracle strategy pair.1, pair.1, CacheRefresh.refresh oracle strategy pair)] =
    Pr{let pair ← $ᵗ ((Domain → Value) × (Domain → Value))}[
      event (CacheRefresh.observed oracle strategy pair.1,
        completeTable (QueryCache.ofFn (AdaptiveResidual.traceCache oracle pair.1 strategy)) pair.2, pair.2)] := by
  simpa only [prEvent_map] using (retained_law oracle strategy).prEvent_eq event

section Signing
variable {K P N S Nonce Payload : Type} {components count : Nat}
  (construction : Construction X V K P N S components Value Payload)

omit [DecidableEq Domain] [Fintype Domain] [SampleableType Value] in
def release (oracle : X → V) (key : K) (choose : Return → Fin count → Domain)
    (schedule : Fin count → Nonce) (result : Return) (table : Domain → Value) : Option (Nonce × Payload × Value) :=
  construction.rounds oracle key (List.ofFn fun index => (schedule index, table (choose result index)))

/-- The same complete post table may be used by any event, including the
full transcript of an adaptive post-strategy. The source search is replaced
by an independent signing table, with only successful cache cells charged.
The remaining post-table correlation is stated explicitly in the result. -/
theorem actual_le_completed (oracle : X → V) (key : K) (strategy : Strategy X V Domain Value Return)
    (choose : Return → Fin count → Domain) (schedule : Fin count → Nonce)
    (queries : Nat) (bounded : strategy.Within (fun _ _ => True) queries)
    (event : (Return × List (Domain × Value)) × (Domain → Value) × Option (Nonce × Payload × Value) → Prop) :
    Pr{let original ← $ᵗ (Domain → Value)}[
      event (CacheRefresh.observed oracle strategy original, original,
        release construction oracle key choose schedule (strategy.run oracle original) original)] ≤
    Pr{let pair ← $ᵗ ((Domain → Value) × (Domain → Value))}[
      event (CacheRefresh.observed oracle strategy pair.1,
        completeTable (QueryCache.ofFn (AdaptiveResidual.traceCache oracle pair.1 strategy)) pair.2,
        release construction oracle key choose schedule (strategy.run oracle pair.1) pair.2)] +
      2 * queries * Pr{let value ← $ᵗ Value}[(construction.search oracle key value).isSome = true] := by
  have cover (pair : (Domain → Value) × (Domain → Value)) :
      event (CacheRefresh.observed oracle strategy pair.1, pair.1,
        release construction oracle key choose schedule (strategy.run oracle pair.1) pair.1) →
      event (CacheRefresh.observed oracle strategy pair.1, pair.1,
        release construction oracle key choose schedule (strategy.run oracle pair.1) (CacheRefresh.refresh oracle strategy pair)) ∨
        SigningExposure.ReplacementBad (construction.search oracle key) oracle strategy pair := by
    intro occurs
    by_cases bad : SigningExposure.ReplacementBad (construction.search oracle key) oracle strategy pair
    · exact Or.inr bad
    · apply Or.inl
      have same := SigningExposure.rounds_replace_safe construction oracle key strategy choose schedule pair.1 pair.2 bad
      change release construction oracle key choose schedule (strategy.run oracle pair.1)
        (CacheRefresh.refresh oracle strategy pair) =
        release construction oracle key choose schedule (strategy.run oracle pair.1) pair.1 at same
      rw [same]
      exact occurs
  have estimate := (prEvent_mono ($ᵗ ((Domain → Value) × (Domain → Value))) _ _ cover).trans
    (prEvent_or_le _ _ _)
  have law := retained_event oracle strategy (fun result =>
    event (result.1, result.2.1, release construction oracle key choose schedule result.1.1 result.2.2))
  change Pr{let pair ← $ᵗ ((Domain → Value) × (Domain → Value))}[
      event (CacheRefresh.observed oracle strategy pair.1, pair.1,
        release construction oracle key choose schedule (strategy.run oracle pair.1) (CacheRefresh.refresh oracle strategy pair))] =
    Pr{let pair ← $ᵗ ((Domain → Value) × (Domain → Value))}[
      event (CacheRefresh.observed oracle strategy pair.1,
        completeTable (QueryCache.ofFn (AdaptiveResidual.traceCache oracle pair.1 strategy)) pair.2,
        release construction oracle key choose schedule (strategy.run oracle pair.1) pair.2)] at law
  rw [SampleableType.prEvent_uniformSample_fst (β := Domain → Value)
    (fun original => event (CacheRefresh.observed oracle strategy original, original,
      release construction oracle key choose schedule (strategy.run oracle original) original)), law] at estimate
  exact estimate.trans (add_le_add le_rfl
    (SigningExposure.replacement_bad_le (construction.search oracle key) oracle strategy queries bounded))

end Signing

end PQSBImprove.Security.CacheRefreshGame
