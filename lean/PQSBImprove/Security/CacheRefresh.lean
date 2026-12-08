/- Exact adaptive cache refresh by an involution on two full tables.
Swapping the unqueried coordinates preserves the original full prequery
path, transcript and result. Its other output is therefore a fresh table
independent of that observation. This is a finite ideal challenge-table
law at a fixed base oracle; it does not identify physical SHA cells with
independent challenge blocks or expose future signing rejection values. -/
import PQSBImprove.Security.SigningExposure

namespace PQSBImprove.Security.CacheRefresh
open OracleComp OracleSpec Introspection.Script
open scoped ENNReal

variable {X V Domain Value Return : Type} [DecidableEq Domain]

def observed (oracle : X → V) (strategy : Strategy X V Domain Value Return)
    (table : Domain → Value) : Return × List (Domain × Value) :=
  (strategy.run oracle table, AdaptiveResidual.transcript oracle table strategy)

def keep (oracle : X → V) (strategy : Strategy X V Domain Value Return)
    (pair : (Domain → Value) × (Domain → Value)) : Domain → Value :=
  fun query => if query ∈ strategy.labels oracle pair.1 then pair.1 query else pair.2 query

def refresh (oracle : X → V) (strategy : Strategy X V Domain Value Return)
    (pair : (Domain → Value) × (Domain → Value)) : Domain → Value :=
  fun query => if query ∈ strategy.labels oracle pair.1 then pair.2 query else pair.1 query

def swap (oracle : X → V) (strategy : Strategy X V Domain Value Return)
    (pair : (Domain → Value) × (Domain → Value)) : (Domain → Value) × (Domain → Value) :=
  (keep oracle strategy pair, refresh oracle strategy pair)

theorem keep_path (oracle : X → V) (strategy : Strategy X V Domain Value Return)
    (pair : (Domain → Value) × (Domain → Value)) :
    strategy.run oracle (keep oracle strategy pair) = strategy.run oracle pair.1 ∧
      strategy.labels oracle (keep oracle strategy pair) = strategy.labels oracle pair.1 :=
  Strategy.run_congr oracle pair.1 (keep oracle strategy pair) strategy
    (fun query member => by simp only [keep, member, ↓reduceIte])

theorem keep_observed (oracle : X → V) (strategy : Strategy X V Domain Value Return)
    (pair : (Domain → Value) × (Domain → Value)) :
    observed oracle strategy (keep oracle strategy pair) = observed oracle strategy pair.1 := by
  apply Prod.ext (keep_path oracle strategy pair).1
  exact (AdaptiveResidual.transcript_eq_iff oracle pair.1 (keep oracle strategy pair) strategy).mpr
    (fun query member => by simp only [keep, member, ↓reduceIte])

theorem swap_involutive (oracle : X → V) (strategy : Strategy X V Domain Value Return) :
    Function.Involutive (swap oracle strategy) := by
  intro pair
  apply Prod.ext <;> funext query
  · change (if query ∈ strategy.labels oracle (keep oracle strategy pair) then
        keep oracle strategy pair query else refresh oracle strategy pair query) = pair.1 query
    rw [(keep_path oracle strategy pair).2]
    by_cases member : query ∈ strategy.labels oracle pair.1 <;>
      simp only [keep, refresh, member, ↓reduceIte]
  · change (if query ∈ strategy.labels oracle (keep oracle strategy pair) then
        refresh oracle strategy pair query else keep oracle strategy pair query) = pair.2 query
    rw [(keep_path oracle strategy pair).2]
    by_cases member : query ∈ strategy.labels oracle pair.1 <;>
      simp only [keep, refresh, member, ↓reduceIte]

def swapEquiv (oracle : X → V) (strategy : Strategy X V Domain Value Return) :
    ((Domain → Value) × (Domain → Value)) ≃ ((Domain → Value) × (Domain → Value)) where
  toFun := swap oracle strategy
  invFun := swap oracle strategy
  left_inv := swap_involutive oracle strategy
  right_inv := swap_involutive oracle strategy

variable [Fintype Domain] [SampleableType Value]

/-- The complete original prequery observation is independent of the
refreshed challenge table. The pair sampler is exactly two independent
uniform full tables, and adaptive repeats remain in the observation. -/
theorem refresh_law (oracle : X → V) (strategy : Strategy X V Domain Value Return) :
    (fun pair : (Domain → Value) × (Domain → Value) =>
      (observed oracle strategy pair.1, refresh oracle strategy pair)) <$>
        ($ᵗ ((Domain → Value) × (Domain → Value))) =ᵈ
    (fun pair : (Domain → Value) × (Domain → Value) =>
      (observed oracle strategy pair.1, pair.2)) <$>
        ($ᵗ ((Domain → Value) × (Domain → Value))) := by
  have law := (SampleableType.map_uniformSample_evalDistEq_of_bijective
    (swapEquiv oracle strategy).bijective).map
      (fun pair : (Domain → Value) × (Domain → Value) => (observed oracle strategy pair.1, pair.2))
  have pointwise : (fun pair : (Domain → Value) × (Domain → Value) =>
      (observed oracle strategy (swapEquiv oracle strategy pair).1, (swapEquiv oracle strategy pair).2)) =
      (fun pair : (Domain → Value) × (Domain → Value) =>
        (observed oracle strategy pair.1, refresh oracle strategy pair)) := by
    funext pair
    exact Prod.ext (keep_observed oracle strategy pair) rfl
  simpa only [Functor.map_map, Function.comp_def, pointwise] using law

theorem refresh_event (oracle : X → V) (strategy : Strategy X V Domain Value Return)
    (event : (Return × List (Domain × Value)) × (Domain → Value) → Prop) :
    Pr{let pair ← $ᵗ ((Domain → Value) × (Domain → Value))}[
      event (observed oracle strategy pair.1, refresh oracle strategy pair)] =
    Pr{let pair ← $ᵗ ((Domain → Value) × (Domain → Value))}[
      event (observed oracle strategy pair.1, pair.2)] := by
  simpa only [prEvent_map] using (refresh_law oracle strategy).prEvent_eq event

section Signing
variable {K P N S Nonce Payload : Type} {components count : Nat}
  (construction : Construction X V K P N S components Value Payload)

omit [DecidableEq Domain] [Fintype Domain] [SampleableType Value] in
def signingView (oracle : X → V) (key : K) (strategy : Strategy X V Domain Value Return)
    (choose : Return → Fin count → Domain) (schedule : Fin count → Nonce)
    (original table : Domain → Value) :
    (Return × List (Domain × Value)) × Option (Nonce × Payload × Value) :=
  (observed oracle strategy original,
    construction.rounds oracle key (List.ofFn fun index =>
      (schedule index, table (choose (strategy.run oracle original) index))))

theorem refresh_signing_event (oracle : X → V) (key : K) (strategy : Strategy X V Domain Value Return)
    (choose : Return → Fin count → Domain) (schedule : Fin count → Nonce)
    (event : (Return × List (Domain × Value)) × Option (Nonce × Payload × Value) → Prop) :
    Pr{let pair ← $ᵗ ((Domain → Value) × (Domain → Value))}[
      event (signingView construction oracle key strategy choose schedule pair.1 (refresh oracle strategy pair))] =
    Pr{let pair ← $ᵗ ((Domain → Value) × (Domain → Value))}[
      event (signingView construction oracle key strategy choose schedule pair.1 pair.2)] := by
  exact refresh_event oracle strategy (fun result =>
    event (result.1, construction.rounds oracle key (List.ofFn fun index =>
      (schedule index, result.2 (choose result.1.1 index)))))

omit [Fintype Domain] [SampleableType Value] in
theorem signing_safe (oracle : X → V) (key : K) (strategy : Strategy X V Domain Value Return)
    (choose : Return → Fin count → Domain) (schedule : Fin count → Nonce)
    (pair : (Domain → Value) × (Domain → Value))
    (safe : ¬ SigningExposure.ReplacementBad (construction.search oracle key) oracle strategy pair) :
    signingView construction oracle key strategy choose schedule pair.1 (refresh oracle strategy pair) =
      signingView construction oracle key strategy choose schedule pair.1 pair.1 :=
  Prod.ext rfl (SigningExposure.rounds_replace_safe construction oracle key strategy choose schedule pair.1 pair.2 safe)

/-- Original fixed-order signing is close to signing from an independent
fresh table after the exact same prequery observation. Only successful
original or replacement cache entries are charged. The bound is independent
of the number of scheduled attempts and retains complete accepted values. -/
theorem actual_le_fresh (oracle : X → V) (key : K) (strategy : Strategy X V Domain Value Return)
    (choose : Return → Fin count → Domain) (schedule : Fin count → Nonce)
    (queries : Nat) (bounded : strategy.Within (fun _ _ => True) queries)
    (event : (Return × List (Domain × Value)) × Option (Nonce × Payload × Value) → Prop) :
    Pr{let original ← $ᵗ (Domain → Value)}[
      event (signingView construction oracle key strategy choose schedule original original)] ≤
    Pr{let pair ← $ᵗ ((Domain → Value) × (Domain → Value))}[
      event (signingView construction oracle key strategy choose schedule pair.1 pair.2)] +
      2 * queries * Pr{let value ← $ᵗ Value}[(construction.search oracle key value).isSome = true] := by
  have cover (pair : (Domain → Value) × (Domain → Value)) :
      event (signingView construction oracle key strategy choose schedule pair.1 pair.1) →
      event (signingView construction oracle key strategy choose schedule pair.1 (refresh oracle strategy pair)) ∨
        SigningExposure.ReplacementBad (construction.search oracle key) oracle strategy pair := by
    intro occurs
    by_cases bad : SigningExposure.ReplacementBad (construction.search oracle key) oracle strategy pair
    · exact Or.inr bad
    · exact Or.inl ((signing_safe construction oracle key strategy choose schedule pair bad).symm ▸ occurs)
  have estimate := (prEvent_mono ($ᵗ ((Domain → Value) × (Domain → Value))) _ _ cover).trans
    (prEvent_or_le _ _ _)
  rw [SampleableType.prEvent_uniformSample_fst (β := Domain → Value)
      (fun original => event (signingView construction oracle key strategy choose schedule original original)),
    refresh_signing_event construction oracle key strategy choose schedule event] at estimate
  exact estimate.trans (add_le_add le_rfl
    (SigningExposure.replacement_bad_le (construction.search oracle key) oracle strategy queries bounded))

/-- The reverse event bound uses the same coupling and preserves the full
ordered observation and release. It does not condition away cached success. -/
theorem fresh_le_actual (oracle : X → V) (key : K) (strategy : Strategy X V Domain Value Return)
    (choose : Return → Fin count → Domain) (schedule : Fin count → Nonce)
    (queries : Nat) (bounded : strategy.Within (fun _ _ => True) queries)
    (event : (Return × List (Domain × Value)) × Option (Nonce × Payload × Value) → Prop) :
    Pr{let pair ← $ᵗ ((Domain → Value) × (Domain → Value))}[
      event (signingView construction oracle key strategy choose schedule pair.1 pair.2)] ≤
    Pr{let original ← $ᵗ (Domain → Value)}[
      event (signingView construction oracle key strategy choose schedule original original)] +
      2 * queries * Pr{let value ← $ᵗ Value}[(construction.search oracle key value).isSome = true] := by
  have cover (pair : (Domain → Value) × (Domain → Value)) :
      event (signingView construction oracle key strategy choose schedule pair.1 (refresh oracle strategy pair)) →
      event (signingView construction oracle key strategy choose schedule pair.1 pair.1) ∨
        SigningExposure.ReplacementBad (construction.search oracle key) oracle strategy pair := by
    intro occurs
    by_cases bad : SigningExposure.ReplacementBad (construction.search oracle key) oracle strategy pair
    · exact Or.inr bad
    · exact Or.inl (signing_safe construction oracle key strategy choose schedule pair bad ▸ occurs)
  have estimate := (prEvent_mono ($ᵗ ((Domain → Value) × (Domain → Value))) _ _ cover).trans
    (prEvent_or_le _ _ _)
  rw [SampleableType.prEvent_uniformSample_fst (β := Domain → Value)
      (fun original => event (signingView construction oracle key strategy choose schedule original original)),
    refresh_signing_event construction oracle key strategy choose schedule event] at estimate
  exact estimate.trans (add_le_add le_rfl
    (SigningExposure.replacement_bad_le (construction.search oracle key) oracle strategy queries bounded))

end Signing

section PublicRate
open TypedHashChain Generator ConstructionRequests SigningWordFibers

theorem source_actual_le_fresh {Nonce : Type} {count : Nat}
    (secrets : ProbComp (Fin 113 → Item)) (level : SourceSimulation.Level)
    (checker : (Fin 113 → Item) → WordBlock → GeneralPayload.Payload → Bool)
    (oracle : UpstreamTable) (key : Key)
    (strategy : Strategy UpstreamInput Item Domain WordBlock Return)
    (choose : Return → Fin count → Domain) (schedule : Fin count → Nonce)
    (queries : Nat) (bounded : strategy.Within (fun _ _ => True) queries)
    (event : (Return × List (Domain × WordBlock)) × Option (Nonce × GeneralPayload.Payload × WordBlock) → Prop) :
    Pr{let original ← $ᵗ (Domain → WordBlock)}[
      event (signingView (SourceSimulation.construction secrets level checker) oracle key strategy choose schedule original original)] ≤
    Pr{let pair ← $ᵗ ((Domain → WordBlock) × (Domain → WordBlock))}[
      event (signingView (SourceSimulation.construction secrets level checker) oracle key strategy choose schedule pair.1 pair.2)] +
      2 * queries * SigningRate.upperRate (SourceSimulation.lengths level) :=
  (actual_le_fresh _ oracle key strategy choose schedule queries bounded event).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (SigningExposure.source_success_le secrets level checker oracle key) zero_le))

theorem source_fresh_le_actual {Nonce : Type} {count : Nat}
    (secrets : ProbComp (Fin 113 → Item)) (level : SourceSimulation.Level)
    (checker : (Fin 113 → Item) → WordBlock → GeneralPayload.Payload → Bool)
    (oracle : UpstreamTable) (key : Key)
    (strategy : Strategy UpstreamInput Item Domain WordBlock Return)
    (choose : Return → Fin count → Domain) (schedule : Fin count → Nonce)
    (queries : Nat) (bounded : strategy.Within (fun _ _ => True) queries)
    (event : (Return × List (Domain × WordBlock)) × Option (Nonce × GeneralPayload.Payload × WordBlock) → Prop) :
    Pr{let pair ← $ᵗ ((Domain → WordBlock) × (Domain → WordBlock))}[
      event (signingView (SourceSimulation.construction secrets level checker) oracle key strategy choose schedule pair.1 pair.2)] ≤
    Pr{let original ← $ᵗ (Domain → WordBlock)}[
      event (signingView (SourceSimulation.construction secrets level checker) oracle key strategy choose schedule original original)] +
      2 * queries * SigningRate.upperRate (SourceSimulation.lengths level) :=
  (fresh_le_actual _ oracle key strategy choose schedule queries bounded event).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (SigningExposure.source_success_le secrets level checker oracle key) zero_le))

end PublicRate

end PQSBImprove.Security.CacheRefresh
