/- Always overwrite the accepted challenge cell without a second exposure
charge. The post-strategy answers that one cell through a pure cache while
retaining its original full output and query record. In the actual game,
the stored value already equals the literal first-success table value. In
the comparison game, the same compiler overwrites the old precache entry.
All other original precache replies remain unchanged; uncached continuation
cells come from an independent fresh table. This is a finite ideal-table
law with schedule addresses chosen from the prequery return, not a claim
about production component-dependent raw schedule addresses. -/
import PQSBImprove.Security.SigningGame

namespace PQSBImprove.Security.SigningPatch
open OracleComp OracleSpec Introspection.Script SigningPostGame
open scoped ENNReal

variable {X V Domain Value Before After K P N S Payload : Type} {components count : Nat}
  [DecidableEq Domain]

def acceptedCache (indices : Fin count → Domain) : Outcome count Payload Value → Domain → Option Value
  | none => fun _ => none
  | some (index, _, value) => fun query => if query = indices index then some value else none

def patch (indices : Fin count → Domain) (table : Domain → Value)
    (released : Outcome count Payload Value) : Domain → Value :=
  completeTable (QueryCache.ofFn (acceptedCache indices released)) table

theorem patch_none (indices : Fin count → Domain) (table : Domain → Value) :
    patch (Payload := Payload) indices table none = table := rfl

theorem patch_some (indices : Fin count → Domain) (table : Domain → Value)
    (index : Fin count) (payload : Payload) (value : Value) :
    patch indices table (some (index, payload, value)) = Function.update table (indices index) value := by
  funext query
  by_cases selected : query = indices index <;>
    simp [patch, acceptedCache, completeTable, QueryCache.ofFn, selected]

theorem actual_patch (construction : Construction X V K P N S components Value Payload)
    (oracle : X → V) (key : K) (indices : Fin count → Domain) (table : Domain → Value) :
    patch indices table (outcome construction oracle key indices table) = table := by
  cases returned : outcome construction oracle key indices table with
  | none => exact patch_none indices table
  | some released =>
    rcases released with ⟨index, payload, value⟩
    have selected := ((FirstSuccessResidual.rounds_eq_some_iff construction oracle key (fun index => index)
      Function.injective_id (fun index => table (indices index)) index value payload).mp returned).1
    rw [patch_some, ← selected, Function.update_eq_self]

/-- The accepted cell is overwritten after precache completion. Every
other cached or fresh entry keeps its actual value. -/
theorem patch_after (indices : Fin count → Domain) (cache : Domain → Option Value)
    (table : Domain → Value) (released : Outcome count Payload Value) :
    patch indices (completeTable (QueryCache.ofFn (SigningPostGame.after indices cache released)) table) released =
      patch indices (completeTable (QueryCache.ofFn cache) table) released := by
  cases released with
  | none => rfl
  | some released =>
    rcases released with ⟨index, payload, value⟩
    funext query
    by_cases selected : query = indices index <;>
      simp [patch, acceptedCache, SigningPostGame.after, CachedContinuation.afterCache,
        completeTable, QueryCache.ofFn, selected]

def compiledPost (indices : Fin count → Domain)
    (post : Outcome count Payload Value → Strategy X V Domain Value After)
    (released : Outcome count Payload Value) : Strategy X V Domain Value (After × List (Domain × Value)) :=
  CachedContinuation.program (acceptedCache indices released) (post released) []

theorem compiled_budget (indices : Fin count → Domain)
    (post : Outcome count Payload Value → Strategy X V Domain Value After)
    (released : Outcome count Payload Value) (queries : Nat)
    (bounded : (post released).Within (fun _ _ => True) queries) :
    (compiledPost indices post released).Within (fun _ _ => True) queries :=
  CachedContinuation.program_budget _ _ queries bounded []

def liftEvent (event : SigningGame.Observation Before After Domain Value Payload count → Prop) :
    SigningGame.Observation Before (After × List (Domain × Value)) Domain Value Payload count → Prop :=
  fun result => event (result.1, result.2.1, result.2.2.1)

variable (construction : Construction X V K P N S components Value Payload)

theorem actual_event (oracle : X → V) (key : K) (pre : Strategy X V Domain Value Before)
    (indices : Before → Fin count → Domain)
    (post : Before → Outcome count Payload Value → Strategy X V Domain Value After)
    (event : SigningGame.Observation Before After Domain Value Payload count → Prop)
    (table : Domain → Value) :
    SigningGame.actual construction oracle key pre indices
      (fun before => compiledPost (indices before) (post before)) (liftEvent event) table ↔
      SigningGame.actual construction oracle key pre indices post event table := by
  unfold SigningGame.actual liftEvent compiledPost
  dsimp only
  rw [CachedContinuation.program_observation]
  change event (_, _, RejectedQueries.observe oracle
    (patch (indices (pre.run oracle table)) table (outcome construction oracle key (indices (pre.run oracle table)) table)) _) ↔ _
  rw [actual_patch]

variable [Fintype Domain] [Fintype Value] [SampleableType Value]

noncomputable def ideal (oracle : X → V) (key : K) (pre : Strategy X V Domain Value Before)
    (indices : Before → Fin count → Domain)
    (post : Before → Outcome count Payload Value → Strategy X V Domain Value After)
    (event : SigningGame.Observation Before After Domain Value Payload count → Prop) : ProbComp Prop := do
  let original ← $ᵗ (Domain → Value)
  let before := CacheRefresh.observed oracle pre original
  let signing ← $ᵗ (Domain → Value)
  let released := outcome construction oracle key (indices before.1) signing
  let fresh ← $ᵗ (Domain → Value)
  pure (event (before, released, RejectedQueries.observe oracle
    (patch (indices before.1) (completeTable (QueryCache.ofFn (AdaptiveResidual.traceCache oracle original pre)) fresh) released)
    (post before.1 released)))

omit [Fintype Value] in
/-- Exact equality to the transformed comparison experiment, including
the full original post-query record returned by the pure-cache compiler. -/
theorem ideal_eq (oracle : X → V) (key : K) (pre : Strategy X V Domain Value Before)
    (indices : Before → Fin count → Domain)
    (post : Before → Outcome count Payload Value → Strategy X V Domain Value After)
    (event : SigningGame.Observation Before After Domain Value Payload count → Prop) :
    SigningGame.ideal construction oracle key pre indices
      (fun before => compiledPost (indices before) (post before)) (liftEvent event) =
      ideal construction oracle key pre indices post event := by
  simp only [SigningGame.ideal, ideal, ConditionalAveraging.mixture, SigningPostGame.fresh,
    bind_map_left, liftEvent, compiledPost, CachedContinuation.program_observation]
  congr 1
  funext original
  congr 1
  funext signing
  congr 1
  funext fresh
  rw [show completeTable (QueryCache.ofFn (acceptedCache _ _)) _ = patch _ _ _ from rfl, patch_after]

/-- No additional Qpre charge is needed: compiling the accepted-cell
reply changes neither the actual game nor the post-query budget. -/
theorem actual_le_ideal (oracle : X → V) (key : K) (pre : Strategy X V Domain Value Before)
    (indices : Before → Fin count → Domain)
    (post : Before → Outcome count Payload Value → Strategy X V Domain Value After)
    (preQueries postQueries : Nat) (preBound : pre.Within (fun _ _ => True) preQueries)
    (postBound : ∀ before released, (post before released).Within (fun _ _ => True) postQueries)
    (event : SigningGame.Observation Before After Domain Value Payload count → Prop) :
    Pr{let table ← $ᵗ (Domain → Value)}[SigningGame.actual construction oracle key pre indices post event table] ≤
      prEvent (ideal construction oracle key pre indices post event) +
        (2 * (preQueries : ℝ≥0∞) + postQueries) *
          Pr{let value ← $ᵗ Value}[(construction.search oracle key value).isSome = true] := by
  have estimate := SigningGame.actual_le_ideal construction oracle key pre indices
    (fun before => compiledPost (indices before) (post before)) preQueries postQueries preBound
    (fun before released => compiled_budget _ _ _ postQueries (postBound before released)) (liftEvent event)
  rw [prEvent_congr _ _ _ (actual_event construction oracle key pre indices post event),
    ideal_eq construction oracle key pre indices post event] at estimate
  exact estimate

section PublicRate
open TypedHashChain Generator ConstructionRequests SigningWordFibers

theorem source_bound (secrets : ProbComp (Fin 113 → Item)) (level : SourceSimulation.Level)
    (checker : (Fin 113 → Item) → WordBlock → GeneralPayload.Payload → Bool)
    (oracle : UpstreamTable) (key : Key) (pre : Strategy UpstreamInput Item Domain WordBlock Before)
    (indices : Before → Fin count → Domain)
    (post : Before → Outcome count GeneralPayload.Payload WordBlock → Strategy UpstreamInput Item Domain WordBlock After)
    (preQueries postQueries : Nat) (preBound : pre.Within (fun _ _ => True) preQueries)
    (postBound : ∀ before released, (post before released).Within (fun _ _ => True) postQueries)
    (event : SigningGame.Observation Before After Domain WordBlock GeneralPayload.Payload count → Prop) :
    Pr{let table ← $ᵗ (Domain → WordBlock)}[
      SigningGame.actual (SourceSimulation.construction secrets level checker) oracle key pre indices post event table] ≤
      prEvent (ideal (SourceSimulation.construction secrets level checker) oracle key pre indices post event) +
        (2 * (preQueries : ℝ≥0∞) + postQueries) * SigningRate.upperRate (SourceSimulation.lengths level) :=
  (actual_le_ideal _ oracle key pre indices post preQueries postQueries preBound postBound event).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (SigningExposure.source_success_le secrets level checker oracle key) zero_le))

end PublicRate

end PQSBImprove.Security.SigningPatch
