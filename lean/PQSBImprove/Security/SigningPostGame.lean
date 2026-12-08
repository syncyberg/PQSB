/- Average the successful and exhausted continuation laws over the actual
fixed-schedule first-success result. The indexed release retains its whole
payload and challenge, and relabels exactly to the original nonce schedule.
The post-strategy may depend on that entire release. Original cached replies
retain precedence; accepted-cell compatibility is not silently assumed. -/
import PQSBImprove.Security.SigningPostRate
import PQSBImprove.Security.ConditionalAveraging

namespace PQSBImprove.Security.SigningPostGame
open OracleComp OracleSpec Introspection.Script
open scoped ENNReal

variable {X V Domain Value Return K P N S Payload : Type} {components count : Nat}
  (construction : Construction X V K P N S components Value Payload)

abbrev Outcome (count : Nat) (Payload Value : Type) := Option (Fin count × Payload × Value)

def outcome (oracle : X → V) (key : K) (indices : Fin count → Domain)
    (table : Domain → Value) : Outcome count Payload Value :=
  construction.rounds oracle key (List.ofFn fun index => (index, table (indices index)))

theorem rounds_map_nonce {Nonce Other : Type} (oracle : X → V) (key : K)
    (rename : Nonce → Other) (attempts : List (Nonce × Value)) :
    (construction.rounds oracle key attempts).map (fun result => (rename result.1, result.2)) =
      construction.rounds oracle key (attempts.map fun attempt => (rename attempt.1, attempt.2)) := by
  induction attempts with
  | nil => rfl
  | cons attempt rest ih =>
    rcases attempt with ⟨nonce, value⟩
    cases accepted : construction.search oracle key value <;>
      simp only [Construction.rounds, accepted, List.map_cons, Option.map_some, ih]

/-- Index enrichment does not alter the original nonce, payload or full
challenge returned by the literal source-order search. -/
theorem outcome_relabel {Nonce : Type} (oracle : X → V) (key : K) (indices : Fin count → Domain)
    (schedule : Fin count → Nonce) (table : Domain → Value) :
    (outcome construction oracle key indices table).map (fun result => (schedule result.1, result.2)) =
      construction.rounds oracle key (List.ofFn fun index => (schedule index, table (indices index))) := by
  simpa only [outcome, List.map_ofFn, Function.comp_def] using
    rounds_map_nonce construction oracle key schedule (List.ofFn fun index => (index, table (indices index)))

variable [DecidableEq Domain]

def after (indices : Fin count → Domain) (cache : Domain → Option Value) :
    Outcome count Payload Value → Domain → Option Value
  | none => cache
  | some (index, _, value) => CachedContinuation.afterCache indices index value cache

def actual (oracle : X → V) (key : K) (indices : Fin count → Domain)
    (cache : Domain → Option Value)
    (post : Outcome count Payload Value → Strategy X V Domain Value Return)
    (event : Outcome count Payload Value × (Return × List (Domain × Value)) → Prop)
    (table : Domain → Value) : Prop :=
  let released := outcome construction oracle key indices table
  event (released, RejectedQueries.observe oracle (completeTable (QueryCache.ofFn cache) table) (post released))

variable [Fintype Domain] [Fintype Value] [SampleableType Value]

noncomputable def fresh (oracle : X → V) (indices : Fin count → Domain) (cache : Domain → Option Value)
    (post : Outcome count Payload Value → Strategy X V Domain Value Return)
    (event : Outcome count Payload Value × (Return × List (Domain × Value)) → Prop)
    (released : Outcome count Payload Value) : ProbComp Prop := do
  let table ← $ᵗ (Domain → Value)
  pure (event (released, RejectedQueries.observe oracle
    (completeTable (QueryCache.ofFn (after indices cache released)) table) (post released)))

/-- Each supported release has an actual source-table witness. Both
conditional laws are then averaged, paying the post-query error once. -/
theorem event_bounds (oracle : X → V) (key : K) (indices : Fin count → Domain)
    (cache : Domain → Option Value)
    (post : Outcome count Payload Value → Strategy X V Domain Value Return)
    (queries : Nat) (bounded : ∀ released, (post released).Within (fun _ _ => True) queries)
    (event : Outcome count Payload Value × (Return × List (Domain × Value)) → Prop) :
    let real := Pr{let table ← $ᵗ (Domain → Value)}[actual construction oracle key indices cache post event table]
    let ideal := prEvent (ConditionalAveraging.mixture ($ᵗ (Domain → Value))
      (outcome construction oracle key indices) (fresh oracle indices cache post event))
    let error := queries * Pr{let value ← $ᵗ Value}[(construction.search oracle key value).isSome = true]
    real ≤ ideal + error ∧ ideal ≤ real + error := by
  dsimp only
  have conditional (released : Outcome count Payload Value)
      (supported : released ∈ support (outcome construction oracle key indices <$> ($ᵗ (Domain → Value)))) :
      let ratio := Pr{let table ← $ᵗ (Domain → Value)}[
        outcome construction oracle key indices table = released ∧ actual construction oracle key indices cache post event table] /
        Pr{let table ← $ᵗ (Domain → Value)}[outcome construction oracle key indices table = released]
      let refreshed := prEvent (fresh oracle indices cache post event released)
      let error := queries * Pr{let value ← $ᵗ Value}[(construction.search oracle key value).isSome = true]
      ratio ≤ refreshed + error ∧ refreshed ≤ ratio + error := by
    dsimp only
    obtain ⟨witness, _, returned⟩ := ConditionalAveraging.supported_witness ($ᵗ (Domain → Value))
      (outcome construction oracle key indices) released supported
    have numerator := prEvent_congr ($ᵗ (Domain → Value))
      (fun table => outcome construction oracle key indices table = released ∧
        actual construction oracle key indices cache post event table)
      (fun table => outcome construction oracle key indices table = released ∧
        event (released, RejectedQueries.observe oracle (completeTable (QueryCache.ofFn cache) table) (post released)))
      (fun table => by
        by_cases same : outcome construction oracle key indices table = released
        · simp only [actual, same, true_and]
        · simp only [same, false_and])
    rw [numerator]
    cases released with
    | none =>
      have bounds := ExhaustedContinuation.event_bounds construction oracle key indices (fun index => index)
        witness returned cache (post none) queries (bounded none) (fun result => event (none, result))
      have denominator := prEvent_congr ($ᵗ (Domain → Value))
        (ExhaustedContinuation.Exhausted construction oracle key indices (fun index => index))
        (fun table => outcome construction oracle key indices table = none) (fun _ => Iff.rfl)
      dsimp only at bounds
      rw [denominator] at bounds
      simpa only [fresh, prEvent_norm, after, outcome, ExhaustedContinuation.Exhausted] using bounds
    | some released =>
      rcases released with ⟨index, payload, value⟩
      have accepted := construction.rounds_search oracle key
        (List.ofFn fun index => (index, witness (indices index))) index payload value returned
      have left := CachedContinuation.success_le construction oracle key indices (fun index => index)
        Function.injective_id index value payload accepted witness returned cache (post (some (index, payload, value)))
        queries (bounded _) (fun result => event (some (index, payload, value), result))
      have right := CachedContinuation.fresh_le_success construction oracle key indices (fun index => index)
        Function.injective_id index value payload accepted witness returned cache (post (some (index, payload, value)))
        queries (bounded _) (fun result => event (some (index, payload, value), result))
      have denominator := prEvent_congr ($ᵗ (Domain → Value))
        (CachedContinuation.Release construction oracle key indices (fun index => index) index value payload)
        (fun table => outcome construction oracle key indices table = some (index, payload, value)) (fun _ => Iff.rfl)
      rw [denominator] at left right
      simpa only [fresh, prEvent_norm, after, outcome, CachedContinuation.Release] using And.intro left right
  exact ⟨ConditionalAveraging.actual_le_fresh ($ᵗ (Domain → Value)) _ _ _ _
      (fun released supported => (conditional released supported).1),
    ConditionalAveraging.fresh_le_actual ($ᵗ (Domain → Value)) _ _ _ _
      (fun released supported => (conditional released supported).2)⟩

section PublicRate
open TypedHashChain Generator ConstructionRequests SigningWordFibers

theorem source_event_bounds (secrets : ProbComp (Fin 113 → Item)) (level : SourceSimulation.Level)
    (checker : (Fin 113 → Item) → WordBlock → GeneralPayload.Payload → Bool)
    (oracle : UpstreamTable) (key : Key) (indices : Fin count → Domain)
    (cache : Domain → Option WordBlock)
    (post : Outcome count GeneralPayload.Payload WordBlock → Strategy UpstreamInput Item Domain WordBlock Return)
    (queries : Nat) (bounded : ∀ released, (post released).Within (fun _ _ => True) queries)
    (event : Outcome count GeneralPayload.Payload WordBlock × (Return × List (Domain × WordBlock)) → Prop) :
    let construction := SourceSimulation.construction secrets level checker
    let real := Pr{let table ← $ᵗ (Domain → WordBlock)}[actual construction oracle key indices cache post event table]
    let ideal := prEvent (ConditionalAveraging.mixture ($ᵗ (Domain → WordBlock))
      (outcome construction oracle key indices) (fresh oracle indices cache post event))
    let error := queries * SigningRate.upperRate (SourceSimulation.lengths level)
    real ≤ ideal + error ∧ ideal ≤ real + error := by
  dsimp only
  have bounds := event_bounds (SourceSimulation.construction secrets level checker) oracle key indices cache post queries bounded event
  have raised := mul_le_mul_of_nonneg_left
    (SigningExposure.source_success_le secrets level checker oracle key) (show (0 : ℝ≥0∞) ≤ queries from zero_le)
  exact ⟨bounds.1.trans (add_le_add le_rfl raised), bounds.2.trans (add_le_add le_rfl raised)⟩

end PublicRate

end PQSBImprove.Security.SigningPostGame
