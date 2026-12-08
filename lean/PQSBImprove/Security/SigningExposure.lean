/- Adaptive prequery exposure costs only successful cached candidates.
Rejected cached cells are not bad events. The actual fixed-order first
success, full payload and complete challenge value remain in the event.
The bounds use a fresh finite ideal challenge table at a fixed base oracle
and key; shared physical SHA composition is a separate obligation. -/
import PQSBImprove.Security.ScheduleContinuation
import PQSBImprove.Security.FixedScheduleSimulation

namespace PQSBImprove.Security.SigningExposure
open OracleComp OracleSpec Introspection.Script
open scoped ENNReal

variable {X V Domain Value Payload Return : Type}

def SuccessfulQuery (accept : Value → Option Payload) (oracle : X → V)
    (strategy : Strategy X V Domain Value Return) (table : Domain → Value) : Prop :=
  ∃ query ∈ strategy.labels oracle table, (accept (table query)).isSome = true

/-- If no successful cached cell was exposed, every actual prequery answer
is a rejection. Repetitions and adaptive label choices are retained. -/
theorem rejected_queries (accept : Value → Option Payload) (oracle : X → V)
    (strategy : Strategy X V Domain Value Return) (table : Domain → Value)
    (safe : ¬ SuccessfulQuery accept oracle strategy table) :
    ∀ query ∈ strategy.labels oracle table, accept (table query) = none := by
  intro query member
  cases accepted : accept (table query) with
  | none => rfl
  | some payload => exact False.elim (safe ⟨query, member, by simp [accepted]⟩)

variable [DecidableEq Domain]

/-- The actual adaptive trace cache contains a successful entry exactly
when the original prequery path queried a successful value. -/
theorem cache_success_iff (accept : Value → Option Payload) (oracle : X → V)
    (strategy : Strategy X V Domain Value Return) (table : Domain → Value) :
    (∃ query value, AdaptiveResidual.traceCache oracle table strategy query = some value ∧
      (accept value).isSome = true) ↔ SuccessfulQuery accept oracle strategy table := by
  constructor
  · rintro ⟨query, value, stored, accepted⟩
    by_cases member : query ∈ strategy.labels oracle table
    · have same : table query = value := by simpa [AdaptiveResidual.traceCache, member] using stored
      exact ⟨query, member, same ▸ accepted⟩
    · simp [AdaptiveResidual.traceCache, member] at stored
  · rintro ⟨query, member, accepted⟩
    exact ⟨query, table query, by simp [AdaptiveResidual.traceCache, member], accepted⟩

section Probability
variable [Fintype Domain] [SampleableType Value]

theorem successful_query_le (accept : Value → Option Payload) (oracle : X → V)
    (strategy : Strategy X V Domain Value Return) (queries : Nat)
    (bounded : strategy.Within (fun _ _ => True) queries) :
    Pr{let table ← $ᵗ (Domain → Value)}[SuccessfulQuery accept oracle strategy table] ≤
      queries * Pr{let value ← $ᵗ Value}[(accept value).isSome = true] := by
  have cover (table : Domain → Value) : SuccessfulQuery accept oracle strategy table →
      freshBadQuery (RejectedQueries.program oracle strategy) ∅ table
        (RejectedQueries.Hit (fun value => (accept value).isSome) (fun _ => true)) := by
    rintro ⟨query, member, accepted⟩
    refine ⟨⟨query, table query⟩, ?_, rfl, rfl, ?_⟩
    · rw [completeTable_empty, RejectedQueries.program_log]
      exact List.mem_map.mpr ⟨query, member, rfl⟩
    · simpa only [completeTable_empty] using accepted
  exact (prEvent_mono ($ᵗ (Domain → Value)) _ _ cover).trans
    (RejectedQueries.fresh_bound (fun value => (accept value).isSome) oracle strategy (fun _ => true) ∅ queries bounded)

end Probability

section Schedule
variable {K P N S Nonce : Type} {components count : Nat}
  (construction : Construction X V K P N S components Value Payload)

/-- The successful original fixed-order release is cached only when its
selected challenge address occurs in the actual prequery transcript. -/
def CachedRelease (oracle : X → V) (key : K) (strategy : Strategy X V Domain Value Return)
    (choose : Return → Fin count → Domain) (schedule : Fin count → Nonce) (table : Domain → Value) : Prop :=
  ∃ chosen value payload,
    construction.rounds oracle key (List.ofFn fun index =>
      (schedule index, table (choose (strategy.run oracle table) index))) =
        some (schedule chosen, payload, value) ∧
    choose (strategy.run oracle table) chosen ∈ strategy.labels oracle table

omit [DecidableEq Domain] in
theorem cached_release_success (oracle : X → V) (key : K) (strategy : Strategy X V Domain Value Return)
    (choose : Return → Fin count → Domain) (schedule : Fin count → Nonce)
    (distinct : Function.Injective schedule) (table : Domain → Value)
    (released : CachedRelease construction oracle key strategy choose schedule table) :
    SuccessfulQuery (construction.search oracle key) oracle strategy table := by
  obtain ⟨chosen, value, payload, returned, member⟩ := released
  obtain ⟨selected, accepted, _⟩ :=
    (FirstSuccessResidual.rounds_eq_some_iff construction oracle key schedule distinct
      (fun index => table (choose (strategy.run oracle table) index)) chosen value payload).mp returned
  refine ⟨choose (strategy.run oracle table) chosen, member, ?_⟩
  simp only [selected, accepted, Option.isSome_some]

variable [Fintype Domain] [SampleableType Value]

/-- Adaptive schedule selection is permitted through the entire prequery
return. The cost is the number of queried cells, with no nonce-count factor
and no charge for merely querying a rejected scheduled candidate. -/
theorem cached_release_le (oracle : X → V) (key : K) (strategy : Strategy X V Domain Value Return)
    (choose : Return → Fin count → Domain) (schedule : Fin count → Nonce)
    (distinct : Function.Injective schedule) (queries : Nat)
    (bounded : strategy.Within (fun _ _ => True) queries) :
    Pr{let table ← $ᵗ (Domain → Value)}[CachedRelease construction oracle key strategy choose schedule table] ≤
      queries * Pr{let value ← $ᵗ Value}[(construction.search oracle key value).isSome = true] :=
  (prEvent_mono ($ᵗ (Domain → Value)) _ _
    (fun table released => cached_release_success construction oracle key strategy choose schedule distinct table released)).trans
    (successful_query_le (construction.search oracle key) oracle strategy queries bounded)

end Schedule

section Replacement

/-- A fixed list of probes retains repeated addresses but discards replies. -/
def probes (queries : List Domain) : Strategy X V Domain Value Unit :=
  match queries with
  | [] => .done ()
  | query :: rest => .chal query (fun _ => probes rest)

omit [DecidableEq Domain] in
theorem probes_labels (queries : List Domain) (oracle : X → V) (table : Domain → Value) :
    (probes queries).labels oracle table = queries := by
  induction queries with
  | nil => rfl
  | cons query rest ih => simpa only [probes, Strategy.labels] using congrArg (List.cons query) ih

omit [DecidableEq Domain] in
theorem probes_budget (queries : List Domain) :
    (probes queries : Strategy X V Domain Value Unit).Within (fun _ _ => True) queries.length := by
  induction queries with
  | nil => exact .done () 0 trivial
  | cons query rest ih => exact .chal query _ rest.length (fun _ => ih)

variable [Fintype Domain] [SampleableType Value]

/-- An independent fresh replacement table has a successful value at an
actually prequeried address with probability at most Q times the one-cell
rate. The reference transcript is fixed here; it may come from any prior
adaptive execution. Repetitions do not enlarge the stated query budget. -/
theorem replacement_success_le (accept : Value → Option Payload) (oracle : X → V)
    (strategy : Strategy X V Domain Value Return) (reference : Domain → Value)
    (queries : Nat) (bounded : strategy.Within (fun _ _ => True) queries) :
    Pr{let fresh ← $ᵗ (Domain → Value)}[
      ∃ query ∈ strategy.labels oracle reference, (accept (fresh query)).isSome = true] ≤
      queries * Pr{let value ← $ᵗ Value}[(accept value).isSome = true] := by
  have estimate := successful_query_le accept oracle (probes (strategy.labels oracle reference))
    (strategy.labels oracle reference).length (probes_budget _)
  have converted : Pr{let fresh ← $ᵗ (Domain → Value)}[
      ∃ query ∈ strategy.labels oracle reference, (accept (fresh query)).isSome = true] ≤
      (strategy.labels oracle reference).length * Pr{let value ← $ᵗ Value}[(accept value).isSome = true] := by
    have equivalent (fresh : Domain → Value) :
        SuccessfulQuery accept oracle (probes (strategy.labels oracle reference)) fresh ↔
        ∃ query ∈ strategy.labels oracle reference, (accept (fresh query)).isSome = true := by
      simp only [SuccessfulQuery, probes_labels]
    rw [← prEvent_congr _ _ _ equivalent]
    exact estimate
  obtain ⟨remaining, used, _⟩ := strategy.within_run (fun _ _ => True) oracle reference queries bounded
  exact converted.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega :
    (strategy.labels oracle reference).length ≤ queries)) zero_le)

/-- Either the original cache or its independent replacement contains a
successful candidate. This event does not include cached rejected values. -/
def ReplacementBad (accept : Value → Option Payload) (oracle : X → V)
    (strategy : Strategy X V Domain Value Return)
    (pair : (Domain → Value) × (Domain → Value)) : Prop :=
  SuccessfulQuery accept oracle strategy pair.1 ∨
    ∃ query ∈ strategy.labels oracle pair.1, (accept (pair.2 query)).isSome = true

theorem replacement_bad_le (accept : Value → Option Payload) (oracle : X → V)
    (strategy : Strategy X V Domain Value Return)
    (queries : Nat) (bounded : strategy.Within (fun _ _ => True) queries) :
    Pr{let pair ← $ᵗ ((Domain → Value) × (Domain → Value))}[
      ReplacementBad accept oracle strategy pair] ≤
      2 * queries * Pr{let value ← $ᵗ Value}[(accept value).isSome = true] := by
  have oldMass : Pr{let pair ← $ᵗ ((Domain → Value) × (Domain → Value))}[
      SuccessfulQuery accept oracle strategy pair.1] ≤
      queries * Pr{let value ← $ᵗ Value}[(accept value).isSome = true] := by
    rw [SampleableType.prEvent_uniformSample_fst]
    exact successful_query_le accept oracle strategy queries bounded
  have freshMass := SampleableType.prEvent_uniformSample_prod_le_of_forall_fst
    (fun pair : (Domain → Value) × (Domain → Value) =>
      ∃ query ∈ strategy.labels oracle pair.1, (accept (pair.2 query)).isSome = true)
    (fun reference => replacement_success_le accept oracle strategy reference queries bounded)
  have combined := (prEvent_or_le ($ᵗ ((Domain → Value) × (Domain → Value)))
    (fun pair => SuccessfulQuery accept oracle strategy pair.1)
    (fun pair => ∃ query ∈ strategy.labels oracle pair.1, (accept (pair.2 query)).isSome = true)).trans
      (add_le_add oldMass freshMass)
  have equivalent (pair : (Domain → Value) × (Domain → Value)) :
      ReplacementBad accept oracle strategy pair ↔
        SuccessfulQuery accept oracle strategy pair.1 ∨
          ∃ query ∈ strategy.labels oracle pair.1, (accept (pair.2 query)).isSome = true := Iff.rfl
  rw [prEvent_congr _ _ _ equivalent]
  simpa only [two_mul, add_mul] using combined

omit [DecidableEq Domain] [Fintype Domain] [SampleableType Value] in
/-- Changing cached rejects to other rejects leaves the literal fixed-order
first success unchanged, including its nonce, payload and complete value,
or exhaustion. No order is shortened and no independent nonce is assumed. -/
theorem rounds_replace_rejections {K P N S Nonce : Type} {components count : Nat}
    (construction : Construction X V K P N S components Value Payload)
    (oracle : X → V) (key : K) (cached : List Domain)
    (schedule : Fin count → Nonce) (indices : Fin count → Domain)
    (original fresh : Domain → Value)
    (outside : ∀ query, query ∉ cached → fresh query = original query)
    (rejected : ∀ query ∈ cached,
      construction.search oracle key (original query) = none ∧
      construction.search oracle key (fresh query) = none) :
    construction.rounds oracle key (List.ofFn fun index => (schedule index, fresh (indices index))) =
      construction.rounds oracle key (List.ofFn fun index => (schedule index, original (indices index))) := by
  classical
  rw [FirstSuccessResidual.rounds_eq_findSome, FirstSuccessResidual.rounds_eq_findSome]
  congr 1
  funext index
  by_cases member : indices index ∈ cached
  · simp only [(rejected _ member).1, (rejected _ member).2, Option.map_none]
  · rw [outside _ member]

omit [Fintype Domain] [SampleableType Value] in
/-- Outside the two genuine success events, refreshing exactly the actual
prequery cache preserves the selected fixed-schedule release verbatim. -/
theorem rounds_replace_safe {K P N S Nonce : Type} {components count : Nat}
    (construction : Construction X V K P N S components Value Payload)
    (oracle : X → V) (key : K) (strategy : Strategy X V Domain Value Return)
    (choose : Return → Fin count → Domain) (schedule : Fin count → Nonce)
    (original fresh : Domain → Value)
    (safe : ¬ ReplacementBad (construction.search oracle key) oracle strategy (original, fresh)) :
    construction.rounds oracle key (List.ofFn fun index =>
      (schedule index, (if choose (strategy.run oracle original) index ∈ strategy.labels oracle original then
        fresh (choose (strategy.run oracle original) index) else original (choose (strategy.run oracle original) index)))) =
      construction.rounds oracle key (List.ofFn fun index =>
        (schedule index, original (choose (strategy.run oracle original) index))) := by
  apply rounds_replace_rejections construction oracle key (strategy.labels oracle original) schedule
    (choose (strategy.run oracle original)) original
    (fun query => if query ∈ strategy.labels oracle original then fresh query else original query)
  · intro query absent
    simp only [absent, ↓reduceIte]
  · intro query member
    refine ⟨rejected_queries (construction.search oracle key) oracle strategy original
      (fun bad => safe (Or.inl bad)) query member, ?_⟩
    simp only [member, ↓reduceIte]
    cases accepted : construction.search oracle key (fresh query) with
    | none => rfl
    | some payload => exact False.elim (safe (Or.inr ⟨query, member, by simp [accepted]⟩))

end Replacement

section PublicRate
open TypedHashChain Generator ConstructionRequests SigningWordFibers

/-- The public upper rate applies at every fixed base oracle and key,
including the off-guard case where the actual source search aborts. -/
theorem source_success_le (secrets : ProbComp (Fin 113 → Item)) (level : SourceSimulation.Level)
    (checker : (Fin 113 → Item) → WordBlock → GeneralPayload.Payload → Bool)
    (oracle : UpstreamTable) (key : Key) :
    Pr{let words ← $ᵗ WordBlock}[
      ((SourceSimulation.construction secrets level checker).search oracle key words).isSome = true] ≤
      SigningRate.upperRate (SourceSimulation.lengths level) := by
  have mass := SourceRate.source_rate secrets level checker oracle key Set.univ
  have event (words : WordBlock) :
      ((SourceSimulation.construction secrets level checker).search oracle key words).isSome = true ↔
      ∃ payload, (SourceSimulation.construction secrets level checker).search oracle key words = some payload ∧
        (payload, words) ∈ (Set.univ : Set (GeneralPayload.Payload × WordBlock)) := by
    cases (SourceSimulation.construction secrets level checker).search oracle key words <;> simp
  rw [prEvent_congr _ _ _ event, SigningRate.upperRate_eq]
  exact mass.trans (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (prEvent_le_one _)
      (show (0 : ℝ≥0∞) ≤ SigningSimulation.factor * SigningRate.lowerRate (SourceSimulation.lengths level) from zero_le))

variable [Fintype Domain]

theorem source_prequery_le (secrets : ProbComp (Fin 113 → Item)) (level : SourceSimulation.Level)
    (checker : (Fin 113 → Item) → WordBlock → GeneralPayload.Payload → Bool)
    (oracle : UpstreamTable) (key : Key)
    (strategy : Strategy UpstreamInput Item Domain WordBlock Return)
    (queries : Nat) (bounded : strategy.Within (fun _ _ => True) queries) :
    Pr{let table ← $ᵗ (Domain → WordBlock)}[
      SuccessfulQuery ((SourceSimulation.construction secrets level checker).search oracle key) oracle strategy table] ≤
      queries * SigningRate.upperRate (SourceSimulation.lengths level) :=
  (successful_query_le _ oracle strategy queries bounded).trans
    (mul_le_mul_of_nonneg_left (source_success_le secrets level checker oracle key) zero_le)

theorem source_cached_release_le {Nonce : Type} {count : Nat}
    (secrets : ProbComp (Fin 113 → Item)) (level : SourceSimulation.Level)
    (checker : (Fin 113 → Item) → WordBlock → GeneralPayload.Payload → Bool)
    (oracle : UpstreamTable) (key : Key)
    (strategy : Strategy UpstreamInput Item Domain WordBlock Return)
    (choose : Return → Fin count → Domain) (schedule : Fin count → Nonce)
    (distinct : Function.Injective schedule) (queries : Nat)
    (bounded : strategy.Within (fun _ _ => True) queries) :
    Pr{let table ← $ᵗ (Domain → WordBlock)}[
      CachedRelease (SourceSimulation.construction secrets level checker) oracle key strategy choose schedule table] ≤
      queries * SigningRate.upperRate (SourceSimulation.lengths level) :=
  (cached_release_le _ oracle key strategy choose schedule distinct queries bounded).trans
    (mul_le_mul_of_nonneg_left (source_success_le secrets level checker oracle key) zero_le)

theorem source_replacement_bad_le (secrets : ProbComp (Fin 113 → Item)) (level : SourceSimulation.Level)
    (checker : (Fin 113 → Item) → WordBlock → GeneralPayload.Payload → Bool)
    (oracle : UpstreamTable) (key : Key)
    (strategy : Strategy UpstreamInput Item Domain WordBlock Return)
    (queries : Nat) (bounded : strategy.Within (fun _ _ => True) queries) :
    Pr{let pair ← $ᵗ ((Domain → WordBlock) × (Domain → WordBlock))}[
      ReplacementBad ((SourceSimulation.construction secrets level checker).search oracle key) oracle strategy pair] ≤
      2 * queries * SigningRate.upperRate (SourceSimulation.lengths level) :=
  (replacement_bad_le _ oracle strategy queries bounded).trans
    (mul_le_mul_of_nonneg_left (source_success_le secrets level checker oracle key) zero_le)

end PublicRate

end PQSBImprove.Security.SigningExposure
