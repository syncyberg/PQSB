/- A query-limited coupling for fixed rejected cells and a fixed cache.
An arbitrary adaptive continuation sees the same complete return value and
ordered query/answer transcript until it queries an initially uncached,
masked cell whose original uniform value is accepted. The pinned fresh-query
bound charges at most one-draw acceptance mass per query, independent of the
number of unqueried masked cells. Cached and unmasked cells are unchanged.

The mask and cache are fixed at the start of this continuation. Their
connection to a prior first-success observation is an exact residual-law
composition obligation, not an assumed adaptive uniformity claim. -/
import PQSBImprove.Security.AdaptiveResidual
import VCVio.OracleComp.QueryTracking.RandomOracle.FreshQuery

namespace PQSBImprove.Security.RejectedQueries
open OracleComp OracleSpec Introspection.Script
open scoped ENNReal

variable {X V Domain Value Return : Type}

abbrev spec (Domain Value : Type) := Domain →ₒ Value

def program (oracle : X → V) (strategy : Strategy X V Domain Value Return) :
    OracleComp (spec Domain Value) Return :=
  strategy.prog oracle (fun _ value => value) pure

/-- Pure leaves require no extra verifier query in this continuation. -/
theorem program_budget (oracle : X → V) (strategy : Strategy X V Domain Value Return)
    (queries : Nat) (bounded : strategy.Within (fun _ _ => True) queries) :
    IsTotalQueryBound (program oracle strategy) queries := by
  induction bounded with
  | done result queries _ => trivial
  | chal query next queries _ induction =>
    simp only [program, Strategy.prog, isTotalQueryBound_query_bind_iff]
    exact ⟨by omega, fun value => induction value⟩
  | hash input next queries _ induction => exact induction (oracle input)

theorem program_log (oracle : X → V) (strategy : Strategy X V Domain Value Return)
    (table : Domain → Value) :
    tableQueryLog (program oracle strategy) table =
      (strategy.labels oracle table).map (fun query => (⟨query, table query⟩ : (_ : Domain) × Value)) := by
  induction strategy with
  | done result => simp [program, Strategy.prog, Strategy.labels]
  | chal query next induction =>
    simpa only [program, Strategy.prog, Strategy.labels, tableQueryLog_query_bind, List.map_cons,
      List.cons.injEq, true_and] using induction (table query)
  | hash input next induction => simpa [program, Strategy.prog, Strategy.labels] using induction (oracle input)

def observe (oracle : X → V) (table : Domain → Value)
    (strategy : Strategy X V Domain Value Return) : Return × List (Domain × Value) :=
  (strategy.run oracle table, AdaptiveResidual.transcript oracle table strategy)

variable [Fintype Domain] [DecidableEq Domain] [SampleableType Value]
  (accepted : Value → Bool) [SampleableType (RejectedSampling.Rejected accepted)]

def Hit (mask : Domain → Bool) (query : Domain) (table : Domain → Value) : Prop :=
  mask query = true ∧ accepted (table query) = true

omit [SampleableType (RejectedSampling.Rejected accepted)] in
/-- Every tested cell is charged at its actual uniform success mass. -/
theorem fresh_bound (oracle : X → V) (strategy : Strategy X V Domain Value Return)
    (mask : Domain → Bool) (cache : (spec Domain Value).QueryCache)
    (queries : Nat) (bounded : strategy.Within (fun _ _ => True) queries) :
    Pr{let original ← $ᵗ (Domain → Value)}[
      freshBadQuery (program oracle strategy) cache original (Hit accepted mask)] ≤
      queries * Pr{let value ← $ᵗ Value}[accepted value = true] := by
  apply prEvent_freshBadQuery_le _ queries (program_budget oracle strategy queries bounded) cache
  intro query background
  simp only [Hit, Function.update_self]
  exact prEvent_mono _ _ _ fun _ hit => hit.2

omit [Fintype Domain] [DecidableEq Domain] [SampleableType Value]
  [SampleableType (RejectedSampling.Rejected accepted)] in
theorem agree_until_hit (oracle : X → V) (strategy : Strategy X V Domain Value Return)
    (mask : Domain → Bool) (cache : (spec Domain Value).QueryCache)
    (original : Domain → Value) (replacement : Domain → RejectedSampling.Rejected accepted)
    (safe : ¬ freshBadQuery (program oracle strategy) cache original (Hit accepted mask)) :
    ∀ query ∈ strategy.labels oracle (completeTable cache original),
      completeTable cache (RejectedSampling.tableRepair accepted mask original replacement) query =
        completeTable cache original query := by
  intro query member
  cases stored : cache query with
  | some value => simp [completeTable, stored]
  | none =>
    by_cases masked : mask query = true
    · have rejected : accepted (original query) = false := by
        apply Bool.eq_false_iff.mpr
        intro succeeds
        apply safe
        refine ⟨⟨query, completeTable cache original query⟩, ?_, stored, masked, ?_⟩
        · rw [program_log]
          exact List.mem_map.mpr ⟨query, member, rfl⟩
        · simpa [completeTable, stored] using succeeds
      simp [completeTable, stored, RejectedSampling.tableRepair, masked,
        RejectedSampling.repair_same accepted _ _ rejected]
    · simp [completeTable, stored, RejectedSampling.tableRepair, masked]

omit [Fintype Domain] [DecidableEq Domain] [SampleableType Value]
  [SampleableType (RejectedSampling.Rejected accepted)] in
/-- Equality retains the continuation's full return value and every actual
query/answer pair, including repetitions and adaptively chosen labels. -/
theorem observe_eq_until_hit (oracle : X → V) (strategy : Strategy X V Domain Value Return)
    (mask : Domain → Bool) (cache : (spec Domain Value).QueryCache)
    (original : Domain → Value) (replacement : Domain → RejectedSampling.Rejected accepted)
    (safe : ¬ freshBadQuery (program oracle strategy) cache original (Hit accepted mask)) :
    observe oracle (completeTable cache (RejectedSampling.tableRepair accepted mask original replacement)) strategy =
      observe oracle (completeTable cache original) strategy := by
  have agrees := agree_until_hit accepted oracle strategy mask cache original replacement safe
  exact Prod.ext (Strategy.run_congr oracle _ _ strategy agrees).1
    ((AdaptiveResidual.transcript_eq_iff oracle _ _ strategy).mpr agrees)

omit [Fintype Domain] [DecidableEq Domain] [SampleableType Value]
  [SampleableType (RejectedSampling.Rejected accepted)] in
/-- A continuation distinguishes the complete observations only on the
fresh-query event. This pointwise inclusion does not charge the whole mask. -/
theorem event_cover (oracle : X → V) (strategy : Strategy X V Domain Value Return)
    (mask : Domain → Bool) (cache : (spec Domain Value).QueryCache)
    (event : Return × List (Domain × Value) → Prop)
    (original : Domain → Value) (replacement : Domain → RejectedSampling.Rejected accepted)
    (occurs : event (observe oracle
      (completeTable cache (RejectedSampling.tableRepair accepted mask original replacement)) strategy)) :
    event (observe oracle (completeTable cache original) strategy) ∨
      freshBadQuery (program oracle strategy) cache original (Hit accepted mask) := by
  classical
  by_cases hit : freshBadQuery (program oracle strategy) cache original (Hit accepted mask)
  · exact Or.inr hit
  · exact Or.inl ((observe_eq_until_hit accepted oracle strategy mask cache original replacement hit) ▸ occurs)

/-- Replacing arbitrarily many fixed masked cells by rejected draws costs
at most q times one-draw success for a q-query adaptive continuation. The
event retains its complete return and ordered transcript. Initial cached
cells are fixed, even if they belong to the mask. -/
theorem residual_event_le (oracle : X → V) (strategy : Strategy X V Domain Value Return)
    (mask : Domain → Bool) (cache : (spec Domain Value).QueryCache)
    (queries : Nat) (bounded : strategy.Within (fun _ _ => True) queries)
    (event : Return × List (Domain × Value) → Prop) :
    Pr{let original ← $ᵗ (Domain → Value); let replacement ← $ᵗ (Domain → RejectedSampling.Rejected accepted)}[
      event (observe oracle (completeTable cache
        (fun query => if mask query then (replacement query).val else original query)) strategy)] ≤
      Pr{let original ← $ᵗ (Domain → Value)}[event (observe oracle (completeTable cache original) strategy)] +
        queries * Pr{let value ← $ᵗ Value}[accepted value = true] := by
  rw [← RejectedSampling.table_second_event accepted mask
    (fun table => event (observe oracle (completeTable cache table) strategy))]
  have covered :
      Pr{let pair ← RejectedSampling.tableCoupling accepted mask}[
        event (observe oracle (completeTable cache pair.2) strategy)] ≤
      Pr{let pair ← RejectedSampling.tableCoupling accepted mask}[
        event (observe oracle (completeTable cache pair.1) strategy)] +
      Pr{let pair ← RejectedSampling.tableCoupling accepted mask}[
        freshBadQuery (program oracle strategy) cache pair.1 (Hit accepted mask)] := by
    rw [RejectedSampling.table_joint_event, RejectedSampling.table_joint_event, RejectedSampling.table_joint_event]
    exact (prEvent_mono _ _ _ (fun pair occurs =>
      event_cover accepted oracle strategy mask cache event pair.1 pair.2 occurs)).trans (prEvent_or_le _ _ _)
  rw [RejectedSampling.table_first_event accepted mask
    (fun table => event (observe oracle (completeTable cache table) strategy)),
    RejectedSampling.table_first_event accepted mask
    (fun table => freshBadQuery (program oracle strategy) cache table (Hit accepted mask))] at covered
  exact covered.trans (add_le_add le_rfl (fresh_bound accepted oracle strategy mask cache queries bounded))

/-- The reverse all-event inequality uses the same coupling and charge;
it does not assume the continuation follows the same path after a mismatch. -/
theorem uniform_event_le (oracle : X → V) (strategy : Strategy X V Domain Value Return)
    (mask : Domain → Bool) (cache : (spec Domain Value).QueryCache)
    (queries : Nat) (bounded : strategy.Within (fun _ _ => True) queries)
    (event : Return × List (Domain × Value) → Prop) :
    Pr{let original ← $ᵗ (Domain → Value)}[event (observe oracle (completeTable cache original) strategy)] ≤
      Pr{let original ← $ᵗ (Domain → Value); let replacement ← $ᵗ (Domain → RejectedSampling.Rejected accepted)}[
        event (observe oracle (completeTable cache
          (fun query => if mask query then (replacement query).val else original query)) strategy)] +
        queries * Pr{let value ← $ᵗ Value}[accepted value = true] := by
  rw [← RejectedSampling.table_first_event accepted mask
    (fun table => event (observe oracle (completeTable cache table) strategy))]
  rw [← RejectedSampling.table_second_event accepted mask
    (fun table => event (observe oracle (completeTable cache table) strategy))]
  have covered :
      Pr{let pair ← RejectedSampling.tableCoupling accepted mask}[
        event (observe oracle (completeTable cache pair.1) strategy)] ≤
      Pr{let pair ← RejectedSampling.tableCoupling accepted mask}[
        event (observe oracle (completeTable cache pair.2) strategy)] +
      Pr{let pair ← RejectedSampling.tableCoupling accepted mask}[
        freshBadQuery (program oracle strategy) cache pair.1 (Hit accepted mask)] := by
    rw [RejectedSampling.table_joint_event, RejectedSampling.table_joint_event, RejectedSampling.table_joint_event]
    refine (prEvent_mono _ _ _ (fun pair occurs => ?_)).trans (prEvent_or_le _ _ _)
    classical
    by_cases hit : freshBadQuery (program oracle strategy) cache pair.1 (Hit accepted mask)
    · exact Or.inr hit
    · exact Or.inl ((observe_eq_until_hit accepted oracle strategy mask cache pair.1 pair.2 hit).symm ▸ occurs)
  rw [RejectedSampling.table_first_event accepted mask
    (fun table => freshBadQuery (program oracle strategy) cache table (Hit accepted mask))] at covered
  exact covered.trans (add_le_add le_rfl (fresh_bound accepted oracle strategy mask cache queries bounded))

end PQSBImprove.Security.RejectedQueries
