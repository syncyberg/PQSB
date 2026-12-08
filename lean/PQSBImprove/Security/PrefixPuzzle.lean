/- Counting with an adaptively selected checker at the first query of a
challenge cell. The strict prefix and every other table coordinate are
unchanged when that cell is resampled. A selector may use both arbitrarily;
it cannot read the new challenge itself before fixing its checker.

This is a finite ideal ALL-block statement. Connecting actual component
and non-ALL hash routing to the outside-table selector remains a separate
implementation theorem, with prediction and collision cases retained. -/
import PQSBImprove.Security.CurveForgerBound
import PQSBImprove.Security.AdaptiveBlocks
import Introspection.Script.Step3

namespace PQSBImprove.Security.PrefixPuzzle
open OracleComp OracleSpec Introspection.Script
open scoped ENNReal

variable {Label Value Result Context : Type} [DecidableEq Label]

def before (target : Label) (client : OracleComp (Label →ₒ Value) Result)
    (table : Label → Value) : List ((_ : Label) × Value) :=
  (tableQueryLog client table).takeWhile (fun query => decide (query.1 ≠ target))

/-- The strict first-query prefix cannot observe the answer that will be
returned at its boundary, even when all preceding choices were adaptive. -/
theorem before_update (target : Label) (client : OracleComp (Label →ₒ Value) Result)
    (table : Label → Value) (value : Value) :
    before target client (Function.update table target value) = before target client table := by
  induction client using OracleComp.inductionOn with
  | pure result => simp [before]
  | query_bind query next induction =>
    by_cases same : query = target
    · subst query
      simp [before]
    · simpa only [before, tableQueryLog_query_bind, List.takeWhile_cons,
        show decide (query ≠ target) = true from decide_eq_true same,
        ↓reduceIte, Function.update_of_ne same] using
        congrArg (List.cons (⟨query, table query⟩ : (_ : Label) × Value)) (induction (table query))

def outside (target : Label) (table : Label → Value) : {label : Label // label ≠ target} → Value :=
  fun label => table label.val

theorem outside_update (target : Label) (table : Label → Value) (value : Value) :
    outside target (Function.update table target value) = outside target table := by
  funext label
  exact Function.update_of_ne label.property value table

def select (selector : (target : Label) → List ((_ : Label) × Value) →
      ({label : Label // label ≠ target} → Value) → Context)
    (client : OracleComp (Label →ₒ Value) Result) (target : Label) (table : Label → Value) : Context :=
  selector target (before target client table) (outside target table)

theorem select_update (selector : (target : Label) → List ((_ : Label) × Value) →
      ({label : Label // label ≠ target} → Value) → Context)
    (client : OracleComp (Label →ₒ Value) Result) (target : Label) (table : Label → Value)
    (value : Value) :
    select selector client target (Function.update table target value) = select selector client target table := by
  simp only [select, before_update, outside_update]

omit [DecidableEq Label] in
theorem log_answer (client : OracleComp (Label →ₒ Value) Result) (table : Label → Value)
    (query : (_ : Label) × Value) (member : query ∈ tableQueryLog client table) :
    query.2 = table query.1 := by
  induction client using OracleComp.inductionOn with
  | pure result => simp at member
  | query_bind label next induction =>
    simp only [tableQueryLog_query_bind, List.mem_cons] at member
    rcases member with rfl | member
    · rfl
    · exact induction (table label) member

section Bounds
variable [Fintype Label] [SampleableType Value]

/-- Arbitrary prefix/outside-selected tests retain their uniform one-cell
bound. No independence among selectors at different labels is required. -/
theorem selected_queries_le (client : OracleComp (Label →ₒ Value) Result)
    (selector : (target : Label) → List ((_ : Label) × Value) →
      ({label : Label // label ≠ target} → Value) → Context)
    (test : Label → Context → Value → Prop) (charge : ℝ≥0∞)
    (pointwise : ∀ label context, Pr{let value ← $ᵗ Value}[test label context value] ≤ charge)
    (queries : Nat) (bounded : IsTotalQueryBound client queries) :
    Pr{let table ← $ᵗ (Label → Value)}[
      ∃ query ∈ tableQueryLog client table, test query.1 (select selector client query.1 table) query.2] ≤
      queries * charge := by
  have boundedEvent := prEvent_tableQueryLog_bad_le client queries bounded
    (fun label table => test label (select selector client label table) (table label)) charge
    (fun label table => by
      simp only [select_update, Function.update_self]
      exact pointwise label (select selector client label table))
  apply le_trans ?_ boundedEvent
  apply prEvent_mono
  intro table occurs
  obtain ⟨query, member, tested⟩ := occurs
  have answer : query.2 = table query.1 := by
    exact log_answer client table query member
  exact ⟨query, member, by simpa only [← answer] using tested⟩

end Bounds
end PQSBImprove.Security.PrefixPuzzle
