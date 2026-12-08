/- A first coordinate reply may hit a byte window in fixed initial inputs
or in the actual prefix through its first read. The window list must be
invariant when only that coordinate is resampled. This is a deterministic
obligation for the routing compiler, not a conditional independence claim.
An initial cache keeps already released coordinates fixed and excludes them
from the fresh-coordinate charge. No whole-block freshness is inferred. -/
import PQSBImprove.Security.PastInputPrediction

namespace PQSBImprove.Security.FreshCoordinateWindows
open OracleComp OracleSpec TypedHashChain Selection LazyDoubleHashFlat
open scoped ENNReal

/-- Count possible positions, including duplicate windows, without any
uniform input-length assumption on the fixed initial byte strings. -/
def capacity (inputs : List Bytes) : Nat :=
  (inputs.map fun input => input.length + 1 - 32).sum

theorem capacity_append (left right : List Bytes) :
    capacity (left ++ right) = capacity left + capacity right := by
  simp [capacity]

theorem capacity_le (inputs : List Bytes) (bound : Nat)
    (bounded : ∀ input ∈ inputs, input.length ≤ bound) :
    capacity inputs ≤ inputs.length * (bound + 1 - 32) := by
  induction inputs with
  | nil => simp [capacity]
  | cons input rest ih =>
    have first := bounded input List.mem_cons_self
    have tail := ih (fun value member => bounded value (List.mem_cons_of_mem _ member))
    simp only [capacity, List.map_cons, List.sum_cons, List.length_cons] at *
    have size : input.length + 1 - 32 ≤ bound + 1 - 32 := by omega
    calc
      _ ≤ (bound + 1 - 32) + rest.length * (bound + 1 - 32) := Nat.add_le_add size tail
      _ = (rest.length + 1) * (bound + 1 - 32) := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem uniform_list_le (inputs : List Bytes) :
    Pr{let value ← $ᵗ Middle}[∃ input ∈ inputs, (List.ofFn value).IsInfix input] ≤
      (capacity inputs : ℝ≥0∞) / (2 : ℝ≥0∞)^256 := by
  induction inputs with
  | nil =>
    simp only [List.not_mem_nil, false_and, exists_false, prEvent_false]
    exact zero_le
  | cons input rest ih =>
    simp only [List.mem_cons, exists_eq_or_imp]
    refine (prEvent_or_le _ _ _).trans ?_
    have first := SelfEmbedding.uniform_embedding_le (fun value : Middle => List.ofFn value)
      (fun _ _ same => List.ofFn_inj.mp same) 32 (fun _ => List.length_ofFn) input
    rw [middle_card, Nat.cast_pow, Nat.cast_ofNat] at first
    calc
      _ ≤ (input.length + 1 - 32 : Nat) / (2 : ℝ≥0∞)^256 +
          (capacity rest : ℝ≥0∞) / (2 : ℝ≥0∞)^256 := add_le_add first ih
      _ = _ := by simp only [capacity, List.map_cons, List.sum_cons, Nat.cast_add, div_eq_mul_inv, add_mul]

section Coordinate
variable {Coordinate Result : Type} [DecidableEq Coordinate]

def Hit (initial : List Bytes)
    (windows : Coordinate → (Coordinate → Middle) → List Bytes)
    (target : Coordinate) (table : Coordinate → Middle) : Prop :=
  ∃ input ∈ initial ++ windows target table, (List.ofFn (table target)).IsInfix input

/-- Every background table is allowed. Resampling invariance prevents a
window from being chosen using the very fresh value being tested. -/
theorem resample_le (initial : List Bytes)
    (windows : Coordinate → (Coordinate → Middle) → List Bytes)
    (stable : ∀ target table value,
      windows target (Function.update table target value) = windows target table)
    (windowCount : Nat) (bounded : ∀ target table, capacity (windows target table) ≤ windowCount)
    (target : Coordinate) (table : Coordinate → Middle) :
    Pr{let value ← $ᵗ Middle}[Hit initial windows target (Function.update table target value)] ≤
      ((capacity initial + windowCount : Nat) : ℝ≥0∞) / (2 : ℝ≥0∞)^256 := by
  simp only [Hit, stable, Function.update_self]
  refine (uniform_list_le (initial ++ windows target table)).trans ?_
  rw [capacity_append]
  simp only [div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_right _ zero_le
  exact_mod_cast Nat.add_le_add_left (bounded target table) (capacity initial)

variable [Fintype Coordinate]

theorem queried_bound (initial : List Bytes)
    (windows : Coordinate → (Coordinate → Middle) → List Bytes)
    (stable : ∀ target table value,
      windows target (Function.update table target value) = windows target table)
    (windowCount : Nat) (windowBound : ∀ target table, capacity (windows target table) ≤ windowCount)
    (client : OracleComp (flatSpec Coordinate Middle) Result)
    (queries : Nat) (bounded : IsTotalQueryBound client queries) :
    Pr{let table ← $ᵗ (Coordinate → Middle)}[
      ∃ query ∈ tableQueryLog client table, Hit initial windows query.1 table] ≤
      queries * (((capacity initial + windowCount : Nat) : ℝ≥0∞) / (2 : ℝ≥0∞)^256) :=
  prEvent_tableQueryLog_bad_le client queries bounded (Hit initial windows) _
    (resample_le initial windows stable windowCount windowBound)

/-- Cached offered values are not charged as fresh random outputs. The
remaining coordinates retain the same arbitrary-background resampling bound. -/
theorem fresh_bound (initial : List Bytes)
    (windows : Coordinate → (Coordinate → Middle) → List Bytes)
    (stable : ∀ target table value,
      windows target (Function.update table target value) = windows target table)
    (windowCount : Nat) (windowBound : ∀ target table, capacity (windows target table) ≤ windowCount)
    (client : OracleComp (flatSpec Coordinate Middle) Result)
    (queries : Nat) (bounded : IsTotalQueryBound client queries)
    (cache : (flatSpec Coordinate Middle).QueryCache) :
    Pr{let table ← $ᵗ (Coordinate → Middle)}[
      freshBadQuery client cache table (Hit initial windows)] ≤
      queries * (((capacity initial + windowCount : Nat) : ℝ≥0∞) / (2 : ℝ≥0∞)^256) :=
  prEvent_freshBadQuery_le client queries bounded cache (Hit initial windows) _
    (resample_le initial windows stable windowCount windowBound)

/-- A concrete prefix through the first target query is invariant under
resampling. This specialization includes the current query input. -/
theorem prefix_bound (initial : List Bytes) (inputBytes : Coordinate → Bytes) (bound : Nat)
    (lengthBound : ∀ input, (inputBytes input).length ≤ bound)
    (client : OracleComp (flatSpec Coordinate Middle) Result)
    (queries : Nat) (bounded : IsTotalQueryBound client queries)
    (cache : (flatSpec Coordinate Middle).QueryCache) :
    Pr{let table ← $ᵗ (Coordinate → Middle)}[
      freshBadQuery client cache table (Hit initial (fun target answers =>
        (PastInputPrediction.through target (tableQueryLog client answers)).map inputBytes))] ≤
      queries * (((capacity initial + queries * (bound + 1 - 32) : Nat) : ℝ≥0∞) /
        (2 : ℝ≥0∞)^256) := by
  apply fresh_bound
  · intro target table value
    rw [PastInputPrediction.through_resample]
  · intro target table
    refine (capacity_le _ bound ?_).trans ?_
    · intro input member
      obtain ⟨label, _, rfl⟩ := List.mem_map.mp member
      exact lengthBound label
    · rw [List.length_map]
      exact Nat.mul_le_mul_right _ ((PastInputPrediction.through_length target _).trans
        (PastInputPrediction.log_length client table queries bounded))
  · exact bounded

end Coordinate
end PQSBImprove.Security.FreshCoordinateWindows
