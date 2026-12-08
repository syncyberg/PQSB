/- Exact finite first-success laws for independent draws. These statements
retain exhaustion and explicitly separate independent fresh draws from the
production signer's deterministic nonce enumeration and possible prequeries.
The source acceptance predicate may include first tag planning and zero-key
rejection; uniqueness alone is never used as a distributional assumption. -/
import PQSBImprove.Security.KeySampling
import VCVio.Algorithms.FirstSuccess.Basic
import VCVio.OracleComp.EvalDist.Sum

namespace PQSBImprove.Security.FirstSuccess
open OracleComp OracleSpec VCVio.Algorithms.FirstSuccess
open scoped ENNReal

variable {Draw Result : Type} [Fintype Draw]

def Picked (event : Result → Prop) : Option Result → Prop
  | none => False
  | some result => event result

noncomputable def failure (sample : ProbComp Draw) (accept : Draw → Option Result) : ℝ≥0∞ :=
  Pr{let draw ← sample}[accept draw = none]

/-- Common mass multiplier for bounded first-success release. -/
noncomputable def weight (reject : ℝ≥0∞) : Nat → ℝ≥0∞
  | 0 => 0
  | count + 1 => 1 + reject * weight reject count

/-- The exact first-step law includes the rejection probability, without
conditioning it away or assuming all attempts succeed. -/
theorem step_event (sample : ProbComp Draw) (accept : Draw → Option Result)
    (event : Result → Prop) (count : Nat) :
    Pr{let result ← runWith sample accept (count + 1)}[Picked event result] =
      Pr{let draw ← sample}[Picked event (accept draw)] +
      failure sample accept * Pr{let result ← runWith sample accept count}[Picked event result] := by
  classical
  rw [runWith_succ, prEvent_bind_eq_sum_fintype]
  rw [prEvent_eq_tsum_ite sample (fun draw => Picked event (accept draw)), tsum_fintype]
  rw [failure, prEvent_eq_tsum_ite sample (fun draw => accept draw = none), tsum_fintype]
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro draw _
  cases accepted : accept draw with
  | none => simp [Picked]
  | some result =>
    simp only [Option.some_ne_none, ↓reduceIte, zero_mul, add_zero, Picked]
    rw [prEvent_pure]
    by_cases good : event result <;> simp [Picked, good]

/-- Every released event has exactly the same finite geometric multiplier.
This is a distribution identity, not just a success-probability bound. -/
theorem event_mass (sample : ProbComp Draw) (accept : Draw → Option Result)
    (event : Result → Prop) (count : Nat) :
    Pr{let result ← runWith sample accept count}[Picked event result] =
      weight (failure sample accept) count * Pr{let draw ← sample}[Picked event (accept draw)] := by
  induction count with
  | zero => simp [runWith, Picked, weight]
  | succ count ih =>
    rw [step_event, ih, weight]
    ring

/-- Exhaustion remains a genuine outcome with its exact probability. -/
theorem exhaustion_mass (sample : ProbComp Draw) (accept : Draw → Option Result) (count : Nat) :
    Pr{let result ← runWith sample accept count}[result = none] = (failure sample accept) ^ count := by
  classical
  have failSum := prEvent_eq_tsum_ite sample (fun draw => accept draw = none)
  rw [tsum_fintype] at failSum
  induction count with
  | zero => simp [runWith]
  | succ count ih =>
    rw [runWith_succ, prEvent_bind_eq_sum_fintype]
    rw [pow_succ, failure, prEvent_eq_tsum_ite sample (fun draw => accept draw = none), tsum_fintype]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro draw _
    cases accepted : accept draw with
    | none => simp [ih, failure, failSum, mul_comm]
    | some result => simp

theorem weight_le_count (reject : ℝ≥0∞) (bounded : reject ≤ 1) (count : Nat) :
    weight reject count ≤ count := by
  induction count with
  | zero => simp [weight]
  | succ count ih =>
    calc weight reject (count + 1) = 1 + reject * weight reject count := rfl
      _ ≤ 1 + 1 * count := add_le_add le_rfl (mul_le_mul bounded ih (by positivity) (by positivity))
      _ = ((count + 1 : Nat) : ℝ≥0∞) := by simp [Nat.cast_add, add_comm]

theorem weight_pos (reject : ℝ≥0∞) {count : Nat} (positive : 0 < count) :
    0 < weight reject count := by
  cases count with
  | zero => omega
  | succ count => exact lt_of_lt_of_le (by simp) (le_add_right le_rfl)

/-- Conditional on release, finite first-success search has the exact
one-draw conditional event law. This does not apply to already queried or
correlated draws without a separate coupling. -/
theorem conditional_event (sample : ProbComp Draw) (accept : Draw → Option Result)
    (event : Result → Prop) {count : Nat} (positive : 0 < count) :
    Pr{let result ← runWith sample accept count}[Picked event result] /
        Pr{let result ← runWith sample accept count}[result.isSome] =
      Pr{let draw ← sample}[Picked event (accept draw)] /
        Pr{let draw ← sample}[(accept draw).isSome] := by
  have pickedSome : Picked (fun _ : Result => True) = (fun result => result.isSome = true) := by
    funext result
    apply propext
    cases result <;> simp [Picked]
  have mass := event_mass sample accept (fun _ => True) count
  simp only [pickedSome] at mass
  rw [event_mass, mass]
  have finiteWeight : weight (failure sample accept) count ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp) (weight_le_count _ (prEvent_le_one _) count)
  exact ENNReal.mul_div_mul_left _ _ (ne_of_gt (weight_pos _ positive)) finiteWeight

omit [Fintype Draw] in
/-- The pinned pure indexed loop is exactly the first successful original
position. No uniform-nonce distribution is used by this identity. -/
theorem indexed_output (accept : Draw → Option Result) (count : Nat) (draws : Fin count → Draw) :
    (indexed (m := Id) accept count draws).output = (List.ofFn draws).findSome? accept := by
  induction count with
  | zero => rfl
  | succ count ih =>
    rw [indexed_id_succ, List.ofFn_succ]
    cases accepted : accept (draws 0) with
    | none => simpa [accepted, List.findSome?_cons] using ih (fun index => draws index.succ)
    | some result => simp [accepted, VCVio.Algorithms.FirstSuccess.Result.output]

omit [Fintype Draw] in
theorem cons_bijective (count : Nat) :
    Function.Bijective (Function.uncurry (@Fin.cons count (fun _ => Draw))) := by
  constructor
  · rintro ⟨left, tail⟩ ⟨right, rest⟩ equal
    have head := congrFun equal 0
    have tails : tail = rest := funext fun index => congrFun equal index.succ
    exact Prod.ext head tails
  · intro draws
    exact ⟨(draws 0, fun index => draws index.succ), by
      funext index
      cases index using Fin.cases <;> rfl⟩

omit [Fintype Draw] in
/-- A uniformly sampled complete table read in a fixed deterministic order
has exactly the independent-draw indexed law, including attempt number and
the consumed prefix. No randomization of the order or nonce is required. -/
theorem uniform_table_indexed [SampleableType Draw] (accept : Draw → Option Result)
    (count : Nat) (event : VCVio.Algorithms.FirstSuccess.Result Draw Result → Prop) :
    Pr{let table ← $ᵗ (Fin count → Draw)}[event (indexed (m := Id) accept count table)] =
      Pr{let result ← indexed accept count (fun _ => $ᵗ Draw)}[event result] := by
  induction count generalizing event with
  | zero =>
    change Pr{let _ ← $ᵗ (Fin 0 → Draw)}[event (.exhausted [])] = prEvent (pure (event (.exhausted [])))
    simpa only [map_eq_bind_pure_comp, Function.comp_def] using
      (OracleComp.prEvent_bind_const ($ᵗ (Fin 0 → Draw)) (pure (event (.exhausted []))))
  | succ count ih =>
    rw [← SampleableType.prEvent_uniformSample_pair_of_bijective (cons_bijective count)
      (fun table : Fin (count + 1) → Draw => event (indexed (m := Id) accept (count + 1) table))]
    simp only [indexed_id_succ, Fin.cons_zero, Fin.cons_succ]
    rw [indexed]
    simp only [prEvent_norm]
    apply OracleComp.prEvent_bind_congr_of_support
    intro draw _
    cases accepted : accept draw with
    | some result =>
      simpa only [map_eq_bind_pure_comp, Function.comp_def, pure_bind] using
        (OracleComp.prEvent_bind_const ($ᵗ (Fin count → Draw))
          (pure (event (.success result 1 [draw]))))
    | none =>
      simpa only [accepted, prEvent_norm] using
        ih (fun result => event (result.prepend draw))

/-- Exact released-event mass for a fixed-order scan of a uniform table. -/
theorem uniform_table_event [SampleableType Draw] (accept : Draw → Option Result)
    (count : Nat) (event : Result → Prop) :
    Pr{let table ← $ᵗ (Fin count → Draw)}[Picked event (indexed (m := Id) accept count table).output] =
      weight (failure ($ᵗ Draw) accept) count * Pr{let draw ← $ᵗ Draw}[Picked event (accept draw)] := by
  rw [uniform_table_indexed accept count (fun result => Picked event result.output)]
  rw [← event_mass ($ᵗ Draw) accept event count]
  rw [runWith_eq_output_indexed]
  simp only [prEvent_map]

end PQSBImprove.Security.FirstSuccess
