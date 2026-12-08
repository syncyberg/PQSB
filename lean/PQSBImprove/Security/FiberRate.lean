/- Unnormalized finite-fiber simulation. A uniform ambient draw matching
a labelled fiber event is dominated by the public-label/conditional-fiber
sampler times the public upper fiber count. This avoids paying the ratio of
fiber sizes twice when a geometric simulator uses a lower success rate. -/
import PQSBImprove.Security.FiberSimulation

namespace PQSBImprove.Security.FiberRate
open OracleComp OracleSpec
open scoped ENNReal

variable {Ambient Index : Type} {Fiber : Index → Type}
  [Fintype Ambient] [SampleableType Ambient] [Fintype Index] [Nonempty Index]
  [∀ index, Fintype (Fiber index)] [∀ index, Nonempty (Fiber index)]

theorem point_le (upper : Nat) (bounded : ∀ index, Fintype.card (Fiber index) ≤ upper)
    (erase : Sigma Fiber → Ambient) (target : Sigma Fiber) :
    Pr{let value ← $ᵗ Ambient}[value = erase target] ≤
      ((Fintype.card Index : ℝ≥0∞) * upper / Fintype.card Ambient) *
        Pr{let result ← FiberSimulation.simulate (Fiber := Fiber)}[result = target] := by
  rw [SampleableType.prEvent_uniformSample_eq_singleton, FiberSimulation.simulate_point]
  have fiberPositive : 0 < (Fintype.card (Fiber target.1) : ℝ≥0∞) := by exact_mod_cast Fintype.card_pos
  have ratio : 1 ≤ (upper : ℝ≥0∞) / Fintype.card (Fiber target.1) :=
    (ENNReal.le_div_iff_mul_le (Or.inl (ne_of_gt fiberPositive)) (by simp)).mpr
      (by simpa using (show (Fintype.card (Fiber target.1) : ℝ≥0∞) ≤ upper by exact_mod_cast bounded target.1))
  have cancel : (Fintype.card Index : ℝ≥0∞) * (Fintype.card Index : ℝ≥0∞)⁻¹ = 1 :=
    ENNReal.mul_inv_cancel (by exact_mod_cast Fintype.card_ne_zero) (by simp)
  calc
    _ ≤ (Fintype.card Ambient : ℝ≥0∞)⁻¹ * ((upper : ℝ≥0∞) / Fintype.card (Fiber target.1)) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left ratio
        (show 0 ≤ (Fintype.card Ambient : ℝ≥0∞)⁻¹ from zero_le)
    _ = ((Fintype.card Index : ℝ≥0∞) * (Fintype.card Index : ℝ≥0∞)⁻¹) *
        ((Fintype.card Ambient : ℝ≥0∞)⁻¹ * ((upper : ℝ≥0∞) / Fintype.card (Fiber target.1))) := by rw [cancel, one_mul]
    _ = _ := by simp only [div_eq_mul_inv]; ring

/-- The event retains the entire labelled payload/challenge element. The
upper bound requires no disjointness; source success lower bounds use the
separately proved unique-assignment/disjoint-fiber refinement. -/
theorem event_le (upper : Nat) (bounded : ∀ index, Fintype.card (Fiber index) ≤ upper)
    (erase : Sigma Fiber → Ambient) (event : Sigma Fiber → Prop) :
    Pr{let value ← $ᵗ Ambient}[∃ result : Sigma Fiber, value = erase result ∧ event result] ≤
      ((Fintype.card Index : ℝ≥0∞) * upper / Fintype.card Ambient) *
        Pr{let result ← FiberSimulation.simulate (Fiber := Fiber)}[event result] := by
  classical
  refine (prEvent_exists_le ($ᵗ Ambient) (fun result value => value = erase result ∧ event result)).trans ?_
  rw [prEvent_eq_tsum_ite (FiberSimulation.simulate (Fiber := Fiber)) event, tsum_fintype, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro target _
  by_cases occurs : event target
  · simp only [occurs, and_true, ↓reduceIte]
    exact point_le upper bounded erase target
  · simp [occurs]

end PQSBImprove.Security.FiberRate
