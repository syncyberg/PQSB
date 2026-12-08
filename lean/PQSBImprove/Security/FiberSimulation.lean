/- A finite simulation-density lemma for selecting a public assignment and
then sampling its complete accepted challenge fiber. The fiber sizes are
explicit proved inputs; this module does not assume the desired protocol
soundness or identify a source signer with the simulator. -/
import PQSBImprove.Security.FirstSuccess

namespace PQSBImprove.Security.FiberSimulation
open OracleComp OracleSpec
open scoped ENNReal

variable {Index : Type} {Fiber : Index → Type}
  [Fintype Index] [Nonempty Index] [∀ index, Fintype (Fiber index)]
  [∀ index, Nonempty (Fiber index)]

private instance sigmaNonempty : Nonempty (Sigma Fiber) :=
  ⟨⟨Classical.arbitrary Index, Classical.arbitrary (Fiber (Classical.arbitrary Index))⟩⟩

@[instance_reducible] noncomputable def indexSampler : SampleableType Index := SampleableType.ofFintype Index
@[instance_reducible] noncomputable def fiberSampler (index : Index) : SampleableType (Fiber index) :=
  SampleableType.ofFintype (Fiber index)
@[instance_reducible] noncomputable def totalSampler : SampleableType (Sigma Fiber) := SampleableType.ofFintype (Sigma Fiber)

attribute [local instance] indexSampler fiberSampler totalSampler

/-- Uniform public label followed by a uniform accepted challenge for that
label. Payloads and challenges can both be retained in the dependent fiber. -/
noncomputable def simulate : ProbComp (Sigma Fiber) := do
  let index ← @uniformSample Index indexSampler
  let value ← @uniformSample (Fiber index) (fiberSampler index)
  pure ⟨index, value⟩

/-- Exact point mass of the two-stage simulator, including the chosen label. -/
theorem simulate_point (target : Sigma Fiber) :
    Pr{let result ← simulate (Fiber := Fiber)}[result = target] =
      (Fintype.card Index : ℝ≥0∞)⁻¹ * (Fintype.card (Fiber target.1) : ℝ≥0∞)⁻¹ := by
  classical
  unfold simulate
  rw [prEvent_bind_eq_sum_fintype]
  rw [Finset.sum_eq_single target.1]
  · simp only [prEvent_norm]
    have equal : ∀ value : Fiber target.1, (⟨target.1, value⟩ : Sigma Fiber) = target ↔ value = target.2 := by
      intro value
      cases target
      simp
    simp only [equal]
    simp only [SampleableType.prEvent_uniformSample_eq_singleton]
  · intro index _ different
    have impossible : ∀ value : Fiber index, (⟨index, value⟩ : Sigma Fiber) ≠ target := by
      intro value equal
      exact different (congrArg Sigma.fst equal)
    simp only [prEvent_norm]
    rw [prEvent_eq_zero_of_forall_not _ _ impossible, mul_zero]
  · simp

omit [Nonempty Index] [∀ index, Nonempty (Fiber index)] in
/-- The common lower fiber bound controls the total number of accepted
labeled challenges. Empty-label edge cases are excluded by actual nonemptiness. -/
theorem total_card_lower (lower : Nat)
    (bounded : ∀ index, lower ≤ Fintype.card (Fiber index)) :
    Fintype.card Index * lower ≤ Fintype.card (Sigma Fiber) := by
  rw [Fintype.card_sigma]
  calc _ = ∑ _index : Index, lower := by simp
    _ ≤ _ := Finset.sum_le_sum (fun index _ => bounded index)

/-- Uniform joint selection is dominated pointwise by the assignment-first
simulator whenever every fiber lies between the same positive count bounds. -/
theorem point_domination (lower upper : Nat) (positive : 0 < lower)
    (lowerBound : ∀ index, lower ≤ Fintype.card (Fiber index))
    (upperBound : ∀ index, Fintype.card (Fiber index) ≤ upper) (target : Sigma Fiber) :
    Pr{let result ← @uniformSample (Sigma Fiber) totalSampler}[result = target] ≤
      ((upper : ℝ≥0∞) / lower) * Pr{let result ← simulate (Fiber := Fiber)}[result = target] := by
  simp only [SampleableType.prEvent_uniformSample_eq_singleton, simulate_point]
  have fiberPositive : 0 < (Fintype.card (Fiber target.1) : ℝ≥0∞) := by exact_mod_cast Fintype.card_pos
  have totalLower : (Fintype.card Index : ℝ≥0∞) * lower ≤ Fintype.card (Sigma Fiber) := by
    exact_mod_cast total_card_lower lower lowerBound
  have targetUpper : (Fintype.card (Fiber target.1) : ℝ≥0∞) ≤ upper := by
    exact_mod_cast upperBound target.1
  have targetRatio : 1 ≤ (upper : ℝ≥0∞) / Fintype.card (Fiber target.1) :=
    (ENNReal.le_div_iff_mul_le (Or.inl (ne_of_gt fiberPositive)) (by simp)).mpr (by simpa using targetUpper)
  calc
    _ ≤ ((Fintype.card Index : ℝ≥0∞) * lower)⁻¹ := ENNReal.inv_le_inv.mpr totalLower
    _ = (Fintype.card Index : ℝ≥0∞)⁻¹ * (lower : ℝ≥0∞)⁻¹ :=
      ENNReal.mul_inv (by simp) (Or.inr (by exact_mod_cast Nat.ne_of_gt positive))
    _ ≤ ((Fintype.card Index : ℝ≥0∞)⁻¹ * (lower : ℝ≥0∞)⁻¹) *
        ((upper : ℝ≥0∞) / Fintype.card (Fiber target.1)) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left targetRatio
        (show 0 ≤ (Fintype.card Index : ℝ≥0∞)⁻¹ * (lower : ℝ≥0∞)⁻¹ from zero_le)
    _ = _ := by simp only [div_eq_mul_inv]; ring

/-- Pointwise density control extends to every event, retaining both the
public assignment and the original full challenge/payload fiber element. -/
theorem event_domination (lower upper : Nat) (positive : 0 < lower)
    (lowerBound : ∀ index, lower ≤ Fintype.card (Fiber index))
    (upperBound : ∀ index, Fintype.card (Fiber index) ≤ upper) (event : Sigma Fiber → Prop) :
    Pr{let result ← @uniformSample (Sigma Fiber) totalSampler}[event result] ≤
      ((upper : ℝ≥0∞) / lower) * Pr{let result ← simulate (Fiber := Fiber)}[event result] := by
  classical
  rw [prEvent_eq_tsum_ite, prEvent_eq_tsum_ite, tsum_fintype, tsum_fintype, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro target _
  split
  next accepted =>
    exact point_domination lower upper positive lowerBound upperBound target
  next rejected => simp

end PQSBImprove.Security.FiberSimulation
