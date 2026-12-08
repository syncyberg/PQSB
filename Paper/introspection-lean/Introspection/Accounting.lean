import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.GCongr
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Introspection
open scoped BigOperators

section FiniteMass
variable {Ω : Type} [Fintype Ω]

/-- Event mass of a finite weighted experiment. Weights can be real and nonuniform. -/
noncomputable def mass (w : Ω → ℝ) (e : Ω → Prop) : ℝ := by
  classical exact ∑ x, if e x then w x else 0

theorem mass_mono (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x) {a b : Ω → Prop}
    (h : ∀ x, a x → b x) : mass w a ≤ mass w b := by
  classical
  apply Finset.sum_le_sum
  intro x _
  by_cases ha : a x
  · simp [ha,h x ha]
  · simp [ha]; split <;> simp_all

theorem mass_or_le (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x) (a b : Ω → Prop) :
    mass w (fun x => a x ∨ b x) ≤ mass w a + mass w b := by
  classical
  unfold mass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  by_cases ha : a x <;> by_cases hb : b x <;> simp [ha,hb,hw]

/-- A pathwise coupling charges a real win only once, even if both bad events hold. -/
theorem split_real_win (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x)
    (realWin simWin coll hit fresh : Ω → Prop)
    (coupling : ∀ x, ¬ coll x → ¬ hit x → realWin x → simWin x) :
    mass w realWin ≤ mass w (fun x => simWin x ∧ ¬ fresh x ∧ ¬ coll x) +
      mass w (fun x => hit x ∨ fresh x) + mass w coll := by
  classical
  let reused := fun x => simWin x ∧ ¬ fresh x ∧ ¬ coll x
  let extracted := fun x => hit x ∨ fresh x
  calc
    _ ≤ mass w (fun x => (reused x ∨ extracted x) ∨ coll x) := by
      apply mass_mono w hw
      intro x hx
      by_cases hc : coll x
      · exact Or.inr hc
      by_cases hh : hit x
      · exact Or.inl (Or.inr (Or.inl hh))
      by_cases hf : fresh x
      · exact Or.inl (Or.inr (Or.inr hf))
      exact Or.inl (Or.inl ⟨coupling x hc hh hx,hf,hc⟩)
    _ ≤ _ := (mass_or_le w hw _ _).trans
      (add_le_add_left (mass_or_le w hw reused extracted) _)

/-- The index guessing loss holds for any joint law of the slot events,
    as long as the challenge index is sampled independently. -/
theorem slot_guess {k : ℕ} (hk : 0 < k) (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x)
    (bad : Fin k → Ω → Prop) :
    mass w (fun x => ∃ i, bad i x) ≤
      (k : ℝ) * ((∑ i, mass w (bad i)) / k) := by
  classical
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [mul_comm (k : ℝ), div_mul_cancel₀ _ hk']
  unfold mass
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : ∃ i, bad i x
  · rw [ite_eq_left hx]
    obtain ⟨i,hi⟩ := hx
    have pos := Finset.single_le_sum
      (f := fun i : Fin k => if bad i x then w x else 0)
      (fun i _ => by split <;> simp_all) (Finset.mem_univ i)
    simpa [hi] using pos
  · simp [show ∀ i, ¬bad i x from fun i hi => hx ⟨i,hi⟩]

end FiniteMass

/-- Expected retained attempts for a capped Bernoulli tape, including its
    first passing attempt when there is one. -/
def expectedTries (p : ℝ) : ℕ → ℝ
  | 0 => 0
  | b+1 => 1 + (1-p)*expectedTries p b

theorem expectedTries_bound (D : ℝ) (hD : 1 ≤ D) (B : ℕ) :
    expectedTries (1/D) B ≤ D := by
  have hd : 0 < D := by linarith
  have hp : 0 ≤ 1 - 1/D := sub_nonneg.mpr ((div_le_one hd).2 hD)
  induction B with
  | zero => simp [expectedTries]; linarith
  | succ b ih =>
    calc
      expectedTries (1/D) (b+1) ≤ 1+(1-1/D)*D := by
        exact add_le_add_right (mul_le_mul_of_nonneg_left ih hp) 1
      _ = D := by rw [sub_mul, one_mul, div_mul_cancel₀ _ hd.ne']; ring

/-- Simplification of the three concrete losses. The nonce term is rounded
    only after keeping it separate from the base signature advantage. -/
theorem simplify_losses (k D e a b c A : ℝ) (hk : 1 ≤ k) (hD : 1 ≤ D)
    (he : 0 ≤ e) (ha : a ≤ A) (hb : b ≤ A) (hc : c ≤ A) :
    k*a + k*(D-1)*(b+e) + k*(k-1)*D*c ≤ k^2*D*A + k*D*e := by
  have k0 : 0 ≤ k := by linarith
  have d0 : 0 ≤ D := by linarith
  calc
    _ ≤ k*A + k*(D-1)*(A+e) + k*(k-1)*D*A := by
      gcongr
    _ = k^2*D*A + k*D*e - k*e := by ring
    _ ≤ _ := sub_le_self _ (mul_nonneg k0 he)

end Introspection
