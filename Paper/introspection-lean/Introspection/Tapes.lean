import Introspection.Accounting

/-! Exact finite expectation for the two outcomes of each private Bernoulli
    trial. No geometric distribution, infinite list, or termination assumption. -/
namespace Introspection.Tapes

structure Stop where
  marked : Bool
  length : Nat

def advance (s : Stop) : Stop := {s with length := s.length+1}

def mean (p : ℝ) : Nat → (Stop → ℝ) → ℝ
  | 0, f => f ⟨false, 0⟩
  | b+1, f => p*f ⟨true,1⟩ + (1-p)*mean p b (fun s => f (advance s))

theorem mean_const (p c : ℝ) (B : Nat) : mean p B (fun _ => c) = c := by
  induction B with
  | zero => rfl
  | succ b ih => simp only [mean,ih]; ring

theorem mean_add (p : ℝ) (B : Nat) (f g : Stop → ℝ) :
    mean p B (fun s => f s + g s) = mean p B f + mean p B g := by
  induction B generalizing f g with
  | zero => rfl
  | succ b ih =>
    simp only [mean]
    rw [ih (fun s => f (advance s)) (fun s => g (advance s))]
    ring

theorem mean_mul (p c : ℝ) (B : Nat) (f : Stop → ℝ) :
    mean p B (fun s => c*f s) = c * mean p B f := by
  induction B generalizing f with
  | zero => rfl
  | succ b ih => simp only [mean, ih (fun s => f (advance s))]; ring

theorem mean_mono (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (B : Nat)
    (f g : Stop → ℝ) (h : ∀ s, f s ≤ g s) : mean p B f ≤ mean p B g := by
  induction B generalizing f g with
  | zero => exact h _
  | succ b ih =>
    exact add_le_add (mul_le_mul_of_nonneg_left (h _) hp)
      (mul_le_mul_of_nonneg_left (ih _ _ (fun s => h (advance s))) (sub_nonneg.mpr hp'))

/-- The deterministic length field is the number of retained attempts. -/
theorem mean_length (p : ℝ) (B : Nat) :
    mean p B (fun s => (s.length : ℝ)) = expectedTries p B := by
  induction B with
  | zero => rfl
  | succ b ih =>
    simp only [mean,expectedTries,advance,Nat.cast_add,Nat.cast_one]
    rw [mean_add p b (fun s => (s.length : ℝ)) (fun _ => 1),mean_const,ih]
    ring

theorem mean_length_le (D : ℝ) (hD : 1 ≤ D) (B : Nat) :
    mean (1/D) B (fun s => (s.length : ℝ)) ≤ D :=
  (mean_length _ _).le.trans (expectedTries_bound D hD B)

/-- An unmarked slot contributes zero same-slot comparisons. -/
def sameCount (s : Stop) : ℝ := if s.marked then (s.length - 1 : Nat) else 0

theorem mean_same_le (D : ℝ) (hD : 1 ≤ D) (B : Nat) :
    mean (1/D) B sameCount ≤ D-1 := by
  have hd : 0 < D := by linarith
  have hp : 0 ≤ 1/D := by positivity
  have hp' : 1/D ≤ 1 := (div_le_one hd).mpr hD
  cases B with
  | zero => simpa [mean,sameCount] using sub_nonneg.mpr hD
  | succ b =>
    simp only [mean]
    have h : mean (1/D) b (fun s => sameCount (advance s)) ≤ D := by
      refine (mean_mono _ hp hp' b _ (fun s => (s.length : ℝ)) ?_).trans (mean_length_le D hD b)
      intro s
      simp [sameCount,advance]
      split <;> first | rfl | positivity
    have hzero : sameCount ⟨true,1⟩ = 0 := by simp [sameCount]
    rw [hzero,mul_zero,zero_add]
    calc
      _ ≤ (1-1/D)*D := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hp')
      _ = D-1 := by rw [sub_mul,one_mul,div_mul_cancel₀ _ hd.ne']

theorem timeout (p : ℝ) (B : Nat) :
    mean p B (fun s => if s.marked then 0 else 1) = (1-p)^B := by
  induction B with
  | zero => simp [mean]
  | succ b ih =>
    simp only [mean,advance,ite_true,mul_zero,zero_add]
    change (1-p) * mean p b (fun s => if s.marked then 0 else 1) = (1-p)^(b+1)
    rw [ih,pow_succ']

end Introspection.Tapes
