import Introspection.Tapes
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace Introspection.Tapes
open scoped BigOperators

/-- Independent stopped tapes for the k slots. -/
def profiles (p : ℝ) (B : Nat) : (k : Nat) → ((Fin k → Stop) → ℝ) → ℝ
  | 0, f => f Fin.elim0
  | k+1, f => mean p B (fun s => profiles p B k (fun v => f (Fin.cons s v)))

theorem profiles_const (p c : ℝ) (B k : Nat) :
    profiles p B k (fun _ => c) = c := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [profiles,ih,mean_const]

theorem profiles_add (p : ℝ) (B k : Nat) (f g : (Fin k → Stop) → ℝ) :
    profiles p B k (fun s => f s + g s) = profiles p B k f + profiles p B k g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [profiles]
    simp_rw [ih (fun v => f (Fin.cons _ v)) (fun v => g (Fin.cons _ v))]
    exact mean_add _ _ _ _

theorem profiles_mul (p c : ℝ) (B k : Nat) (f : (Fin k → Stop) → ℝ) :
    profiles p B k (fun s => c * f s) = c * profiles p B k f := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [profiles,ih,mean_mul]

theorem profiles_mono (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (B k : Nat)
    (f g : (Fin k → Stop) → ℝ) (h : ∀ s, f s ≤ g s) :
    profiles p B k f ≤ profiles p B k g := by
  induction k with
  | zero => exact h _
  | succ k ih => exact mean_mono p hp hp' B _ _ (fun s => ih _ _ (fun v => h (Fin.cons s v)))

theorem mean_mono_on (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (B : Nat)
    (f g : Stop → ℝ) (h : ∀ s, s.length ≤ B → f s ≤ g s) : mean p B f ≤ mean p B g := by
  induction B generalizing f g with
  | zero => exact h _ (by decide)
  | succ b ih =>
    apply add_le_add (mul_le_mul_of_nonneg_left (h _ (by simp)) hp)
    exact mul_le_mul_of_nonneg_left (ih _ _ (fun s hs => h (advance s) (Nat.succ_le_succ hs)))
      (sub_nonneg.mpr hp')

theorem profiles_mono_on (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (B k : Nat)
    (f g : (Fin k → Stop) → ℝ) (h : ∀ v, (∀ i, (v i).length ≤ B) → f v ≤ g v) :
    profiles p B k f ≤ profiles p B k g := by
  induction k with
  | zero => exact h _ (fun i => Fin.elim0 i)
  | succ k ih =>
    apply mean_mono_on _ hp hp' B
    intro s hs
    apply ih
    intro v hv
    apply h
    intro i
    cases i using Fin.cases with
    | zero => simpa using hs
    | succ i => simpa using hv i

theorem profiles_coord (p : ℝ) (B k : Nat) (i : Fin k) (f : Stop → ℝ) :
    profiles p B k (fun v => f (v i)) = mean p B f := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    cases i using Fin.cases with
    | zero => simp [profiles,profiles_const]
    | succ i => simp [profiles,ih,mean_const]

theorem profiles_sum (p : ℝ) (B k : Nat) {I : Type} (is : Finset I)
    (f : I → (Fin k → Stop) → ℝ) :
    profiles p B k (fun v => ∑ i ∈ is, f i v) = ∑ i ∈ is, profiles p B k (f i) := by
  classical
  induction is using Finset.induction_on with
  | empty => simp [profiles_const]
  | insert i is hi ih =>
    simp only [Finset.sum_insert hi,profiles_add,ih]

theorem mass_union {X : Type} [Fintype X] {I : Type} (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (is : Finset I) (test : I → X → Prop) :
    mass w (fun x => ∃ i ∈ is, test i x) ≤ ∑ i ∈ is, mass w (test i) := by
  classical
  unfold mass
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro x _
  by_cases h : ∃ i ∈ is, test i x
  · simp only [ite_eq_left h]
    obtain ⟨i,hi,ht⟩ := h
    have bound := Finset.single_le_sum (f := fun j => if test j x then w x else 0)
      (fun j _ => by split <;> simp_all) hi
    simpa [ht] using bound
  · rw [ite_eq_right h]
    exact Finset.sum_nonneg (fun i _ => by split <;> simp_all)

theorem mass_union_bound {X : Type} [Fintype X] {I : Type} (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (is : Finset I) (test : I → X → Prop) (a : ℝ) (h : ∀ i ∈ is, mass w (test i) ≤ a) :
    mass w (fun x => ∃ i ∈ is, test i x) ≤ is.card * a :=
  (mass_union w hw is test).trans (by simpa using Finset.sum_le_sum h)

def within (sig : X → Fin k → Nat → S) (v : Fin k → Stop) (i : Fin k) (x : X) : Prop :=
  (v i).marked = true ∧ ∃ t ∈ Finset.range ((v i).length-1),
    sig x i ((v i).length-1) = sig x i t

def between (sig : X → Fin k → Nat → S) (v : Fin k → Stop) (j : Fin k) (x : X) : Prop :=
  ∃ i ∈ Finset.univ.erase j, (v i).marked = true ∧
    ∃ t ∈ Finset.range (v j).length, sig x i ((v i).length-1) = sig x j t

def collision (sig : X → Fin k → Nat → S) (v : Fin k → Stop) (x : X) : Prop :=
  (∃ i ∈ Finset.univ, within sig v i x) ∨ (∃ j ∈ Finset.univ, between sig v j x)

/-- For fixed stopped positions, the only inputs to the probability estimate
    are ordinary two-attempt marginals on the independent signature tape. -/
theorem conditional_bound {X S : Type} [Fintype X] {k : Nat}
    (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (sig : X → Fin k → Nat → S) (v : Fin k → Stop)
    (a b : ℝ) (B : Nat) (hB : 0 < B) (hv : ∀ i, (v i).length ≤ B)
    (same : ∀ i t u, t < B → u < B → t ≠ u → mass w (fun x => sig x i t = sig x i u) ≤ a)
    (cross : ∀ i j t u, t < B → u < B → i ≠ j → mass w (fun x => sig x i t = sig x j u) ≤ b) :
    mass w (collision sig v) ≤
      (∑ i, a * sameCount (v i)) + ∑ j, ((k-1 : Nat) : ℝ)*b*(v j).length := by
  classical
  apply (mass_or_le w hw _ _).trans
  apply add_le_add
  · apply (mass_union w hw _ _).trans
    apply Finset.sum_le_sum
    intro i _
    change mass w (fun x => within sig v i x) ≤ _
    by_cases h : (v i).marked = true
    · simpa [within,h,sameCount,mul_comm] using mass_union_bound w hw
        (Finset.range ((v i).length-1)) (fun t x => sig x i ((v i).length-1) = sig x i t) a
        (fun t ht => by
          have hg := Finset.mem_range.mp ht
          have bound := hv i
          exact same _ _ _ (by omega) (by omega) (Nat.ne_of_gt hg))
    · simp [within,h,sameCount,mass]
  · apply (mass_union w hw _ _).trans
    apply Finset.sum_le_sum
    intro j _
    unfold between
    apply (mass_union w hw _ _).trans
    calc
      _ ≤ ∑ _i ∈ Finset.univ.erase j, ((v j).length : ℝ)*b := by
        apply Finset.sum_le_sum
        intro i hi
        apply (mass_mono w hw (fun _ hx => hx.2)).trans
        simpa using mass_union_bound w hw (Finset.range (v j).length)
          (fun t x => sig x i ((v i).length-1) = sig x j t) b
          (fun t ht => by
            have bound := hv i
            exact cross _ _ _ _ (by omega) (lt_of_lt_of_le (Finset.mem_range.mp ht) (hv j))
              (Finset.ne_of_mem_erase hi))
      _ = _ := by simp [Finset.card_erase_of_mem]; ring

/-- Claim 2's stopped-tape counting factor. Across-slot comparisons are charged
    to ordered slot pairs; discarded/discarded pairs carry no cost. -/
theorem schedule_bound {X S : Type} [Fintype X] {k : Nat} (B : Nat) (hB : 0 < B) (D : ℝ) (hD : 1 ≤ D)
    (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (sig : X → Fin k → Nat → S)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (same : ∀ i t u, t < B → u < B → t ≠ u → mass w (fun x => sig x i t = sig x i u) ≤ a)
    (cross : ∀ i j t u, t < B → u < B → i ≠ j → mass w (fun x => sig x i t = sig x j u) ≤ b) :
    profiles (1/D) B k (fun v => mass w (collision sig v)) ≤
      k*(D-1)*a + k*((k-1 : Nat) : ℝ)*D*b := by
  have hd : 0 < D := by linarith
  apply (profiles_mono_on _ (by positivity) ((div_le_one hd).2 hD) B k _ _
    (fun v hv => conditional_bound w hw sig v a b B hB hv same cross)).trans
  rw [profiles_add,profiles_sum,profiles_sum]
  simp_rw [profiles_mul,profiles_coord]
  have hcoord (i : Fin k) : profiles (1/D) B k (fun s => ((s i).length : ℝ)) =
      mean (1/D) B (fun s => (s.length : ℝ)) := profiles_coord (1/D) B k i (fun s => (s.length : ℝ))
  simp_rw [hcoord]
  have h1 := mean_same_le D hD B
  have h2 := mean_length_le D hD B
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  calc
    _ ≤ (k : ℝ) * (a * (D-1)) + k * (((k-1 : Nat) : ℝ) * b * D) := by gcongr
    _ = _ := by ring

end Introspection.Tapes
