import Introspection.CollisionTrace
import Mathlib.Data.Fintype.BigOperators

namespace Introspection.StoppingLaw
open CollisionBound Tapes CollisionTrace Independent OracleComp OracleSpec
open scoped ENNReal

noncomputable def avg [Fintype A] (game : ProbComp A) (f : A → ℝ) : ℝ :=
  ∑ a, weight game a * f a

theorem weight_sum [Fintype A] (game : ProbComp A) : ∑ a, weight game a = 1 := by
  classical
  have h := mass_eq_probability game (fun _ => True)
  simpa [mass] using h

theorem avg_const [Fintype A] (game : ProbComp A) (x : ℝ) : avg game (fun _ => x) = x := by
  simp [avg,← Finset.sum_mul,weight_sum]

theorem avg_bind_event [Fintype A] (game : ProbComp A) (next : A → ProbComp X) (p : X → Prop) :
    (Pr{let x ← game >>= next}[p x]).toReal =
      avg game (fun a => (Pr{let x ← next a}[p x]).toReal) := by
  classical
  rw [prEvent_bind_eq_tsum,tsum_fintype,ENNReal.toReal_sum]
  · simp [avg,weight,ENNReal.toReal_mul]
  · intro i _
    exact (ENNReal.mul_ne_top ((prEvent_le_one _).trans_lt ENNReal.one_lt_top).ne
      ((prEvent_le_one _).trans_lt ENNReal.one_lt_top).ne)

theorem avg_bind [Fintype A] [Fintype X] (game : ProbComp A) (next : A → ProbComp X) (f : X → ℝ) :
    avg (game >>= next) f = avg game (fun a => avg (next a) f) := by
  classical
  unfold avg
  simp only [weight,avg_bind_event,avg,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

theorem avg_pure [Fintype A] (a : A) (f : A → ℝ) : avg (pure a) f = f a := by
  classical
  unfold avg weight
  simp only [prEvent_pure]
  simp [ite_mul,apply_ite ENNReal.toReal]

theorem avg_mono [Fintype A] (game : ProbComp A) (f g : A → ℝ) (h : ∀ a, f a ≤ g a) :
    avg game f ≤ avg game g := Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) ENNReal.toReal_nonneg

theorem avg_draw_succ [Fintype A] (game : ProbComp A) (n : Nat) (f : (Fin (n+1) → A) → ℝ) :
    avg (draws game (n+1)) f =
      avg game (fun a => avg (draws game n) (fun v => f (Fin.cons a v))) := by
  simp only [draws,avg_bind,avg_pure]

theorem avg_digit [NeZero D] (a b : ℝ) :
    avg ($ᵗ Fin D) (fun d => if d = 0 then a else b) = (1/(D:ℝ))*a + (1-1/D)*b := by
  classical
  obtain ⟨t,he⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne D)
  subst D
  simp only [avg,weight,SampleableType.prEvent_uniformSample_eq_singleton,Fintype.card_fin,
    ENNReal.toReal_inv,ENNReal.toReal_natCast,Fin.sum_univ_succ,ite_true,Fin.succ_ne_zero,ite_false,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  have ht : (t:ℝ)+1 ≠ 0 := by positivity
  field_simp
  push_cast
  ring

def asStop [NeZero D] (v : Fin B → Fin D) := stop (List.ofFn fun t => decide (v t = 0))

theorem avg_stop [NeZero D] (B : Nat) (f : Stop → ℝ) :
    avg (draws ($ᵗ Fin D) B) (fun row => f (asStop row)) = mean (1/(D:ℝ)) B f := by
  induction B generalizing f with
  | zero => simp [draws,avg_pure,mean,asStop,stop]
  | succ B ih =>
    rw [avg_draw_succ]
    have h (d : Fin D) : avg (draws ($ᵗ Fin D) B) (fun v => f (asStop (Fin.cons d v))) =
        if d = 0 then f ⟨true,1⟩ else mean (1/(D:ℝ)) B (fun s => f (advance s)) := by
      by_cases hd : d = 0
      · simp [asStop,List.ofFn_succ,hd,stop,avg_const]
      · simpa [asStop,List.ofFn_succ,hd,stop] using ih (fun s => f (advance s))
    simp_rw [h]
    exact avg_digit _ _

theorem avg_profiles [NeZero D] (B k : Nat) (f : (Fin k → Stop) → ℝ) :
    avg (draws (draws ($ᵗ Fin D) B) k) (fun v => f (fun i => asStop (v i))) =
      profiles (1/(D:ℝ)) B k f := by
  induction k with
  | zero =>
    rw [draws,avg_pure,profiles]
    congr 1; funext i; exact Fin.elim0 i
  | succ k ih =>
    rw [avg_draw_succ,profiles]
    have h (d : Fin B → Fin D) (vs : Fin k → Fin B → Fin D) :
        (fun i => asStop ((Fin.cons d vs : Fin (k+1) → Fin B → Fin D) i)) = Fin.cons (asStop d) (fun i => asStop (vs i)) := by
      funext i; cases i using Fin.cases <;> rfl
    simp_rw [h]
    rw [← avg_stop B (fun s => profiles (1/(D:ℝ)) B k (fun v => f (Fin.cons s v)))]
    congr 1
    funext d
    exact ih (fun v => f (Fin.cons (asStop d) v))

end Introspection.StoppingLaw
