import Introspection.Independent
import VCVio.EvalDist.ProbabilityBounds

/-! Probability lemmas for Corollary 1: scaled averaging over a common draw,
    marginals of independent draws, the product bound for a run of failed
    rounds, the geometric sum, and the two nonce bounds. -/
namespace Introspection.Retry
open OracleComp OracleSpec Independent MeasureTheory
open scoped ENNReal

section toolbox
variable {α β γ : Type}

theorem pr_bind_le_mul (mx : ProbComp α) (f g : α → ProbComp Prop) (C : ℝ≥0∞)
    (h : ∀ a ∈ support mx, prEvent (f a) ≤ C * prEvent (g a)) :
    prEvent (mx >>= f) ≤ C * prEvent (mx >>= g) := by
  rw [bind_eq_attach_bind mx f, bind_eq_attach_bind mx g]
  let : MeasurableSpace {a // MonadAttach.CanReturn mx a} := ⊤
  rw [prEvent_bind_of_discrete, prEvent_bind_of_discrete,
    ← lintegral_const_mul C Measurable.of_discrete]
  exact lintegral_mono fun a => h a.1 a.2

theorem pr_bind_congr (mx : ProbComp α) (f g : α → ProbComp Prop)
    (h : ∀ a ∈ support mx, prEvent (f a) = prEvent (g a)) :
    prEvent (mx >>= f) = prEvent (mx >>= g) := by
  rw [bind_eq_attach_bind mx f, bind_eq_attach_bind mx g]
  let : MeasurableSpace {a // MonadAttach.CanReturn mx a} := ⊤
  rw [prEvent_bind_of_discrete, prEvent_bind_of_discrete]
  exact lintegral_congr fun a => h a.1 a.2

theorem pr_bind_le (mx : ProbComp α) (f : α → ProbComp Prop) (ε : ℝ≥0∞)
    (h : ∀ a ∈ support mx, prEvent (f a) ≤ ε) : prEvent (mx >>= f) ≤ ε := by
  have := prEvent_bind_le_of_forall_le_of_support mx f id (ε := ε) (by simpa using h)
  simpa using this

/-- A comparison of continuation events up to a constant factor, on the
    possible outputs of a common draw, survives the draw. -/
theorem prEvent_bind_le_mul (mx : ProbComp α) (f : α → ProbComp β) (g : α → ProbComp γ)
    (p : β → Prop) (q : γ → Prop) (C : ℝ≥0∞)
    (h : ∀ a ∈ support mx, Pr{let y ← f a}[p y] ≤ C * Pr{let y ← g a}[q y]) :
    Pr{let y ← mx >>= f}[p y] ≤ C * Pr{let y ← mx >>= g}[q y] := by
  rw [map_bind,map_bind]
  exact pr_bind_le_mul mx _ _ C h

/-- An independent computation can be moved past three dependent draws. -/
theorem pr_swap3 {δ : Type} (mx : ProbComp α) (m1 : ProbComp β) (m2 : β → ProbComp γ)
    (m3 : β → γ → ProbComp δ) (f : α → β → γ → δ → ProbComp Prop) :
    prEvent (mx >>= fun a => m1 >>= fun b => m2 b >>= fun c => m3 b c >>= fun d => f a b c d) =
      prEvent (m1 >>= fun b => m2 b >>= fun c => m3 b c >>= fun d => mx >>= fun a => f a b c d) := by
  have h := prEvent_bind_bind_swap mx
    (m1 >>= fun b => m2 b >>= fun c => m3 b c >>= fun d => pure (b,c,d))
    (fun a z => f a z.1 z.2.1 z.2.2)
  simpa only [bind_assoc,pure_bind] using h

theorem EvalDistEq.pr {mx my : ProbComp Prop} (h : mx =ᵈ my) : prEvent mx = prEvent my := by
  simpa using h.prEvent_eq id

/-- The geometric series of the failure probability sums to at most `1/s`. -/
theorem geom_sum_le (s : ℝ≥0∞) (hs : s ≤ 1) (n : Nat) :
    ∑ j : Fin n, (1 - s) ^ (j : Nat) ≤ s⁻¹ := by
  rw [Fin.sum_univ_eq_sum_range (fun j => (1 - s) ^ j) n]
  calc
    _ ≤ ∑' j, (1 - s) ^ j := sum_le_tsum _
    _ = _ := by rw [ENNReal.tsum_geometric,ENNReal.sub_sub_cancel ENNReal.one_ne_top hs]

end toolbox

section draws
variable {A : Type}

theorem draws_one (sample : ProbComp A) {n : Nat} (i : Fin n) (p : A → Prop) :
    Pr{let v ← draws sample n}[p (v i)] = Pr{let a ← sample}[p a] := by
  have h := (first_marginal sample i (fun a => (pure a : ProbComp A))).prEvent_eq p
  simpa only [prEvent_norm] using h

theorem draws_two (sample : ProbComp A) {n : Nat} (i j : Fin n) (h : i ≠ j) (p : A → A → Prop) :
    Pr{let v ← draws sample n}[p (v i) (v j)] = Pr{let x ← sample; let y ← sample}[p x y] := by
  have h := (pair_marginal sample i j h (fun a b => (pure (a,b) : ProbComp (A × A)))).prEvent_eq
    (fun z => p z.1 z.2)
  simpa only [prEvent_norm] using h

/-- Independent rounds: the rounds before `j` all satisfy `P` and round `j`
    satisfies `Q` with probability at most `Pr[P]^j · Pr[Q]`. -/
theorem draws_prefix (sample : ProbComp A) (P Q : A → Prop) (c : ℝ≥0∞)
    (hc : Pr{let a ← sample}[P a] ≤ c) {n : Nat} (j : Fin n) :
    Pr{let v ← draws sample n}[(∀ i, i < j → P (v i)) ∧ Q (v j)] ≤
      c ^ (j : Nat) * Pr{let a ← sample}[Q a] := by
  classical
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    rw [draws]
    cases j using Fin.cases with
    | zero =>
      simp only [Fin.val_zero,pow_zero,one_mul]
      conv_rhs => rw [← bind_pure sample]
      apply prEvent_bind_mono_of_forall_le
      intro a
      simp only [← map_eq_pure_bind,prEvent_map,Fin.cons_zero]
      rw [prEvent_pure]
      by_cases hq : Q a
      · simp only [hq,ite_true]
        exact prEvent_le_one _
      · simp only [hq,ite_false,and_false]
        exact (prEvent_false _).le
    | succ j =>
      have h1 (a : A) (_ : P a) :
          Pr{let y ← (do let tail ← draws sample n; pure (Fin.cons a tail : Fin (n+1) → A))}[
            (∀ i, i < j.succ → P (y i)) ∧ Q (y j.succ)] ≤
            c ^ (j : Nat) * Pr{let a ← sample}[Q a] := by
        simp only [← map_eq_pure_bind,prEvent_map,Fin.cons_succ]
        refine le_trans (prEvent_mono _ _ _ ?_) (ih j)
        rintro tail ⟨hall,hq⟩
        exact ⟨fun i hi => by simpa using hall i.succ (Fin.succ_lt_succ_iff.mpr hi),hq⟩
      have h2 (a : A) (hp : ¬ P a) :
          Pr{let y ← (do let tail ← draws sample n; pure (Fin.cons a tail : Fin (n+1) → A))}[
            (∀ i, i < j.succ → P (y i)) ∧ Q (y j.succ)] = 0 := by
        simp only [← map_eq_pure_bind,prEvent_map]
        apply prEvent_eq_zero_of_forall_not
        rintro tail ⟨hall,_⟩
        exact hp (by simpa using hall 0 (Fin.succ_pos j))
      refine (prEvent_bind_le_prEvent_mul_of_forall_le sample _ P _ h1 h2).trans ?_
      rw [Fin.val_succ,pow_succ',mul_assoc]
      exact mul_le_mul_left hc _

end draws

section nonces
variable {R : Type} [Fintype R] [SampleableType R]

/-- Each nonce is uniform and independent of the others. A nonce is among the
    queries made before the request, or, for a round other than `j`, among the
    queries made after a reply that depends only on the nonce of round `j`, with
    probability at most `q / |R|`. -/
theorem hit_bound [Nonempty R] (n q : Nat) (j : Fin n) (pre : List R) (post : R → List R)
    (hq : ∀ r, pre.length + (post r).length ≤ q) :
    Pr{let ρ ← draws ($ᵗ R) n}[∃ i, ρ i ∈ pre ∨ (i ≠ j ∧ ρ i ∈ post (ρ j))] ≤
      (n * q : ℝ≥0∞) / Fintype.card R := by
  have hcast (l : List R) (hl : l.length ≤ q) :
      (l.length : ℝ≥0∞) / Fintype.card R ≤ (q : ℝ≥0∞) / Fintype.card R :=
    ENNReal.div_le_div_right (by exact_mod_cast hl) _
  refine (prEvent_exists_le_card_mul _ _ (ε := (q : ℝ≥0∞) / Fintype.card R) ?_).trans ?_
  · intro i
    by_cases hij : i = j
    · subst hij
      calc
        _ ≤ Pr{let ρ ← draws ($ᵗ R) n}[ρ i ∈ pre] :=
          prEvent_mono _ _ _ (fun ρ h => h.elim id (fun h' => absurd rfl h'.1))
        _ = Pr{let r ← $ᵗ R}[r ∈ pre] := draws_one _ i _
        _ ≤ _ := (SampleableType.prEvent_uniformSample_mem_le pre).trans
          (hcast pre ((Nat.le_add_right _ _).trans (hq (Classical.arbitrary R))))
    · calc
        _ ≤ Pr{let ρ ← draws ($ᵗ R) n}[ρ i ∈ pre ++ post (ρ j)] :=
          prEvent_mono _ _ _ (fun ρ h => List.mem_append.mpr (h.imp_right And.right))
        _ = Pr{let x ← $ᵗ R; let y ← $ᵗ R}[x ∈ pre ++ post y] :=
          draws_two _ i j hij (fun x y => x ∈ pre ++ post y)
        _ = Pr{let y ← $ᵗ R; let x ← $ᵗ R}[x ∈ pre ++ post y] :=
          prEvent_bind_map_swap _ _ _
        _ ≤ _ := by
          apply pr_bind_le
          intro y _
          exact (SampleableType.prEvent_uniformSample_mem_le _).trans
            (hcast _ (by simpa using hq y))
  · rw [Fintype.card_fin,mul_div_assoc]

/-- Two of `n` independent uniform nonces coincide with probability at most
    `C(n,2) / |R|`. -/
theorem coll_bound (n : Nat) :
    Pr{let ρ ← draws ($ᵗ R) n}[∃ i i', i < i' ∧ ρ i = ρ i'] ≤
      (n.choose 2 : ℝ≥0∞) / Fintype.card R := by
  induction n with
  | zero =>
    rw [prEvent_eq_zero_of_forall_not _ _ (fun ρ h => by obtain ⟨i,_⟩ := h; exact Fin.elim0 i)]
    exact zero_le
  | succ n ih =>
    rw [draws]
    apply prEvent_bind_le_of_forall_le
    intro a
    simp only [← map_eq_pure_bind,prEvent_map]
    calc
      _ ≤ Pr{let tail ← draws ($ᵗ R) n}[(∃ i, a = tail i) ∨ ∃ i i', i < i' ∧ tail i = tail i'] := by
        apply prEvent_mono
        rintro tail ⟨i,i',hlt,he⟩
        cases i' using Fin.cases with
        | zero => exact absurd hlt (Fin.not_lt_zero i)
        | succ i' =>
          cases i using Fin.cases with
          | zero => exact Or.inl ⟨i',by simpa using he⟩
          | succ i => exact Or.inr ⟨i,i',Fin.succ_lt_succ_iff.mp hlt,by simpa using he⟩
      _ ≤ Pr{let tail ← draws ($ᵗ R) n}[∃ i, a = tail i] +
          Pr{let tail ← draws ($ᵗ R) n}[∃ i i', i < i' ∧ tail i = tail i'] := prEvent_or_le _ _ _
      _ ≤ (n : ℝ≥0∞) * (Fintype.card R : ℝ≥0∞)⁻¹ + (n.choose 2 : ℝ≥0∞) / Fintype.card R := by
        refine add_le_add ?_ ih
        refine (prEvent_exists_le_card_mul _ _ (ε := (Fintype.card R : ℝ≥0∞)⁻¹) ?_).trans
          (by rw [Fintype.card_fin])
        intro i
        rw [draws_one ($ᵗ R) i (fun x => a = x)]
        exact (SampleableType.prEvent_uniformSample_eq_singleton' a).le
      _ = _ := by
        rw [← div_eq_mul_inv,← ENNReal.add_div]
        congr 1
        rw [Nat.choose_succ_succ' n 1,Nat.choose_one_right]
        push_cast
        rfl

/-- The bound of `hit_bound` for the nonces of the rounds up to `j` only. -/
theorem hit_bound_upto [Nonempty R] (n q : Nat) (j : Fin n) (pre : List R) (post : R → List R)
    (hq : ∀ r, pre.length + (post r).length ≤ q) :
    Pr{let ρ ← draws ($ᵗ R) n}[∃ i, i ≤ j ∧ (ρ i ∈ pre ∨ (i ≠ j ∧ ρ i ∈ post (ρ j)))] ≤
      (((j : Nat) + 1 : Nat) * q : ℝ≥0∞) / Fintype.card R := by
  have hcast (l : List R) (hl : l.length ≤ q) :
      (l.length : ℝ≥0∞) / Fintype.card R ≤ (q : ℝ≥0∞) / Fintype.card R :=
    ENNReal.div_le_div_right (by exact_mod_cast hl) _
  have hone (i : Fin n) :
      Pr{let ρ ← draws ($ᵗ R) n}[ρ i ∈ pre ∨ (i ≠ j ∧ ρ i ∈ post (ρ j))] ≤
        (q : ℝ≥0∞) / Fintype.card R := by
    by_cases hij : i = j
    · subst hij
      calc
        _ ≤ Pr{let ρ ← draws ($ᵗ R) n}[ρ i ∈ pre] :=
          prEvent_mono _ _ _ (fun ρ h => h.elim id (fun h' => absurd rfl h'.1))
        _ = Pr{let r ← $ᵗ R}[r ∈ pre] := draws_one _ i _
        _ ≤ _ := (SampleableType.prEvent_uniformSample_mem_le pre).trans
          (hcast pre ((Nat.le_add_right _ _).trans (hq (Classical.arbitrary R))))
    · calc
        _ ≤ Pr{let ρ ← draws ($ᵗ R) n}[ρ i ∈ pre ++ post (ρ j)] :=
          prEvent_mono _ _ _ (fun ρ h => List.mem_append.mpr (h.imp_right And.right))
        _ = Pr{let x ← $ᵗ R; let y ← $ᵗ R}[x ∈ pre ++ post y] :=
          draws_two _ i j hij (fun x y => x ∈ pre ++ post y)
        _ = Pr{let y ← $ᵗ R; let x ← $ᵗ R}[x ∈ pre ++ post y] :=
          prEvent_bind_map_swap _ _ _
        _ ≤ _ := by
          apply pr_bind_le
          intro y _
          exact (SampleableType.prEvent_uniformSample_mem_le _).trans
            (hcast _ (by simpa using hq y))
  calc
    _ = Pr{let ρ ← draws ($ᵗ R) n}[∃ i ∈ Finset.Iic j,
          ρ i ∈ pre ∨ (i ≠ j ∧ ρ i ∈ post (ρ j))] :=
      prEvent_congr _ _ _ (fun ρ => by simp only [Finset.mem_Iic])
    _ ≤ (Finset.Iic j).card * ((q : ℝ≥0∞) / Fintype.card R) :=
      prEvent_exists_finset_le_card_mul _ _ _ (fun i _ => hone i)
    _ = _ := by rw [Fin.card_Iic,mul_div_assoc]

/-- Two of the first `j+1` independent uniform nonces coincide with
    probability at most `C(j+1,2) / |R|`. -/
theorem coll_bound_upto (n : Nat) (j : Fin n) :
    Pr{let ρ ← draws ($ᵗ R) n}[∃ i i', i < i' ∧ i' ≤ j ∧ ρ i = ρ i'] ≤
      ((((j : Nat) + 1).choose 2 : Nat) : ℝ≥0∞) / Fintype.card R := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    cases j using Fin.cases with
    | zero =>
      rw [prEvent_eq_zero_of_forall_not _ _ (fun ρ h => by
        obtain ⟨i,i',hlt,hle,_⟩ := h
        exact absurd (lt_of_lt_of_le hlt hle) (Fin.not_lt_zero i))]
      exact zero_le
    | succ j =>
      rw [draws]
      apply prEvent_bind_le_of_forall_le
      intro a
      simp only [← map_eq_pure_bind,prEvent_map]
      calc
        _ ≤ Pr{let tail ← draws ($ᵗ R) n}[(∃ i ∈ Finset.Iic j, a = tail i) ∨
              ∃ i i', i < i' ∧ i' ≤ j ∧ tail i = tail i'] := by
          apply prEvent_mono
          rintro tail ⟨i,i',hlt,hle,he⟩
          cases i' using Fin.cases with
          | zero => exact absurd hlt (Fin.not_lt_zero i)
          | succ i' =>
            have hle' : i' ≤ j := Fin.succ_le_succ_iff.mp hle
            cases i using Fin.cases with
            | zero => exact Or.inl ⟨i',Finset.mem_Iic.mpr hle',by simpa using he⟩
            | succ i =>
              exact Or.inr ⟨i,i',Fin.succ_lt_succ_iff.mp hlt,hle',by simpa using he⟩
        _ ≤ Pr{let tail ← draws ($ᵗ R) n}[∃ i ∈ Finset.Iic j, a = tail i] +
            Pr{let tail ← draws ($ᵗ R) n}[∃ i i', i < i' ∧ i' ≤ j ∧ tail i = tail i'] :=
          prEvent_or_le _ _ _
        _ ≤ (((j : Nat) + 1 : Nat) : ℝ≥0∞) * (Fintype.card R : ℝ≥0∞)⁻¹ +
            ((((j : Nat) + 1).choose 2 : Nat) : ℝ≥0∞) / Fintype.card R := by
          refine add_le_add ?_ (ih j)
          refine (prEvent_exists_finset_le_card_mul _ _ (ε := (Fintype.card R : ℝ≥0∞)⁻¹) _ ?_).trans
            (by rw [Fin.card_Iic])
          intro i _
          rw [draws_one ($ᵗ R) i (fun x => a = x)]
          exact (SampleableType.prEvent_uniformSample_eq_singleton' a).le
        _ = _ := by
          rw [← div_eq_mul_inv,← ENNReal.add_div,Fin.val_succ]
          congr 1
          rw [Nat.choose_succ_succ' ((j : Nat) + 1) 1,Nat.choose_one_right]
          push_cast
          rfl

end nonces
end Introspection.Retry
