import Introspection.Malleable.Basic
import VCVio.EvalDist.ProbabilityBounds
import VCVio.OracleComp.QueryTracking.RandomOracle.FreshQuery

/-! Probability lemmas used in the proof of Theorem 2. -/
namespace Introspection.Script
open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

theorem prEvent_bind_le_combo_all {m : Type → Type} [Monad m] [LawfulMonad m]
    [EvalDistSemantics m] [LawfulEvalDistSemantics m] {α : Type} (mx : m α)
    (f g₁ g₂ : α → m Prop) (Γ ε : ℝ≥0∞)
    (h : ∀ a, prEvent (f a) ≤ Γ * prEvent (g₁ a) + prEvent (g₂ a) + ε) :
    prEvent (mx >>= f) ≤ Γ * prEvent (mx >>= g₁) + prEvent (mx >>= g₂) + ε := by
  let : MeasurableSpace α := ⊤
  rw [prEvent_bind_of_discrete, prEvent_bind_of_discrete, prEvent_bind_of_discrete]
  calc
    _ ≤ ∫⁻ a, (Γ * prEvent (g₁ a) + prEvent (g₂ a) + ε) ∂𝒟[mx] := lintegral_mono h
    _ = Γ * ∫⁻ a, prEvent (g₁ a) ∂𝒟[mx] + ∫⁻ a, prEvent (g₂ a) ∂𝒟[mx] +
        ε * 𝒟[mx] Set.univ := by
      rw [lintegral_add_right _ measurable_const, lintegral_add_right _ Measurable.of_discrete,
        lintegral_const_mul _ Measurable.of_discrete, lintegral_const]
    _ ≤ _ := by
      gcongr
      exact mul_le_of_le_one_right' (evalDist_apply_univ_le_one _)

/-- A bound of the form `Γ * p₁ + p₂ + ε` on every continuation in the support survives a
    common draw. -/
theorem prEvent_bind_le_combo {α : Type} (mx : ProbComp α) (f g₁ g₂ : α → ProbComp Prop)
    (Γ ε : ℝ≥0∞)
    (h : ∀ a ∈ support mx, prEvent (f a) ≤ Γ * prEvent (g₁ a) + prEvent (g₂ a) + ε) :
    prEvent (mx >>= f) ≤ Γ * prEvent (mx >>= g₁) + prEvent (mx >>= g₂) + ε := by
  rw [bind_eq_attach_bind mx f, bind_eq_attach_bind mx g₁, bind_eq_attach_bind mx g₂]
  exact prEvent_bind_le_combo_all _ _ _ _ _ _ fun a => h a.1 a.2

/-- A bound by a constant multiple of another continuation survives a common draw. -/
theorem prEvent_bind_le_const_mul {α : Type} (mx : ProbComp α) (f g : α → ProbComp Prop)
    (Γ : ℝ≥0∞) (h : ∀ a ∈ support mx, prEvent (f a) ≤ Γ * prEvent (g a)) :
    prEvent (mx >>= f) ≤ Γ * prEvent (mx >>= g) := by
  have := prEvent_bind_le_combo mx f g (fun _ => pure False) Γ 0 (fun a ha => by
    simpa using h a ha)
  simpa using this


/-- A bound on every continuation event in the support survives a common draw. -/
theorem prEvent_bind_le' {α : Type} (mx : ProbComp α) (f : α → ProbComp Prop) (ε : ℝ≥0∞)
    (h : ∀ a ∈ support mx, prEvent (f a) ≤ ε) : prEvent (mx >>= f) ≤ ε := by
  simpa using prEvent_bind_le_of_forall_le_of_support mx f id (by simpa using h)

/-- A comparison of continuation events on the support survives a common draw. -/
theorem prEvent_bind_mono' {α : Type} (mx : ProbComp α) (f g : α → ProbComp Prop)
    (h : ∀ a ∈ support mx, prEvent (f a) ≤ prEvent (g a)) :
    prEvent (mx >>= f) ≤ prEvent (mx >>= g) := by
  simpa using prEvent_bind_mono_of_forall_le_of_support mx f g id id (by simpa using h)

/-- Pointwise equal continuation events are equal after a common draw. -/
theorem prEvent_bind_congr' {α : Type} (mx : ProbComp α) (f g : α → ProbComp Prop)
    (h : ∀ a, prEvent (f a) = prEvent (g a)) : prEvent (mx >>= f) = prEvent (mx >>= g) := by
  simpa using prEvent_bind_congr mx f g id id (by simpa using h)

/-- Two independent draws commute before any continuation event. -/
theorem prEvent_swap {α β : Type} (mx : ProbComp α) (my : ProbComp β)
    (f : α → β → ProbComp Prop) :
    prEvent (mx >>= fun a => my >>= fun b => f a b) =
      prEvent (my >>= fun b => mx >>= fun a => f a b) := by
  simpa using (EvalDistEq.bind_bind_swap mx my f).prEvent_eq id

/-- Two independent draws commute inside an event. -/
theorem pr_swap {α β : Type} (mx : ProbComp α) (my : ProbComp β) (E : α → β → Prop) :
    Pr{let a ← mx; let b ← my}[E a b] = Pr{let b ← my; let a ← mx}[E a b] := by
  simpa only [prEvent_norm] using prEvent_swap mx my fun a b => pure (E a b)

/-- Move the first of three independent draws to the end. -/
theorem pr_rotate {α β γ : Type} (mx : ProbComp α) (my : ProbComp β) (mz : ProbComp γ)
    (E : α → β → γ → Prop) :
    Pr{let a ← mx; let b ← my; let c ← mz}[E a b c] =
      Pr{let b ← my; let c ← mz; let a ← mx}[E a b c] := by
  have h := prEvent_swap mx (do let b ← my; let c ← mz; pure (b, c))
    fun a bc => pure (E a bc.1 bc.2)
  simpa only [prEvent_norm] using h

/-- Swap the last two of three independent draws. -/
theorem pr_swap_last {α β γ : Type} (mx : ProbComp α) (my : ProbComp β) (mz : ProbComp γ)
    (E : α → β → γ → Prop) :
    Pr{let a ← mx; let b ← my; let c ← mz}[E a b c] =
      Pr{let a ← mx; let c ← mz; let b ← my}[E a b c] :=
  prEvent_bind_congr' mx _ _ fun a => pr_swap my mz (E a)

/-- Swap the first two of three independent draws. -/
theorem pr_swap_first {α β γ : Type} (mx : ProbComp α) (my : ProbComp β) (mz : ProbComp γ)
    (E : α → β → γ → Prop) :
    Pr{let a ← mx; let b ← my; let c ← mz}[E a b c] =
      Pr{let b ← my; let a ← mx; let c ← mz}[E a b c] :=
  prEvent_swap mx my fun a b => E a b <$> mz

/-- An event that ignores a later draw is at most its probability without that draw. -/
theorem pr_drop_le {α β : Type} (mx : ProbComp α) (my : ProbComp β) (E : α → Prop) :
    Pr{let a ← mx; let _ ← my}[E a] ≤ Pr{let a ← mx}[E a] := by
  have h := prEvent_bind_bind_and mx my E (fun _ => True)
  simp only [and_true] at h
  rw [h]
  exact mul_le_of_le_one_right' (prEvent_le_one _)

/-- A uniform tuple is a uniform first entry followed by an independent uniform tuple. -/
theorem prEvent_uniformSample_finCons {α : Type} [SampleableType α] {n : ℕ}
    (p : (Fin (n + 1) → α) → Prop) :
    Pr{let v ← $ᵗ (Fin (n + 1) → α)}[p v] =
      Pr{let x ← $ᵗ α; let w ← $ᵗ (Fin n → α)}[p (Fin.cons x w)] := by
  refine (SampleableType.prEvent_uniformSample_pair_of_bijective
    (g := fun (x : α) (w : Fin n → α) => (Fin.cons x w : Fin (n + 1) → α)) ?_ p).symm
  refine ⟨fun a b hab => ?_, fun v => ⟨(v 0, Fin.tail v), Fin.cons_self_tail v⟩⟩
  obtain ⟨x₁, w₁⟩ := a
  obtain ⟨x₂, w₂⟩ := b
  simp only [Function.uncurry_apply_pair] at hab
  have hx : x₁ = x₂ := by simpa using congrFun hab 0
  have hw : w₁ = w₂ := by simpa using congrArg Fin.tail hab
  rw [hx, hw]

/-- A bound that holds after resampling one cell, for every table, holds for a uniform
    table. -/
theorem prEvent_uniformTable_cell_le {D A : Type} [DecidableEq D] [Finite D]
    [SampleableType A] [SampleableType (D → A)] (j : D) (E : (D → A) → Prop) (ε : ℝ≥0∞)
    (h : ∀ g, Pr{let u ← $ᵗ A}[E (Function.update g j u)] ≤ ε) :
    Pr{let g ← $ᵗ (D → A)}[E g] ≤ ε := by
  rw [prEvent_uniformTable_update (R := fun _ => A) j E,
    pr_swap ($ᵗ A) ($ᵗ (D → A)) fun u g => E (Function.update g j u)]
  exact prEvent_bind_le' _ _ _ fun g _ => h g

end Introspection.Script
