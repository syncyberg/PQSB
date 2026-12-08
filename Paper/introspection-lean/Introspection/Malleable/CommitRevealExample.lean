import Introspection.Malleable.CommitReveal

/-! A sanity instance for Proposition 1: independent uniform secrets.

    The secret of entry `e` is uniform on the image of an injection
    `emb e : A → X`, independently of the others. These secrets satisfy the
    hypothesis of `CommitReveal.advantage_le` with `ε = 1/|A|`, so the
    hypotheses of the proposition are satisfiable. If the images are pairwise
    disjoint, the secrets are always distinct and the bound is
    `(Q+1)·E·(1/|V| + 1/|A|)`. The adversary that outputs a fixed guess wins
    with probability at least `1/|A|`, so the game is not degenerate and the
    term `ε` is needed. A numerical instance shows a bound below one. -/
namespace Introspection.Malleable.CommitReveal
open OracleComp OracleSpec
open scoped ENNReal

section uniform
variable {X A : Type} [SampleableType A] [Fintype A] {E : ℕ}

/-- Independent secrets: the secret of entry `e` is `emb e` of a uniform element of `A`. -/
def uniformSecrets (emb : Fin E → A → X) : ProbComp (Fin E → X) :=
  (fun g e => emb e (g e)) <$> ($ᵗ (Fin E → A))

/-- One uniform coordinate is independent of the others. -/
theorem prEvent_eq_split (e : Fin E) (f₀ : Fin E → A) :
    Pr{let g ← $ᵗ (Fin E → A)}[g = f₀] =
      (Fintype.card A : ℝ≥0∞)⁻¹ * Pr{let g ← $ᵗ (Fin E → A)}[∀ e', e' ≠ e → g e' = f₀ e'] := by
  rw [prEvent_uniformTable_update (R := fun _ : Fin E => A) e]
  have h : ∀ (u : A) (g : Fin E → A), Function.update g e u = f₀ ↔
      (u = f₀ e ∧ ∀ e', e' ≠ e → g e' = f₀ e') := by
    intro u g
    constructor
    · rintro rfl
      exact ⟨by simp, fun e' he' => by simp [he']⟩
    · rintro ⟨hu, hg⟩
      funext e'
      by_cases he' : e' = e
      · subst he'; simp [hu]
      · simp [he', hg e' he']
  simp only [h]
  rw [prEvent_bind_bind_and, SampleableType.prEvent_uniformSample_eq_singleton]

/-- Independent uniform secrets on sets of size `|A|` have guessing
    probability `1/|A|` given the others. -/
theorem uniformSecrets_guessBound (emb : Fin E → A → X)
    (hemb : ∀ e, Function.Injective (emb e)) :
    GuessBound (uniformSecrets emb) (Fintype.card A : ℝ≥0∞)⁻¹ := by
  intro e f
  simp only [uniformSecrets, prEvent_map]
  by_cases hf : ∃ f₀ : Fin E → A, f = fun e => emb e (f₀ e)
  · obtain ⟨f₀, rfl⟩ := hf
    have h1 : ∀ g : Fin E → A, ((fun e => emb e (g e)) = fun e => emb e (f₀ e)) ↔ g = f₀ :=
      fun g => ⟨fun h => funext fun e => hemb e (congrFun h e), fun h => by rw [h]⟩
    have h2 : ∀ g : Fin E → A, (∀ e', e' ≠ e → emb e' (g e') = emb e' (f₀ e')) ↔
        (∀ e', e' ≠ e → g e' = f₀ e') :=
      fun g => ⟨fun h e' he' => hemb e' (h e' he'), fun h e' he' => by rw [h e' he']⟩
    simp only [h1, h2]
    exact (prEvent_eq_split e f₀).le
  · refine le_trans (le_of_eq ?_) zero_le
    exact prEvent_eq_zero_of_forall_not _ _ fun g hg => hf ⟨g, hg.symm⟩

omit [Fintype A] in
/-- Secrets drawn from pairwise disjoint sets are distinct. -/
theorem uniformSecrets_injective (emb : Fin E → A → X)
    (hdisj : ∀ e e' a a', e ≠ e' → emb e a ≠ emb e' a') :
    ∀ x ∈ support (uniformSecrets emb), Function.Injective x := by
  intro x hx
  simp only [uniformSecrets, support_map, Set.mem_image] at hx
  obtain ⟨g, _, rfl⟩ := hx
  intro e e' h
  by_contra hne
  exact hdisj e e' (g e) (g e') hne h

variable {V : Type} {t : ℕ} [Fintype X] [DecidableEq X] [Fintype V] [DecidableEq V]
  [SampleableType V]

/-- Proposition 1 for independent uniform secrets on sets of size `|A|`. -/
theorem advantage_uniform_le (emb : Fin E → A → X) (hemb : ∀ e, Function.Injective (emb e))
    (allowed : (Fin t → Option (Fin E)) → Fin t → Fin E → Bool)
    (adm : (Fin t → Fin E) → Bool) (ht : 0 < t)
    (adv : Adversary X V (Fin E → V) (Fin E) X t) (Q : ℕ)
    (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    advantage (scheme (uniformSecrets emb) allowed adm ht) adv ≤
      (Q + 1) * E * ((Fintype.card V : ℝ≥0∞)⁻¹ +
        (Fintype.card A : ℝ≥0∞)⁻¹ * (1 + (Fintype.card A : ℝ≥0∞)⁻¹) ^ (E - 1)) :=
  advantage_le _ allowed adm ht _ (uniformSecrets_guessBound emb hemb) adv Q hQ

/-- Proposition 1 for independent uniform secrets on sets of size `|A|`, with
    the probability of equal secrets as a separate term. -/
theorem advantage_uniform_le_add_choose (emb : Fin E → A → X)
    (hemb : ∀ e, Function.Injective (emb e))
    (allowed : (Fin t → Option (Fin E)) → Fin t → Fin E → Bool)
    (adm : (Fin t → Fin E) → Bool) (ht : 0 < t)
    (adv : Adversary X V (Fin E → V) (Fin E) X t) (Q : ℕ)
    (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    advantage (scheme (uniformSecrets emb) allowed adm ht) adv ≤
      (Q + 1) * E * ((Fintype.card V : ℝ≥0∞)⁻¹ + (Fintype.card A : ℝ≥0∞)⁻¹) +
        (E.choose 2 : ℕ) * (Fintype.card A : ℝ≥0∞)⁻¹ :=
  advantage_le_add_choose _ allowed adm ht _ (uniformSecrets_guessBound emb hemb) adv Q hQ

/-- Proposition 1 with the constants of the paper for independent uniform
    secrets on pairwise disjoint sets of size `|A|`. -/
theorem advantage_uniform_le_of_disjoint (emb : Fin E → A → X)
    (hemb : ∀ e, Function.Injective (emb e))
    (hdisj : ∀ e e' a a', e ≠ e' → emb e a ≠ emb e' a')
    (allowed : (Fin t → Option (Fin E)) → Fin t → Fin E → Bool)
    (adm : (Fin t → Fin E) → Bool) (ht : 0 < t)
    (adv : Adversary X V (Fin E → V) (Fin E) X t) (Q : ℕ)
    (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    advantage (scheme (uniformSecrets emb) allowed adm ht) adv ≤
      (Q + 1) * E * ((Fintype.card V : ℝ≥0∞)⁻¹ + (Fintype.card A : ℝ≥0∞)⁻¹) :=
  advantage_le_of_injective _ allowed adm ht _ (uniformSecrets_guessBound emb hemb)
    (uniformSecrets_injective emb hdisj) adv Q hQ

/-- The adversary that makes no query and no request and outputs the fixed
    opening `y` for the entry `e₀` in every component. -/
def guesser (e₀ : Fin E) (y : X) : Adversary X V (Fin E → V) (Fin E) X t :=
  fun _ => pure (.done (fun _ => e₀) (fun _ => y))

omit [SampleableType A] [Fintype A] [Fintype X] [DecidableEq X] [Fintype V] [DecidableEq V]
  [SampleableType V] in
theorem guesser_within (e₀ : Fin E) (y : X) (p : Fin E → V) :
    ∀ a ∈ support (guesser (V := V) (t := t) e₀ y p), a.Within 0 := by
  intro a ha
  simp only [guesser, support_pure, Set.mem_singleton_iff] at ha
  subst ha
  exact .done _ _ 0

omit [Fintype V] in
/-- The fixed guess wins whenever it equals the secret, so with probability at
    least `1/|A|`: the game can be won and the bound needs its term `ε`. -/
theorem guesser_advantage_ge (emb : Fin E → A → X)
    (allowed : (Fin t → Option (Fin E)) → Fin t → Fin E → Bool)
    (adm : (Fin t → Fin E) → Bool) (ht : 0 < t) (e₀ : Fin E) (a₀ : A)
    (hadm : adm (fun _ => e₀) = true) :
    (Fintype.card A : ℝ≥0∞)⁻¹ ≤
      advantage (scheme (V := V) (uniformSecrets emb) allowed adm ht)
        (guesser e₀ (emb e₀ a₀)) := by
  rw [advantage_eq]
  have hwin : ∀ (H : X → V) (x : Fin E → X), x e₀ = emb e₀ a₀ →
      wins (scheme (uniformSecrets emb) allowed adm ht) H (x, fun e => H (x e))
        (.done (fun _ => e₀) (fun _ => emb e₀ a₀)) := by
    intro H x hx
    refine ⟨fun _ => e₀, fun _ => emb e₀ a₀, Requests.empty, rfl, ?_, ?_⟩
    · simp [scheme, hadm, hx]
    · rw [(scheme (uniformSecrets emb) allowed adm ht).mall_empty]
      exact Set.notMem_empty _
  calc (Fintype.card A : ℝ≥0∞)⁻¹
      = Pr{let g ← $ᵗ (Fin E → A)}[g e₀ = a₀] := by
        rw [prEvent_uniformTable_update (R := fun _ : Fin E => A) e₀]
        simp only [Function.update_self]
        rw [prEvent_bind_map_swap, OracleComp.prEvent_bind_const]
        exact (SampleableType.prEvent_uniformSample_eq_singleton a₀).symm
    _ ≤ Pr{let x ← uniformSecrets emb}[x e₀ = emb e₀ a₀] := by
        simp only [uniformSecrets, prEvent_map]
        exact prEvent_mono _ _ _ fun g hg => by rw [hg]
    _ = Pr{let H ← $ᵗ (X → V); let x ← uniformSecrets emb}[x e₀ = emb e₀ a₀] :=
        (OracleComp.prEvent_bind_const _ _).symm
    _ ≤ _ := by
        simp only [guesser, prEvent_norm]
        exact prEvent_bind_mono _ _ _ fun H _ => prEvent_mono _ _ _ fun x hx => hwin H x hx

end uniform

/-! ## A numerical instance -/

/-- Two entries, ten-bit secrets and ten-bit hash values, one component, no
    oracle queries: the bound of Proposition 1 is `5/1024`. -/
theorem example_le (adv : Adversary (Fin 1024) (Fin 1024) (Fin 2 → Fin 1024) (Fin 2) (Fin 1024) 1)
    (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within 0) :
    advantage (scheme (uniformSecrets (fun _ : Fin 2 => (id : Fin 1024 → Fin 1024)))
      (fun _ _ _ => true) (fun _ => true) Nat.one_pos) adv ≤ 5 / 1024 := by
  have h := advantage_uniform_le_add_choose (fun _ : Fin 2 => (id : Fin 1024 → Fin 1024))
    (fun _ => Function.injective_id) (fun _ _ _ => true) (fun _ => true) Nat.one_pos adv 0 hQ
  refine h.trans (le_of_eq ?_)
  simp only [Fintype.card_fin, Nat.choose_self, Nat.cast_zero, zero_add, one_mul, Nat.cast_one,
    Nat.cast_ofNat, div_eq_mul_inv]
  ring

theorem example_lt_one : (5 : ℝ≥0∞) / 1024 < 1 :=
  (ENNReal.div_lt_iff (by norm_num) (by norm_num)).mpr (by norm_num)

/-- In the numerical instance the fixed guess `0` for entry `0` has advantage
    between `1/1024` and `5/1024`. -/
theorem example_guesser :
    (1024 : ℝ≥0∞)⁻¹ ≤ advantage (scheme (uniformSecrets (fun _ : Fin 2 =>
        (id : Fin 1024 → Fin 1024))) (fun _ _ _ => true) (fun _ => true) Nat.one_pos)
        (guesser (V := Fin 1024) (t := 1) 0 0) ∧
      advantage (scheme (uniformSecrets (fun _ : Fin 2 => (id : Fin 1024 → Fin 1024)))
        (fun _ _ _ => true) (fun _ => true) Nat.one_pos)
        (guesser (V := Fin 1024) (t := 1) 0 0) ≤ 5 / 1024 := by
  refine ⟨?_, example_le _ (guesser_within 0 0)⟩
  have h := guesser_advantage_ge (V := Fin 1024) (t := 1)
    (fun _ : Fin 2 => (id : Fin 1024 → Fin 1024)) (fun _ _ _ => true) (fun _ => true)
    Nat.one_pos 0 0 rfl
  simpa using h

end Introspection.Malleable.CommitReveal
