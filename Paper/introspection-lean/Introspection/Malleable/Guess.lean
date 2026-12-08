import Introspection.Malleable.Uniform

/-! Guessing a secret that has min-entropy given the others.

    The secrets `x : Fin E → X` come from an arbitrary distribution. The
    hypothesis `GuessBound secrets ε` says that each secret equals any fixed
    value with probability at most `ε`, given all the other secrets.

    * `guess_option_le`: a guesser whose view does not depend on the secret
      of entry `e` names it with probability at most `ε`.
    * `guess_class_le`: a guesser whose view does not depend on the secrets
      of the entries `e₀` and `S` names the secret of `e₀`, while all entries
      of `S` have that same secret, with probability at most
      `m · ε ^ (|S| + 1)`, where `m` is its number of candidates.
    * `not_injective_le`: the secrets are distinct except with probability
      `(E choose 2) · ε`. -/
namespace Introspection.Malleable.CommitReveal
open OracleComp OracleSpec
open scoped ENNReal

section guess
variable {X : Type} [Fintype X] {E : ℕ}

/-- Every secret has guessing probability at most `ε` given all the others:
    `Pr[x = f] ≤ ε · Pr[x agrees with f off e]` for every entry `e` and every
    assignment `f`. With `ε = 2^{-χ}` this is the paper's "min-entropy at
    least `χ` given the other secrets". -/
def GuessBound (secrets : ProbComp (Fin E → X)) (ε : ℝ≥0∞) : Prop :=
  ∀ (e : Fin E) (f : Fin E → X), Pr{let g ← secrets}[g = f] ≤
    ε * Pr{let g ← secrets}[∀ e', e' ≠ e → g e' = f e']

theorem prEvent_bind_eq_sum {α : Type} [Fintype α] (mx : ProbComp α) (f : α → ProbComp Prop) :
    prEvent (mx >>= f) = ∑ a, Pr{let x ← mx}[x = a] * prEvent (f a) := by
  have := prEvent_bind_eq_sum_fintype mx f id
  simpa only [id_map] using this

/-- A union bound for an event of two successive draws. -/
theorem prEvent_bind_exists_le {α β ι : Type} [Fintype ι] (mx : ProbComp α)
    (f : α → ProbComp β) (p : ι → α → β → Prop) :
    Pr{let a ← mx; let b ← f a}[∃ i, p i a b] ≤ ∑ i, Pr{let a ← mx; let b ← f a}[p i a b] := by
  have h := prEvent_exists_le (mx >>= fun a => (fun b => (a, b)) <$> f a)
    (fun i (z : α × β) => p i z.1 z.2)
  simpa only [prEvent_norm] using h

/-- The guessing lemma for one candidate. The guesser `G` sees the secrets
    and may name a candidate for the secret of entry `e`, but its output
    distribution does not depend on that secret. It names the secret with
    probability at most `ε` times the probability that it names anything. -/
theorem guess_option_le (secrets : ProbComp (Fin E → X)) (e : Fin E) (ε : ℝ≥0∞)
    (hε : ∀ f : Fin E → X, Pr{let g ← secrets}[g = f] ≤
      ε * Pr{let g ← secrets}[∀ e', e' ≠ e → g e' = f e'])
    (G : (Fin E → X) → ProbComp (Option X))
    (hinv : ∀ f w, G (Function.update f e w) = G f) :
    Pr{let x ← secrets; let o ← G x}[o = some (x e)] ≤
      ε * Pr{let x ← secrets; let o ← G x}[o.isSome] := by
  classical
  let P : (Fin E → X) → ℝ≥0∞ := fun f => Pr{let g ← secrets}[g = f]
  let ψ : (Fin E → X) → X → ℝ≥0∞ := fun f v => Pr{let o ← G f}[o = some v]
  have hmarg : ∀ f, Pr{let g ← secrets}[∀ e', e' ≠ e → g e' = f e'] ≤
      ∑ w, P (Function.update f e w) := by
    intro f
    refine le_trans (prEvent_mono secrets _ (fun g => ∃ w, g = Function.update f e w) ?_)
      (prEvent_exists_le _ _)
    intro g hg
    refine ⟨g e, ?_⟩
    funext e'
    by_cases h : e' = e
    · subst h; simp
    · simp [h, hg e' h]
  have hψ : ∀ f w, ψ (Function.update f e w) = ψ f := fun f w => by simp only [ψ, hinv]
  have hswap : ∑ f, ∑ w, P (Function.update f e w) * ψ f (f e) = ∑ f, P f * ∑ v, ψ f v := by
    let σ : (Fin E → X) × X → (Fin E → X) × X := fun p => (Function.update p.1 e p.2, p.1 e)
    have hσ : Function.Involutive σ := fun p => by simp [σ]
    calc ∑ f, ∑ w, P (Function.update f e w) * ψ f (f e)
        = ∑ p : (Fin E → X) × X, P (Function.update p.1 e p.2) * ψ p.1 (p.1 e) :=
          (Fintype.sum_prod_type' (fun f w => P (Function.update f e w) * ψ f (f e))).symm
      _ = ∑ p : (Fin E → X) × X,
            P (Function.update (σ p).1 e (σ p).2) * ψ (σ p).1 ((σ p).1 e) :=
          (Equiv.sum_comp hσ.toPerm
            (fun p => P (Function.update p.1 e p.2) * ψ p.1 (p.1 e))).symm
      _ = ∑ p : (Fin E → X) × X, P p.1 * ψ p.1 p.2 := by
          refine Finset.sum_congr rfl fun p _ => ?_
          simp [σ, hψ]
      _ = ∑ f, ∑ v, P f * ψ f v := Fintype.sum_prod_type' (fun f v => P f * ψ f v)
      _ = _ := by simp [Finset.mul_sum]
  have hsome : ∀ f, ∑ v, ψ f v = Pr{let o ← G f}[o.isSome] := fun f =>
    (prEvent_isSome_eq_sum (G f) id).symm
  calc Pr{let x ← secrets; let o ← G x}[o = some (x e)]
      = ∑ f, P f * ψ f (f e) :=
        prEvent_bind_eq_sum secrets (fun x => (fun o => o = some (x e)) <$> G x)
    _ ≤ ∑ f, (ε * ∑ w, P (Function.update f e w)) * ψ f (f e) := by
        refine Finset.sum_le_sum fun f _ => ?_
        have h1 : P f ≤ ε * ∑ w, P (Function.update f e w) :=
          (hε f).trans (by gcongr; exact hmarg f)
        gcongr
    _ = ε * ∑ f, ∑ w, P (Function.update f e w) * ψ f (f e) := by
        simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    _ = ε * ∑ f, P f * Pr{let o ← G f}[o.isSome] := by simp only [hswap, hsome]
    _ = ε * Pr{let x ← secrets; let o ← G x}[o.isSome] := by
        rw [prEvent_bind_eq_sum secrets (fun x => (fun o : Option X => (o.isSome : Prop)) <$> G x)]

/-- The guessing lemma for a class of entries with one candidate. The output
    distribution of `G` does not depend on the secrets of `e₀` and of the
    entries in `S`. With probability at most `ε ^ (|S| + 1)` all these entries
    have the same secret and `G` names it. -/
theorem guess_class_option_le (secrets : ProbComp (Fin E → X)) (ε : ℝ≥0∞)
    (hε : GuessBound secrets ε) (e₀ : Fin E) (S : Finset (Fin E)) (he₀ : e₀ ∉ S)
    (G : (Fin E → X) → ProbComp (Option X))
    (hinv : ∀ e, e = e₀ ∨ e ∈ S → ∀ f w, G (Function.update f e w) = G f) :
    Pr{let x ← secrets; let o ← G x}[(∀ e ∈ S, x e = x e₀) ∧ o = some (x e₀)] ≤
      ε ^ (S.card + 1) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    calc Pr{let x ← secrets; let o ← G x}[(∀ e ∈ (∅ : Finset (Fin E)), x e = x e₀) ∧
          o = some (x e₀)]
        ≤ Pr{let x ← secrets; let o ← G x}[o = some (x e₀)] :=
          prEvent_bind_mono _ _ _ fun x _ => prEvent_mono _ _ _ fun o h => h.2
      _ ≤ ε * Pr{let x ← secrets; let o ← G x}[o.isSome] :=
          guess_option_le secrets e₀ ε (hε e₀) G (hinv e₀ (Or.inl rfl))
      _ ≤ ε * 1 := by gcongr; exact prEvent_le_one _
      _ = ε ^ ((∅ : Finset (Fin E)).card + 1) := by simp
  | insert e₁ S' he₁ ih =>
    have he₀' : e₀ ∉ S' := fun h => he₀ (Finset.mem_insert_of_mem h)
    have hne : e₁ ≠ e₀ := fun h => he₀ (h ▸ Finset.mem_insert_self _ _)
    let pick : (Fin E → X) → Option X → Option X := fun x o =>
      if (∀ e ∈ S', x e = x e₀) ∧ o = some (x e₀) then some (x e₀) else none
    let G' : (Fin E → X) → ProbComp (Option X) := fun x => pick x <$> G x
    have hinv' : ∀ f w, G' (Function.update f e₁ w) = G' f := by
      intro f w
      have h1 : G (Function.update f e₁ w) = G f :=
        hinv e₁ (Or.inr (Finset.mem_insert_self _ _)) f w
      have h2 : pick (Function.update f e₁ w) = pick f := by
        funext o
        have h0 : Function.update f e₁ w e₀ = f e₀ := Function.update_of_ne hne.symm _ _
        have hS : (∀ e ∈ S', Function.update f e₁ w e = f e₀) ↔ ∀ e ∈ S', f e = f e₀ :=
          forall₂_congr fun e he => by
            have hne' : e ≠ e₁ := fun h => he₁ (by rw [← h]; exact he)
            rw [Function.update_of_ne hne']
        simp only [pick, h0, hS]
      simp only [G', h1, h2]
    have hstep := guess_option_le secrets e₁ ε (hε e₁) G' hinv'
    calc Pr{let x ← secrets; let o ← G x}[(∀ e ∈ insert e₁ S', x e = x e₀) ∧ o = some (x e₀)]
        ≤ Pr{let x ← secrets; let o ← G' x}[o = some (x e₁)] := by
          simp only [G', Functor.map_map]
          refine prEvent_bind_mono _ _ _ fun x _ => prEvent_mono _ _ _ fun o h => ?_
          have hall : ∀ e ∈ S', x e = x e₀ := fun e he => h.1 e (Finset.mem_insert_of_mem he)
          have h1 : x e₁ = x e₀ := h.1 e₁ (Finset.mem_insert_self _ _)
          change pick x o = some (x e₁)
          rw [h1]
          have hc : (∀ e ∈ S', x e = x e₀) ∧ o = some (x e₀) := ⟨hall, h.2⟩
          simp only [pick]
          split
          · rfl
          · rename_i hn
            exact (hn hc).elim
      _ ≤ ε * Pr{let x ← secrets; let o ← G' x}[o.isSome] := hstep
      _ ≤ ε * Pr{let x ← secrets; let o ← G x}[(∀ e ∈ S', x e = x e₀) ∧ o = some (x e₀)] := by
          gcongr ε * ?_
          simp only [G', Functor.map_map]
          refine prEvent_bind_mono _ _ _ fun x _ => prEvent_mono _ _ _ fun o h => ?_
          by_contra hn
          simp [pick, hn] at h
      _ ≤ ε * ε ^ (S'.card + 1) := by
          gcongr
          exact ih he₀' fun e he => hinv e (he.imp id Finset.mem_insert_of_mem)
      _ = ε ^ ((insert e₁ S').card + 1) := by
          rw [Finset.card_insert_of_notMem he₁]
          ring

/-- The guessing lemma for a class of entries. The guesser `G` returns at most
    `m` candidates and its output distribution does not depend on the secrets
    of `e₀` and of the entries in `S`. With probability at most
    `m · ε ^ (|S| + 1)` all these entries have the same secret and it is among
    the candidates. -/
theorem guess_class_le (secrets : ProbComp (Fin E → X)) (ε : ℝ≥0∞)
    (hε : GuessBound secrets ε) (e₀ : Fin E) (S : Finset (Fin E)) (he₀ : e₀ ∉ S)
    (G : (Fin E → X) → ProbComp (List X)) (m : ℕ)
    (hinv : ∀ e, e = e₀ ∨ e ∈ S → ∀ f w, G (Function.update f e w) = G f)
    (hlen : ∀ f, ∀ L ∈ support (G f), L.length ≤ m) :
    Pr{let x ← secrets; let L ← G x}[(∀ e ∈ S, x e = x e₀) ∧ x e₀ ∈ L] ≤
      m * ε ^ (S.card + 1) := by
  calc Pr{let x ← secrets; let L ← G x}[(∀ e ∈ S, x e = x e₀) ∧ x e₀ ∈ L]
      ≤ Pr{let x ← secrets; let L ← G x}[∃ j : Fin m,
          (∀ e ∈ S, x e = x e₀) ∧ L[j.val]? = some (x e₀)] := by
        refine prEvent_bind_mono _ _ _ fun x _ => prEvent_mono_of_support _ _ _ fun L hL h => ?_
        obtain ⟨j, hj, hjx⟩ := List.mem_iff_getElem.mp h.2
        exact ⟨⟨j, lt_of_lt_of_le hj (hlen x L hL)⟩, h.1, by simp [hj, hjx]⟩
    _ ≤ ∑ j : Fin m, Pr{let x ← secrets; let L ← G x}[
          (∀ e ∈ S, x e = x e₀) ∧ L[j.val]? = some (x e₀)] :=
        prEvent_bind_exists_le secrets G _
    _ ≤ ∑ _j : Fin m, ε ^ (S.card + 1) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have h := guess_class_option_le secrets ε hε e₀ S he₀
          (fun x => (fun L : List X => L[j.val]?) <$> G x)
          (fun e he f w => by rw [hinv e he f w])
        simpa only [Functor.map_map] using h
    _ = m * ε ^ (S.card + 1) := by simp

/-- Two given entries have equal secrets with probability at most `ε`. -/
theorem collision_le (secrets : ProbComp (Fin E → X)) (ε : ℝ≥0∞) (hε : GuessBound secrets ε)
    (e e' : Fin E) (hne : e ≠ e') : Pr{let x ← secrets}[x e = x e'] ≤ ε := by
  have h := guess_option_le secrets e ε (hε e) (fun f => pure (some (f e')))
    (fun f w => by simp [Function.update_of_ne hne.symm])
  have h1 : Pr{let x ← secrets; let o ← (pure (some (x e')) : ProbComp (Option X))}[
      o = some (x e)] = Pr{let x ← secrets}[x e = x e'] := by
    simp only [prEvent_norm]
    exact prEvent_congr _ _ _ fun x => by simp [eq_comm]
  rw [h1] at h
  exact h.trans (by
    calc ε * _ ≤ ε * 1 := by gcongr; exact prEvent_le_one _
      _ = ε := mul_one ε)

/-- The secrets are distinct except with probability `(E choose 2) · ε`. -/
theorem not_injective_le (secrets : ProbComp (Fin E → X)) (ε : ℝ≥0∞)
    (hε : GuessBound secrets ε) :
    Pr{let x ← secrets}[¬ Function.Injective x] ≤ (E.choose 2 : ℕ) * ε := by
  classical
  have hcard : (Finset.powersetCard 2 (Finset.univ : Finset (Fin E))).card = E.choose 2 := by
    simp
  rw [← hcard]
  refine le_trans (prEvent_mono secrets _ (fun x => ∃ S ∈ Finset.powersetCard 2
    (Finset.univ : Finset (Fin E)), ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ x a = x b) ?_)
    (prEvent_exists_finset_le_card_mul _ secrets _ ?_)
  · intro x hx
    simp only [Function.Injective, not_forall] at hx
    obtain ⟨a, b, hab, hne⟩ := hx
    exact ⟨{a, b}, by simp [Finset.mem_powersetCard, Finset.card_pair hne], a, by simp, b,
      by simp, hne, hab⟩
  · intro S hS
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hS).2
    refine le_trans (prEvent_mono secrets _ (fun x => x a = x b) ?_)
      (collision_le secrets ε hε a b hab)
    rintro x ⟨c, hc, d, hd, hcd, hx⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc hd
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
    · exact (hcd rfl).elim
    · exact hx
    · exact hx.symm
    · exact (hcd rfl).elim

end guess
end Introspection.Malleable.CommitReveal
