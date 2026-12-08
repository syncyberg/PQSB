import Introspection.Script.Ideal
import Introspection.Script.Prob

/-! Step 2 of the proof of Theorem 2: a new base signature.

    In the ideal game the reply is the outcome of the first successful round among `T`
    independent rounds at uniform challenges. Every event is therefore at most `Γ` times
    as likely as when the reply comes from the simulator, plus its indicator on the run in
    which every round fails. The first game is the one that `B₁` plays and the second is
    the one that `B₂` plays, and they win the base game on `Bad_H`. -/
namespace Introspection.Script
open OracleComp OracleSpec Malleable
open scoped ENNReal

variable {X V K P N S M R W G L α β : Type} {t T : Nat}

theorem Strategy.run_toBase (sch : Scheme X V K P N S t) (H : X → V) (k : K) (chal : L → W)
    (f : α → Malleable.Tree X V N S t) (s : Strategy X V L W α) (τ : Requests N S t) :
    Malleable.run sch H k (s.toBase chal f) τ = Malleable.run sch H k (f (s.run H chal)) τ := by
  induction s with
  | done out => rfl
  | chal l next ih => exact ih _
  | hash x next ih => exact ih _

theorem SimTree.run_toBase (sch : Scheme X V K P N S t) (H : X → V) (k : K)
    (f : α → Malleable.Tree X V N S t) (s : SimTree X V N S t α) (τ : Requests N S t) :
    Malleable.run sch H k (s.toBase f) τ =
      (s.run sch H k τ).bind fun o => Malleable.run sch H k (f o.1) o.2 := by
  induction s generalizing τ with
  | done out => rfl
  | query x next ih => exact ih _ τ
  | request i n next ih =>
    simp only [toBase, Malleable.run, run]
    split
    · exact ih _ _
    · rfl

namespace Construction
variable (c : Construction X V K P N S t W G)

section reductions
variable [DecidableEq M] [DecidableEq R]

/-- `B₁` wins the base game when the simulated reply leads to `Bad_H`. -/
theorem wins_simTree (H : X → V) (k : K) (chal : M × R → W) (ρ : R)
    (s : SimTree X V N S t (G × W)) (a : Tree X V M R W G) (g : G) (w : W)
    (hs : s.run c.base H k Requests.empty = some ((g, w), c.full g))
    (h : c.badH H chal k a (some (ρ, g, w))) :
    Malleable.wins c.base H k (c.simTree chal ρ s a) := by
  unfold badH at h
  unfold Malleable.wins simTree
  rw [Strategy.run_toBase]
  cases hp : a.run H chal with
  | output m ρ' g' =>
    simp only [hp] at h
    exact ⟨_, _, _, rfl, h, by rw [c.base.mall_empty]; exact Set.notMem_empty _⟩
  | request m next =>
    simp only [hp, pub, patch, released, Option.map_some] at h
    simp only [SimTree.run_toBase, hs, Option.bind_some, Strategy.run_toBase]
    exact ⟨_, _, _, rfl, h.1, h.2⟩

/-- `B₂` wins the base game when the reply `none` leads to `Bad_H`. -/
theorem wins_botTree (H : X → V) (k : K) (chal : M × R → W) (a : Tree X V M R W G)
    (h : c.badH H chal k a none) : Malleable.wins c.base H k (c.botTree chal a) := by
  unfold badH at h
  unfold Malleable.wins botTree
  rw [Strategy.run_toBase]
  cases hp : a.run H chal with
  | output m ρ' g' =>
    simp only [hp] at h
    exact ⟨_, _, _, rfl, h, by rw [c.base.mall_empty]; exact Set.notMem_empty _⟩
  | request m next =>
    simp only [hp, pub, patch, released, Option.map_none] at h
    simp only [Strategy.run_toBase]
    exact ⟨_, _, _, rfl, h.1, h.2⟩

end reductions

/-- The first successful round among `n` independent rounds at uniform challenges is
    dominated by the simulator: an event `E` of the outcome is at most `Γ` times as likely
    as for a uniform nonce with the simulator's output, plus `ι` when `E` holds for the
    run in which every round fails. -/
theorem rounds_dominated [SampleableType W] [SampleableType R]
    (sim : Simulator X V P N S t G W) (Γ : ℝ≥0∞) (hΓ : c.Simulatable sim Γ) (H : X → V)
    (k : K) (E : Option (R × G × W) → Prop) (ι : ℝ≥0∞) (hι : E none → 1 ≤ ι) (n : Nat) :
    Pr{let rs ← $ᵗ (Fin n → R × W)}[E (c.rounds H k (List.ofFn rs))] ≤
      Γ * Pr{let ρ ← $ᵗ R; let s ← sim (c.base.pk k)}[
        ∃ o ∈ c.simOut H k s, E (some (ρ, o.1, o.2))] + ι := by
  set P₁ := Pr{let ρ ← $ᵗ R; let s ← sim (c.base.pk k)}[
        ∃ o ∈ c.simOut H k s, E (some (ρ, o.1, o.2))] with hP₁
  induction n with
  | zero =>
    by_cases hE : E none
    · exact (prEvent_le_one _).trans ((hι hE).trans le_add_self)
    · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_not _ _ fun rs h => hE ?_) zero_le
      simpa [rounds] using h
  | succ n ih =>
    set θ := Pr{let w ← $ᵗ W}[(c.search H k w).isSome] with hθ
    set θ' := Pr{let w ← $ᵗ W}[¬ (c.search H k w).isSome] with hθ'
    have hsum : θ + θ' ≤ 1 := by
      rw [hθ, hθ', prEvent_add_prEvent_not_eq_prEvent_true]
      exact prEvent_le_one _
    let A (x : R × W) : Prop := ∃ g, c.search H k x.2 = some g ∧ E (some (x.1, g, x.2))
    let B (x : R × W) : Prop := ¬ (c.search H k x.2).isSome
    let C (rs : Fin n → R × W) : Prop := E (c.rounds H k (List.ofFn rs))
    have hA : Pr{let x ← $ᵗ (R × W)}[A x] ≤ Γ * θ * P₁ := by
      rw [SampleableType.prEvent_uniformSample_prod, hP₁]
      refine prEvent_bind_le_const_mul _ _ _ _ fun ρ _ => ?_
      exact hΓ.dominates H k {o | E (some (ρ, o.1, o.2))}
    have hB : Pr{let x ← $ᵗ (R × W)}[B x] = θ' := by
      rw [SampleableType.prEvent_uniformSample_prod]
      exact OracleComp.prEvent_bind_const ($ᵗ R : ProbComp R)
        ((fun w => ¬ (c.search H k w).isSome) <$> ($ᵗ W : ProbComp W))
    calc
      _ = Pr{let x ← $ᵗ (R × W); let rs ← $ᵗ (Fin n → R × W)}[
            E (c.rounds H k (List.ofFn (Fin.cons x rs : Fin (n+1) → R × W)))] :=
        prEvent_uniformSample_finCons _
      _ ≤ Pr{let x ← $ᵗ (R × W); let rs ← $ᵗ (Fin n → R × W)}[A x ∨ (B x ∧ C rs)] := by
        refine prEvent_bind_mono' _ _ _ fun x _ => prEvent_mono _ _ _ fun rs h => ?_
        obtain ⟨ρ, w⟩ := x
        rw [List.ofFn_cons] at h
        cases hs : c.search H k w with
        | none =>
          have e : c.rounds H k ((ρ, w) :: List.ofFn rs) = c.rounds H k (List.ofFn rs) := by
            simp only [rounds, hs]
          rw [e] at h
          exact Or.inr ⟨by simp [B, hs], h⟩
        | some g =>
          have e : c.rounds H k ((ρ, w) :: List.ofFn rs) = some (ρ, g, w) := by
            simp only [rounds, hs]
          rw [e] at h
          exact Or.inl ⟨g, hs, h⟩
      _ ≤ Pr{let x ← $ᵗ (R × W); let rs ← $ᵗ (Fin n → R × W)}[A x] +
          Pr{let x ← $ᵗ (R × W); let rs ← $ᵗ (Fin n → R × W)}[B x ∧ C rs] := by
        have h := prEvent_or_le
          (do let x ← $ᵗ (R × W); let rs ← $ᵗ (Fin n → R × W); pure (x, rs) : ProbComp _)
          (fun z => A z.1) (fun z => B z.1 ∧ C z.2)
        simpa only [prEvent_norm] using h
      _ ≤ Γ * θ * P₁ + θ' * (Γ * P₁ + ι) := by
        refine add_le_add ((pr_drop_le _ _ A).trans hA) ?_
        rw [prEvent_bind_bind_and, hB]
        gcongr
      _ = (θ + θ') * (Γ * P₁) + θ' * ι := by ring
      _ ≤ 1 * (Γ * P₁) + 1 * ι := by
        gcongr
        exact le_trans le_add_self hsum
      _ = _ := by rw [one_mul, one_mul]

/-- Step 2. For a fixed table `chal`, the probability of `Bad_H` in the ideal game is at
    most `Γ` times the probability that the tree of `B₁` wins the base game, over its
    nonce and the simulator's tree, plus the indicator that the tree of `B₂` wins. -/
theorem step2 [DecidableEq M] [DecidableEq R] [SampleableType W] [SampleableType R]
    (sim : Simulator X V P N S t G W) (Γ : ℝ≥0∞) (hΓ : c.Simulatable sim Γ) (H : X → V)
    (k : K) (a : Tree X V M R W G) (chal : M × R → W) (T : Nat) :
    Pr{let rs ← $ᵗ (Fin T → R × W)}[c.badH H chal k a (c.rounds H k (List.ofFn rs))] ≤
      Γ * Pr{let ρ ← $ᵗ R; let s ← sim (c.base.pk k)}[
        Malleable.wins c.base H k (c.simTree chal ρ s a)] +
      prEvent (pure (Malleable.wins c.base H k (c.botTree chal a)) : ProbComp Prop) := by
  classical
  refine (c.rounds_dominated sim Γ hΓ H k (c.badH H chal k a)
    (prEvent (pure (Malleable.wins c.base H k (c.botTree chal a)) : ProbComp Prop)) ?_ T).trans ?_
  · intro h
    simp [c.wins_botTree H k chal a h]
  · gcongr
    refine prEvent_bind_mono' _ _ _ fun ρ _ => prEvent_mono_of_support _ _ _ fun s hs h => ?_
    obtain ⟨g, w, hrun⟩ := hΓ.requests H k s hs
    obtain ⟨o, ho, hE⟩ := h
    simp only [simOut, hrun, Option.map_some, Option.mem_def, Option.some.injEq] at ho
    subst ho
    exact c.wins_simTree H k chal ρ s a g w hrun hE

end Construction
end Introspection.Script
