import Introspection.Script.Step1
import Introspection.Script.Step2
import Introspection.Script.Step3

/-! Theorem 2 of the paper (`thm:script`) for the case without hidden oracle inputs:
    one-time unforgeability of Construction 2 with a signer of at most `T` rounds. -/
namespace Introspection.Script
open OracleComp OracleSpec Malleable
open scoped ENNReal

variable {X V K P N S M R W G : Type} {t : Nat}

namespace Construction
variable (c : Construction X V K P N S t W G)
variable [Fintype M] [Fintype R] [DecidableEq M] [DecidableEq R] [SampleableType W]
  [SampleableType R]

/-- The three steps for a fixed oracle `H`, key `k` and adversary tree `a`: the
    probability over the table `chal` and the nonces that `a` wins the real game is at
    most `Γ` times the probability that the tree of `B₁` wins the base game, plus the
    probability that the tree of `B₂` wins it, plus the two error terms. -/
theorem fixed_bound (sim : Simulator X V P N S t G W) (α Γ : ℝ≥0∞) (hα : c.ForgerBound α)
    (hΓ : c.Simulatable sim Γ) (T Qc : Nat) (H : X → V) (k : K) (a : Tree X V M R W G)
    (ha : a.Within Qc) :
    Pr{let chal ← $ᵗ (M × R → W); let ρs ← $ᵗ (Fin T → R)}[c.wins H chal k ρs a] ≤
      Γ * Pr{let chal ← $ᵗ (M × R → W); let ρ ← $ᵗ R; let s ← sim (c.base.pk k)}[
        Malleable.wins c.base H k (c.simTree chal ρ s a)] +
      Pr{let chal ← $ᵗ (M × R → W)}[Malleable.wins c.base H k (c.botTree chal a)] +
      (((Qc * T + T * (T - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card R + (Qc + 1) * α) := by
  let r (ρs : Fin T → R) (ws : Fin T → W) : Option (R × G × W) :=
    c.rounds H k (List.ofFn fun j => (ρs j, ws j))
  -- Step 3, after moving the table to the end
  have h3 :
      Pr{let chal ← $ᵗ (M × R → W); let ρs ← $ᵗ (Fin T → R); let ws ← $ᵗ (Fin T → W)}[
        c.varWin H chal k a (r ρs ws)] ≤ (Qc + 1) * α := by
    rw [pr_rotate ($ᵗ (M × R → W)) ($ᵗ (Fin T → R)) ($ᵗ (Fin T → W))
      fun chal ρs ws => c.varWin H chal k a (r ρs ws)]
    exact prEvent_bind_le' _ _ _ fun ρs _ => prEvent_bind_le' _ _ _ fun ws _ =>
      c.step3 α hα H k a Qc ha (r ρs ws) fun ρ g w h => c.rounds_search H k _ ρ g w h
  -- Step 2, for every table
  have h2 :
      Pr{let chal ← $ᵗ (M × R → W); let ρs ← $ᵗ (Fin T → R); let ws ← $ᵗ (Fin T → W)}[
        c.badH H chal k a (r ρs ws)] ≤
      Γ * Pr{let chal ← $ᵗ (M × R → W); let ρ ← $ᵗ R; let s ← sim (c.base.pk k)}[
        Malleable.wins c.base H k (c.simTree chal ρ s a)] +
      Pr{let chal ← $ᵗ (M × R → W)}[Malleable.wins c.base H k (c.botTree chal a)] := by
    have hb : Function.Bijective (Function.uncurry fun (ρs : Fin T → R) (ws : Fin T → W) =>
        (fun j => (ρs j, ws j) : Fin T → R × W)) :=
      ⟨fun x y h => Prod.ext (funext fun j => (Prod.mk.inj (congrFun h j)).1)
        (funext fun j => (Prod.mk.inj (congrFun h j)).2),
       fun rs => ⟨(fun j => (rs j).1, fun j => (rs j).2), rfl⟩⟩
    have key := prEvent_bind_le_combo ($ᵗ (M × R → W))
      (fun chal => do
        let ρs ← $ᵗ (Fin T → R)
        let ws ← $ᵗ (Fin T → W)
        pure (c.badH H chal k a (r ρs ws)))
      (fun chal => do
        let ρ ← $ᵗ R
        let s ← sim (c.base.pk k)
        pure (Malleable.wins c.base H k (c.simTree chal ρ s a)))
      (fun chal => pure (Malleable.wins c.base H k (c.botTree chal a))) Γ 0
      (fun chal _ => by
        have h := c.step2 sim Γ hΓ H k a chal T
        rw [← SampleableType.prEvent_uniformSample_pair_of_bijective hb
          (fun rs => c.badH H chal k a (c.rounds H k (List.ofFn rs)))] at h
        simpa only [prEvent_norm, add_zero] using h)
    simpa only [prEvent_norm, add_zero] using key
  calc
    _ ≤ Pr{let chal ← $ᵗ (M × R → W); let ρs ← $ᵗ (Fin T → R); let ws ← $ᵗ (Fin T → W)}[
          c.idealWin H chal k a (r ρs ws)] +
        ((Qc * T + T * (T - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card R := c.step1 H k a T Qc ha
    _ ≤ (Pr{let chal ← $ᵗ (M × R → W); let ρs ← $ᵗ (Fin T → R); let ws ← $ᵗ (Fin T → W)}[
          c.badH H chal k a (r ρs ws)] +
        Pr{let chal ← $ᵗ (M × R → W); let ρs ← $ᵗ (Fin T → R); let ws ← $ᵗ (Fin T → W)}[
          c.varWin H chal k a (r ρs ws)]) +
        ((Qc * T + T * (T - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card R := by
      gcongr
      have h := prEvent_or_le
        (do
          let chal ← $ᵗ (M × R → W)
          let ρs ← $ᵗ (Fin T → R)
          let ws ← $ᵗ (Fin T → W)
          pure (chal, ρs, ws) : ProbComp _)
        (fun z => c.badH H z.1 k a (r z.2.1 z.2.2))
        (fun z => c.varWin H z.1 k a (r z.2.1 z.2.2))
      refine le_trans ?_ (by simpa only [prEvent_norm] using h)
      exact prEvent_bind_mono' _ _ _ fun chal _ => prEvent_bind_mono' _ _ _ fun ρs _ =>
        prEvent_mono _ _ _ fun ws hw => c.idealWin_cover H chal k a _ hw
    _ ≤ (Γ * Pr{let chal ← $ᵗ (M × R → W); let ρ ← $ᵗ R; let s ← sim (c.base.pk k)}[
          Malleable.wins c.base H k (c.simTree chal ρ s a)] +
        Pr{let chal ← $ᵗ (M × R → W)}[Malleable.wins c.base H k (c.botTree chal a)] +
        (Qc + 1) * α) + ((Qc * T + T * (T - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card R := by
      gcongr
    _ = _ := by ring

variable [Fintype X] [DecidableEq X] [SampleableType V]

/-- **Theorem 2** (`thm:script`), without hidden oracle inputs and for a signer with at
    most `T` rounds. Let the search be simulatable with loss `Γ` by `sim`, and let `α` be
    the forger's bound. For every adversary that makes at most `Qc` queries to `chal`,
    its probability of winning the one-time unforgeability game is at most `Γ` times the
    advantage of `B₁` against the base scheme, plus the advantage of `B₂`, plus
    `(Qc * T + T (T - 1) / 2) / |R|`, plus `(Qc + 1) * α`. -/
theorem unforgeable (sim : Simulator X V P N S t G W) (α Γ : ℝ≥0∞) (hα : c.ForgerBound α)
    (hΓ : c.Simulatable sim Γ) (T Qc : Nat) (adv : Adversary X V P M R W G)
    (hadv : ∀ p, ∀ a ∈ support (adv p), a.Within Qc) :
    c.advantage T adv ≤
      Γ * Malleable.advantage c.base (c.simReduction sim adv) +
      Malleable.advantage c.base (c.botReduction adv) +
      ((Qc * T + T * (T - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card R + (Qc + 1) * α := by
  have hreal : c.advantage T adv = prEvent (do
      let H ← $ᵗ (X → V)
      let k ← c.base.keygen H
      let a ← adv (c.base.pk k)
      let chal ← $ᵗ (M × R → W)
      let ρs ← $ᵗ (Fin T → R)
      pure (c.wins H chal k ρs a)) := by
    simp only [advantage, experiment, prEvent_norm]
    refine prEvent_bind_congr' _ _ _ fun H => ?_
    have h := prEvent_swap ($ᵗ (M × R → W))
      (do let k ← c.base.keygen H; let a ← adv (c.base.pk k); pure (k, a))
      (fun chal ka => (fun ρs => c.wins H chal ka.1 ρs ka.2) <$> ($ᵗ (Fin T → R)))
    simpa only [prEvent_norm] using h
  have hsim : Malleable.advantage c.base (c.simReduction sim adv) = prEvent (do
      let H ← $ᵗ (X → V)
      let k ← c.base.keygen H
      let a ← adv (c.base.pk k)
      let chal ← $ᵗ (M × R → W)
      let ρ ← $ᵗ R
      let s ← sim (c.base.pk k)
      pure (Malleable.wins c.base H k (c.simTree chal ρ s a))) := by
    simp only [Malleable.advantage, Malleable.experiment, simReduction, prEvent_norm]
  have hbot : Malleable.advantage c.base (c.botReduction adv) = prEvent (do
      let H ← $ᵗ (X → V)
      let k ← c.base.keygen H
      let a ← adv (c.base.pk k)
      let chal ← $ᵗ (M × R → W)
      pure (Malleable.wins c.base H k (c.botTree chal a))) := by
    simp only [Malleable.advantage, Malleable.experiment, botReduction, prEvent_norm]
  rw [hreal, hsim, hbot, add_assoc]
  refine prEvent_bind_le_combo _ _ _ _ _ _ fun H _ => ?_
  refine prEvent_bind_le_combo _ _ _ _ _ _ fun k _ => ?_
  refine prEvent_bind_le_combo _ _ _ _ _ _ fun a ha => ?_
  have h := c.fixed_bound sim α Γ hα hΓ T Qc H k a (hadv _ a ha)
  simpa only [prEvent_norm] using h

/-- Theorem 2 with the base adversaries quantified, as in the paper. -/
theorem unforgeable_exists (sim : Simulator X V P N S t G W) (α Γ : ℝ≥0∞)
    (hα : c.ForgerBound α) (hΓ : c.Simulatable sim Γ) (T Qc : Nat)
    (adv : Adversary X V P M R W G) (hadv : ∀ p, ∀ a ∈ support (adv p), a.Within Qc) :
    ∃ B₁ B₂ : Malleable.Adversary X V P N S t,
      c.advantage T adv ≤
        Γ * Malleable.advantage c.base B₁ + Malleable.advantage c.base B₂ +
        ((Qc * T + T * (T - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card R + (Qc + 1) * α :=
  ⟨c.simReduction sim adv, c.botReduction adv, c.unforgeable sim α Γ hα hΓ T Qc adv hadv⟩

end Construction
end Introspection.Script
