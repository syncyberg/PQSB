import Introspection.Script.Main

/-! A toy instance of Construction 2 for which the two hypotheses of Theorem 2 hold with
    `α = 1/2` and `Γ = 1`. It shows that the hypotheses of `Construction.unforgeable` can
    be satisfied together, with `α < 1` and a finite `Γ`.

    The challenge is one bit. A round succeeds exactly at the challenge `true`, and the
    puzzle check accepts exactly the challenge `true`. The base scheme has one component
    and a single signature; every pair is a variant once that component is released. -/
namespace Introspection.Script.Toy
open OracleComp OracleSpec Malleable
open scoped ENNReal

/-- The base scheme: one component, one selection, one signature, which always verifies.
    The variants of a nonempty set of answered requests are all pairs. -/
def base : Malleable.Scheme Unit Unit Unit Unit Unit Unit 1 where
  keygen := fun _ => pure ()
  pk := id
  sign := fun _ _ _ _ => ()
  allowed := fun _ _ _ => true
  verify := fun _ _ _ _ => true
  mall := fun _ _ τ => {_x | ∃ i, (τ i).isSome = true}
  mall_mono := by
    rintro H p τ τ' h x ⟨i, hi⟩
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hi
    exact ⟨i, by rw [h i y hy]; rfl⟩
  mall_empty := by
    intro H p
    ext x
    simp [Requests.empty]
  mall_self := by
    intro H k n _
    exact ⟨0, rfl⟩

/-- The toy construction: a round finds the only payload exactly at the challenge `true`,
    and the puzzle check accepts exactly the challenge `true`. -/
def toy : Construction Unit Unit Unit Unit Unit Unit 1 Bool Unit where
  base := base
  search := fun _ _ w => if w then some () else none
  baseOf := fun _ => (fun _ => (), fun _ => ())
  check := fun _ w _ => w
  search_sign := by
    intro H k w g _
    rfl

/-- The simulator: request the only component, and output the only payload with the
    challenge `true`. -/
def sim : Simulator Unit Unit Unit Unit Unit 1 Unit Bool :=
  fun _ => pure (.request 0 () fun _ => .done ((), true))

/-- Hypothesis 1 holds for the toy construction with `α = 1/2`. -/
theorem forgerBound : toy.ForgerBound (2 : ℝ≥0∞)⁻¹ := by
  intro H k g₀ _
  have h := SampleableType.prEvent_uniformSample_eq_singleton true
  rw [Fintype.card_bool] at h
  rw [show ((2 : ℕ) : ℝ≥0∞) = 2 from rfl] at h
  rw [← h]
  refine prEvent_mono _ _ _ fun w hw => ?_
  obtain ⟨g, hc, -, -⟩ := hw
  exact hc

theorem half_lt_one : (2 : ℝ≥0∞)⁻¹ < 1 := by
  rw [ENNReal.inv_lt_one]
  exact ENNReal.one_lt_two

/-- Hypothesis 2 holds for the toy construction with the loss `Γ = 1`. -/
theorem simulatable : toy.Simulatable sim 1 := by
  classical
  refine ⟨?_, ?_⟩
  · intro H k s hs
    simp only [sim, support_pure, Set.mem_singleton_iff] at hs
    subst hs
    refine ⟨(), true, ?_⟩
    simp only [SimTree.run, Requests.empty, toy, base, Option.isNone_none,
      Bool.and_self, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, true_and]
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    simp [Construction.full]
  · intro H k E
    have hout : toy.simOut H k (.request 0 () fun _ => .done ((), true)) = some ((), true) := by
      simp [Construction.simOut, SimTree.run, Requests.empty, toy, base]
    by_cases hE : ((), true) ∈ E
    · have hs : Pr{let s ← sim (toy.base.pk k)}[∃ o ∈ toy.simOut H k s, o ∈ E] = 1 := by
        simp only [sim, map_pure, prEvent_pure_prop, hout]
        simp [hE]
      rw [hs, one_mul, mul_one]
      refine prEvent_mono _ _ _ fun w hw => ?_
      obtain ⟨g, hg, -⟩ := hw
      rw [hg]
      rfl
    · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_not _ _ fun w hw => hE ?_) zero_le
      obtain ⟨g, hg, hm⟩ := hw
      cases w with
      | false => simp [toy] at hg
      | true => exact hm

/-- Theorem 2 applies to the toy construction, with `α = 1/2` and `Γ = 1`. -/
theorem unforgeable {M R : Type} [Fintype M] [Fintype R] [DecidableEq M] [DecidableEq R]
    [SampleableType R] (T Qc : Nat) (adv : Adversary Unit Unit Unit M R Bool Unit)
    (hadv : ∀ p, ∀ a ∈ support (adv p), a.Within Qc) :
    toy.advantage T adv ≤
      1 * Malleable.advantage toy.base (toy.simReduction sim adv) +
      Malleable.advantage toy.base (toy.botReduction adv) +
      ((Qc * T + T * (T - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card R + (Qc + 1) * (2 : ℝ≥0∞)⁻¹ :=
  toy.unforgeable sim _ 1 forgerBound simulatable T Qc adv hadv

end Introspection.Script.Toy
