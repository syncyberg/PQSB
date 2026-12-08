import Introspection.Retry.Game
import Introspection.Retry.Probability
import Introspection.SlotSummary

/-! How the success probability of a round on a fresh message relates to the
    simulated game. With independent attempt coins a round succeeds with
    probability `(1 - (1 - 1/D)^B)^k`. The real round on a fresh message agrees
    with it unless two attempts of the round share a signature and one of them
    is marked. -/
namespace Introspection.Retry
open OracleComp OracleSpec Collision Independent Products
open scoped ENNReal

section deterministic
variable {N S : Type}

theorem first_isSome (B : Nat) (m : Fin B → Bool) :
    (SlotSummary.first B m).isSome = true ↔ ∃ u, m u = true := by
  induction B with
  | zero => simp [SlotSummary.first]
  | succ B ih =>
    by_cases h0 : m 0 = true
    · simp only [SlotSummary.first,h0,ite_true,Option.isSome_some,true_iff]
      exact ⟨0,h0⟩
    · simp only [SlotSummary.first,h0]
      rw [ite_eq_right (by simp),Option.isSome_map,ih]
      constructor
      · rintro ⟨u,hu⟩
        exact ⟨u.succ,hu⟩
      · rintro ⟨u,hu⟩
        cases u using Fin.cases with
        | zero => exact absurd hu h0
        | succ u => exact ⟨u,hu⟩

/-- Without a collision on its trace, a real round on a fresh message returns
    what the round with independent coins returns. -/
theorem roundOk_eq_virtual [DecidableEq S] (sl : List (List (Attempt N S)))
    (h : NoColl (sign sl).virtualRun.2) : roundOk sl = (sign sl).virtualRun.1.isSome := by
  unfold roundOk
  rw [signing_coupling (sign sl) (fun _ => none) h
    (compatible_of_unqueried _ _ (fun _ _ => rfl))]

/-- The round with independent coins succeeds exactly when every slot has a
    zero digit among its `B` attempts. -/
theorem virtual_ok_iff {k B D : Nat} [NeZero D]
    (t : (Fin k → Fin B → Fin D) × (Fin k → Fin B → N × S)) :
    (sign (List.ofFn (slots t))).virtualRun.1.isSome = true ↔ ∀ i, ∃ u, t.1 i u = 0 := by
  have hs : (sign (List.ofFn (slots t))).virtualRun.1 = SlotSummary.combine (List.ofFn fun i =>
      (SlotSummary.first B (fun u => decide (t.1 i u = 0))).map (t.2 i)) := by
    rw [SlotSummary.signing,List.map_ofFn]
    congr 2
    funext i
    exact (SlotSummary.scan _ _).1
  rw [hs]
  constructor
  · intro h i
    by_contra hn
    have hnone : SlotSummary.first B (fun u => decide (t.1 i u = 0)) = none := by
      rw [← Option.not_isSome_iff_eq_none,first_isSome]
      simpa using hn
    rw [SlotSummary.combine_none i (by simp [hnone])] at h
    simp at h
  · intro h
    have h' : ∀ i, ∃ u, SlotSummary.first B (fun u => decide (t.1 i u = 0)) = some u :=
      fun i => Option.isSome_iff_exists.mp ((first_isSome _ _).mpr (by simpa using h i))
    choose u hu using h'
    rw [(SlotSummary.combine_eq (fun i => t.2 i (u i))).mpr (fun i => by simp [hu i])]
    rfl

end deterministic

section probability
variable {A : Type}

/-- Independent draws all satisfy an event with the product probability. -/
theorem draws_forall (sample : ProbComp A) (P : A → Prop) (n : Nat) :
    Pr{let v ← draws sample n}[∀ i, P (v i)] = Pr{let a ← sample}[P a] ^ n := by
  induction n with
  | zero =>
    rw [draws,pow_zero]
    simp
  | succ n ih =>
    rw [draws,pow_succ',← ih,← prEvent_bind_bind_and]
    simp only [prEvent_norm]
    refine congrArg prEvent (bind_congr fun a => ?_)
    refine congrArg (· <$> _) (funext fun tail => propext ?_)
    rw [Fin.forall_fin_succ]
    simp

variable {D : Nat} [NeZero D]

theorem digit_zero : Pr{let d ← $ᵗ Fin D}[d = 0] = (D : ℝ≥0∞)⁻¹ := by
  rw [SampleableType.prEvent_uniformSample_eq_singleton,Fintype.card_fin]

/-- A slot with `B` independent digits has a zero digit with probability
    `1 - (1 - 1/D)^B`. -/
theorem slot_marked_prob (B : Nat) :
    Pr{let row ← draws ($ᵗ Fin D) B}[∃ u, row u = 0] = 1 - (1 - (D : ℝ≥0∞)⁻¹) ^ B := by
  have h1 : Pr{let row ← draws ($ᵗ Fin D) B}[¬ ∃ u, row u = 0] = (1 - (D : ℝ≥0∞)⁻¹) ^ B := by
    rw [prEvent_congr (draws ($ᵗ Fin D) B) (fun row => ¬ ∃ u, row u = 0)
        (fun row => ∀ u, ¬ row u = 0) (fun row => not_exists),
      draws_forall ($ᵗ Fin D) (fun d => ¬ d = 0) B,prEvent_not_eq_one_sub,digit_zero]
  have h2 := prEvent_not_eq_one_sub (draws ($ᵗ Fin D) B) (fun row => ∃ u, row u = 0)
  rw [← h1,h2,ENNReal.sub_sub_cancel ENNReal.one_ne_top (prEvent_le_one _)]

end probability

section success
variable {K P N S : Type} {k B D : Nat} [NeZero D] [SampleableType N]

/-- In the simulated game, where every attempt has its own independent coin, a
    round succeeds with probability `(1 - (1 - 1/D)^B)^k`, for all keys. -/
theorem virtual_success (scheme : Scheme K P N S) (keys : Fin k → K) :
    Pr{let t ← tape scheme keys B D}[(sign (List.ofFn (slots t))).virtualRun.1.isSome = true] =
      (1 - (1 - (D : ℝ≥0∞)⁻¹) ^ B) ^ k := by
  rw [prEvent_congr _ _ _ (fun t => virtual_ok_iff t)]
  unfold tape
  simp only [prEvent_norm]
  rw [prEvent_bind_map_swap,OracleComp.prEvent_bind_const,
    draws_forall (draws ($ᵗ Fin D) B) (fun row => ∃ u, row u = 0) k,slot_marked_prob]

/-- The success probability of a real round on a fresh message is at least the
    simulated success probability `(1 - (1 - 1/D)^B)^k` minus the probability
    of a collision on the round's trace, for every key tuple. -/
theorem roundSuccess_ge [DecidableEq S] (scheme : Scheme K P N S) (keys : Fin k → K) :
    (1 - (1 - (D : ℝ≥0∞)⁻¹) ^ B) ^ k ≤ roundSuccess scheme keys B D +
      Pr{let t ← tape scheme keys B D}[¬ NoColl (sign (List.ofFn (slots t))).virtualRun.2] := by
  rw [← virtual_success scheme keys]
  refine (prEvent_mono _ _ (fun t => roundOk (List.ofFn (slots t)) = true ∨
    ¬ NoColl (sign (List.ofFn (slots t))).virtualRun.2) ?_).trans (prEvent_or_le _ _ _)
  intro t h
  by_cases hc : NoColl (sign (List.ofFn (slots t))).virtualRun.2
  · exact Or.inl (by rw [roundOk_eq_virtual _ hc]; exact h)
  · exact Or.inr hc

/-- If a round under the keys `keys` has a collision on its trace with
    probability at most `γ`, then `(1 - (1 - 1/D)^B)^k - γ` is a lower bound on
    its success probability on a fresh message. -/
theorem roundSuccess_ge_sub [DecidableEq S] (scheme : Scheme K P N S) (keys : Fin k → K)
    (γ : ℝ≥0∞)
    (hγ : Pr{let t ← tape scheme keys B D}[
      ¬ NoColl (sign (List.ofFn (slots t))).virtualRun.2] ≤ γ) :
    (1 - (1 - (D : ℝ≥0∞)⁻¹) ^ B) ^ k - γ ≤ roundSuccess scheme keys B D :=
  tsub_le_iff_right.mpr ((roundSuccess_ge scheme keys).trans (add_le_add le_rfl hγ))

end success
end Introspection.Retry
