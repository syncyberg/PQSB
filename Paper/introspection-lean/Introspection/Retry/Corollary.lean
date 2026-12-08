import Introspection.Retry.Reduction
import Introspection.Retry.Success
import Introspection.TheoremFive

/-! Corollary 1 of the paper: one-time unforgeability of the signer that
    retries with fresh nonces, from the one-round theorem. -/
namespace Introspection.Retry
open OracleComp OracleSpec RowClient Collision BaseGame
open scoped ENNReal

theorem choose_two_cast (n : Nat) :
    ((n.choose 2 : Nat) : ℝ≥0∞) = (n : ℝ≥0∞) * ((n : ℝ≥0∞) - 1) / 2 := by
  rw [ENNReal.eq_div_iff (by norm_num) (by norm_num)]
  have h : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right,Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
  have h1 : ((n : ℝ≥0∞) - 1) = ((n - 1 : Nat) : ℝ≥0∞) := by
    rw [ENNReal.natCast_sub,Nat.cast_one]
  rw [h1]
  exact_mod_cast h

section
variable {K P M₀ R N S : Type} {k B D T : Nat} [NeZero D]
variable [Fintype M₀] [Fintype R] [Fintype S] [SampleableType N] [SampleableType R]
variable [DecidableEq M₀] [DecidableEq R] [DecidableEq S]

omit [NeZero D] [Fintype M₀] [Fintype R] [Fintype S] [SampleableType N] [DecidableEq M₀]
  [DecidableEq R] [DecidableEq S] in
/-- The reduction keeps the query budget `q`. -/
theorem reduction_within (client : AdversaryGen P M₀ R N S k) (q : Nat)
    (hq : ∀ pk a, a ∈ support (client pk) → ∀ reply, Within reply a q) :
    ∀ pk a, a ∈ support (reduction client pk) → ∀ reply, RowClient.Within reply a q := by
  intro pk a ha reply
  unfold reduction at ha
  rw [mem_support_bind_iff] at ha
  obtain ⟨adv,hadv,ha⟩ := ha
  rw [mem_support_bind_iff] at ha
  obtain ⟨ρ,_,ha⟩ := ha
  simp only [support_pure,Set.mem_singleton_iff] at ha
  subst a
  exact reduce_within ρ adv q reply (hq pk adv hadv _)

/-- Corollary 1, generic form: for a signer capped at `T ≥ 1` rounds,
    `Adv(retry scheme, A) ≤ θ⁻¹ · Adv(single-round scheme, A') + ε_ρ`, with the
    explicit reduction `A' = reduction client` and
    `ε_ρ = (q·T + T·(T−1)/2) / |R|`. -/
theorem retry_bound [Nonempty R] (scheme : Scheme K P N S) (client : AdversaryGen P M₀ R N S k)
    (q : Nat) (θ : ℝ≥0∞) (hT : 0 < T)
    (hθ : ∀ keys : Fin k → K, (∀ i, keys i ∈ support scheme.keygen) →
      θ ≤ roundSuccess scheme keys B D)
    (hq : ∀ pk a, a ∈ support (client pk) → ∀ reply, Within reply a q) :
    Pr{let w ← experiment scheme client T B D}[w.win scheme.verify] ≤
      θ⁻¹ * Pr{let w ← Sampled.experiment scheme (reduction client) B D}[
          w.realWin scheme.verify] +
        (q * T + T * (T - 1) / 2 : ℝ≥0∞) / Fintype.card R := by
  obtain ⟨T,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hT)
  refine (retry_reduction scheme client q θ hθ hq).trans (le_of_eq ?_)
  rw [choose_two_cast,mul_comm ((T+1 : Nat) : ℝ≥0∞) (q : ℝ≥0∞)]

/-- Corollary 1 of the paper for the signer of Construction 1 capped at
    `T ≥ 1` rounds, combined with the one-round theorem. `θ` is a lower bound,
    over all key tuples, on the probability that one round succeeds on a fresh
    message. The client makes one signing request and at most `q` puzzle
    queries. -/
theorem corollary_one [NeZero k] [Fintype K] [Fintype N] [Nonempty M₀] [Nonempty R] [Nonempty S]
    [DecidableEq N] (scheme : Scheme K P N S) (client : AdversaryGen P M₀ R N S k)
    (q ell : Nat) (θ : ℝ≥0∞) (hB : 0 < B) (hT : 0 < T) (hN : Fintype.card N = 2^ell)
    (hθ : ∀ keys : Fin k → K, (∀ i, keys i ∈ support scheme.keygen) →
      θ ≤ roundSuccess scheme keys B D)
    (hq : ∀ pk a, a ∈ support (client pk) → ∀ reply, Within reply a q) :
    ∃ best : Attacker P N S,
      Pr{let w ← experiment scheme client T B D}[w.win scheme.verify] ≤
        θ⁻¹ * ((q+1 : ℝ≥0∞)/D^k + (k^2*D : Nat)*advantage scheme best +
          (k*D : Nat)/(2 : ℝ≥0∞)^ell) +
        (q * T + T * (T - 1) / 2 : ℝ≥0∞) / Fintype.card R := by
  obtain ⟨best,hbest⟩ := theorem_five (B := B) (D := D) scheme (reduction client) q ell hB hN
    (reduction_within client q hq)
  exact ⟨best,(retry_bound scheme client q θ hT hθ hq).trans
    (add_le_add (mul_le_mul_right hbest _) le_rfl)⟩

/-- Corollary 1 with `θ` read off the simulated game. If, for every key tuple,
    a round has a collision on its trace with probability at most `γ`, then
    `θ = (1 - (1 - 1/D)^B)^k - γ` is a valid lower bound on the success
    probability of a round on a fresh message. -/
theorem corollary_one_simulated [NeZero k] [Fintype K] [Fintype N] [Nonempty M₀] [Nonempty R]
    [Nonempty S] [DecidableEq N] (scheme : Scheme K P N S)
    (client : AdversaryGen P M₀ R N S k) (q ell : Nat) (γ : ℝ≥0∞) (hB : 0 < B) (hT : 0 < T)
    (hN : Fintype.card N = 2^ell)
    (hγ : ∀ keys : Fin k → K, (∀ i, keys i ∈ support scheme.keygen) →
      Pr{let t ← tape scheme keys B D}[
        ¬ NoColl (sign (List.ofFn (slots t))).virtualRun.2] ≤ γ)
    (hq : ∀ pk a, a ∈ support (client pk) → ∀ reply, Within reply a q) :
    ∃ best : Attacker P N S,
      Pr{let w ← experiment scheme client T B D}[w.win scheme.verify] ≤
        ((1 - (1 - (D : ℝ≥0∞)⁻¹) ^ B) ^ k - γ)⁻¹ *
          ((q+1 : ℝ≥0∞)/D^k + (k^2*D : Nat)*advantage scheme best +
            (k*D : Nat)/(2 : ℝ≥0∞)^ell) +
        (q * T + T * (T - 1) / 2 : ℝ≥0∞) / Fintype.card R :=
  corollary_one scheme client q ell _ hB hT hN
    (fun keys hk => roundSuccess_ge_sub scheme keys γ (hγ keys hk)) hq

end
end Introspection.Retry
