import Introspection.Retry.Sharp

/-! The remark after Corollary 1: the number of rounds `T_ρ` of the ideal
    execution is dominated by a geometric variable with parameter `θ`, so
    `E[T_ρ] ≤ 1/θ` and `E[T_ρ(T_ρ−1)] ≤ 2/θ²`, for every cap. The nonce term is
    then at most `(q/θ + 1/θ²) / |R|`, independently of the cap on the rounds. -/
namespace Introspection.Retry
open OracleComp OracleSpec RowClient Collision Independent Products BaseGame
open scoped ENNReal

section sums

/-- Summation by parts for a distribution on `Fin n`: the mean of a partial
    sum is the sum of the increments weighted by the tail probabilities. -/
theorem tail_sum {n : Nat} (mx : ProbComp (Fin n)) (a : Fin n → ℝ≥0∞) :
    ∑ j, Pr{let J ← mx}[J = j] * ∑ i ∈ Finset.Iic j, a i =
      ∑ i, a i * Pr{let J ← mx}[i ≤ J] := by
  have htail (i : Fin n) :
      Pr{let J ← mx}[i ≤ J] = ∑ j ∈ Finset.Ici i, Pr{let J ← mx}[J = j] := by
    rw [← prEvent_exists_finset_eq_sum (Finset.Ici i) mx (fun j x => x = j)
      (fun x a _ b _ ha hb => ha.symm.trans hb)]
    exact prEvent_congr _ _ _ (fun x => by simp)
  simp_rw [htail,Finset.mul_sum]
  rw [Finset.sum_comm' (s' := fun i => Finset.Ici i) (t' := Finset.univ)
    (fun x y => by simp)]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- The weighted geometric sum `Σ i·(1-θ)^i` is at most `1/θ²`. -/
theorem weighted_geom_le (θ : ℝ≥0∞) (h0 : θ ≠ 0) (h1 : θ ≤ 1) (n : Nat) :
    ∑ i ∈ Finset.range n, (i : ℝ≥0∞) * (1 - θ) ^ i ≤ θ⁻¹ * θ⁻¹ := by
  have htop : θ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top h1
  have hθr : θ + (1 - θ) = 1 := add_tsub_cancel_of_le h1
  have hr1 : (1 - θ) ≤ 1 := tsub_le_self
  have step : ∀ n : Nat, ∑ i ∈ Finset.range n, (i : ℝ≥0∞) * (1 - θ) ^ i +
      n * (1 - θ) ^ n * θ⁻¹ ≤ θ⁻¹ * ∑ i ∈ Finset.range n, (1 - θ) ^ i := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have key : (n : ℝ≥0∞) * θ + (n + 1) * (1 - θ) ≤ n + 1 := by
        calc
          (n : ℝ≥0∞) * θ + (n + 1) * (1 - θ) = n * (θ + (1 - θ)) + (1 - θ) := by ring
          _ = n + (1 - θ) := by rw [hθr,mul_one]
          _ ≤ n + 1 := add_le_add le_rfl hr1
      have hstep : (n : ℝ≥0∞) * (1 - θ) ^ n + (n + 1) * (1 - θ) ^ (n + 1) * θ⁻¹ ≤
          n * (1 - θ) ^ n * θ⁻¹ + θ⁻¹ * (1 - θ) ^ n := by
        calc
          (n : ℝ≥0∞) * (1 - θ) ^ n + (n + 1) * (1 - θ) ^ (n + 1) * θ⁻¹ =
              (n * θ + (n + 1) * (1 - θ)) * ((1 - θ) ^ n * θ⁻¹) := by
            have : (n : ℝ≥0∞) * (1 - θ) ^ n = n * (1 - θ) ^ n * (θ * θ⁻¹) := by
              rw [ENNReal.mul_inv_cancel h0 htop,mul_one]
            rw [this]
            ring
          _ ≤ (n + 1) * ((1 - θ) ^ n * θ⁻¹) := mul_le_mul_left key _
          _ = _ := by ring
      rw [Finset.sum_range_succ,Finset.sum_range_succ,mul_add]
      push_cast
      calc
        _ = (∑ i ∈ Finset.range n, (i : ℝ≥0∞) * (1 - θ) ^ i) +
            ((n : ℝ≥0∞) * (1 - θ) ^ n + (n + 1) * (1 - θ) ^ (n + 1) * θ⁻¹) := by ring
        _ ≤ (∑ i ∈ Finset.range n, (i : ℝ≥0∞) * (1 - θ) ^ i) +
            (n * (1 - θ) ^ n * θ⁻¹ + θ⁻¹ * (1 - θ) ^ n) := add_le_add le_rfl hstep
        _ = (∑ i ∈ Finset.range n, (i : ℝ≥0∞) * (1 - θ) ^ i + n * (1 - θ) ^ n * θ⁻¹) +
            θ⁻¹ * (1 - θ) ^ n := by ring
        _ ≤ _ := add_le_add ih le_rfl
  calc
    _ ≤ ∑ i ∈ Finset.range n, (i : ℝ≥0∞) * (1 - θ) ^ i + n * (1 - θ) ^ n * θ⁻¹ :=
      le_self_add
    _ ≤ θ⁻¹ * ∑ i ∈ Finset.range n, (1 - θ) ^ i := step n
    _ ≤ θ⁻¹ * θ⁻¹ := by
      refine mul_le_mul_right ?_ _
      rw [← Fin.sum_univ_eq_sum_range (fun j => (1 - θ) ^ j) n]
      exact geom_sum_le θ h1 n

theorem two_mul_sum_Iic {n : Nat} (j : Fin n) :
    ∑ i ∈ Finset.Iic j, 2 * ((i : Nat) : ℝ≥0∞) =
      (((j : Nat) + 1 : Nat) : ℝ≥0∞) * ((((j : Nat) + 1 : Nat) : ℝ≥0∞) - 1) := by
  have h := Finset.sum_range_id_mul_two ((j : Nat) + 1)
  rw [Nat.range_succ_eq_Iic,← Fin.map_valEmbedding_Iic,Finset.sum_map,Nat.add_sub_cancel] at h
  have h1 : ((((j : Nat) + 1 : Nat) : ℝ≥0∞) - 1) = ((j : Nat) : ℝ≥0∞) := by
    rw [Nat.cast_add,Nat.cast_one,ENNReal.add_sub_cancel_right ENNReal.one_ne_top]
  rw [h1,← Nat.cast_mul,← h,Nat.cast_mul,Nat.cast_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_comm]; rfl

end sums

section rounds
variable {K P N S : Type} {k T B D : Nat} [NeZero D] [SampleableType N] [DecidableEq S]

/-- A lower bound on the success probability of a round is at most one. -/
theorem theta_le_one (scheme : Scheme K P N S) (θ : ℝ≥0∞)
    (hθ : ∀ keys : Fin k → K, (∀ i, keys i ∈ support scheme.keygen) →
      θ ≤ roundSuccess scheme keys B D) : θ ≤ 1 := by
  have hpos : 0 < Pr{let _ ← draws scheme.keygen k}[True] := by
    rw [prEvent_true_eq_one]
    exact zero_lt_one
  obtain ⟨keys,hkeys,_⟩ := (prEvent_pos_iff _ _).mp hpos
  exact (hθ keys (Sampled.draws_support _ keys hkeys)).trans (prEvent_le_one _)

/-- The ideal execution reaches round `i` only if the `i` rounds before it
    fail on a fresh message, which has probability at most `(1-θ)^i`. -/
theorem stop_tail (scheme : Scheme K P N S) (θ : ℝ≥0∞)
    (hθ : ∀ keys : Fin k → K, (∀ i, keys i ∈ support scheme.keygen) →
      θ ≤ roundSuccess scheme keys B D) (i : Fin (T+1)) :
    Pr{let J ← idealStop scheme k T B D}[i ≤ J] ≤ (1 - θ) ^ (i : Nat) := by
  unfold idealStop
  apply prEvent_bind_le_of_forall_le_of_support
  intro keys hkeys
  simp only [← map_eq_pure_bind,prEvent_map]
  have h := draws_prefix (tape scheme keys B D)
    (fun t => roundOk (List.ofFn (slots t)) = false) (fun _ => True)
    (1 - roundSuccess scheme keys B D) (fail_prob scheme keys).le i
  calc
    _ ≤ Pr{let tapes ← draws (tape scheme keys B D) (T+1)}[
          (∀ i', i' < i → roundOk (List.ofFn (slots (tapes i'))) = false) ∧ True] :=
      prEvent_mono _ _ _ (fun tapes hle =>
        ⟨fun i' hi' => (stopIndex_spec T _).1 i' (lt_of_lt_of_le hi' hle),trivial⟩)
    _ ≤ (1 - roundSuccess scheme keys B D) ^ (i : Nat) *
          Pr{let _ ← tape scheme keys B D}[True] := h
    _ ≤ (1 - roundSuccess scheme keys B D) ^ (i : Nat) * 1 :=
      mul_le_mul_right (prEvent_le_one _) _
    _ ≤ _ := by
      rw [mul_one]
      exact pow_le_pow_left' (tsub_le_tsub_left
        (hθ keys (Sampled.draws_support _ keys hkeys)) 1) _

/-- `E[T_ρ] ≤ 1/θ`, for every cap on the number of rounds. -/
theorem roundsMean_id_le (scheme : Scheme K P N S) (θ : ℝ≥0∞)
    (hθ : ∀ keys : Fin k → K, (∀ i, keys i ∈ support scheme.keygen) →
      θ ≤ roundSuccess scheme keys B D) :
    roundsMean scheme k T B D (fun t => (t : ℝ≥0∞)) ≤ θ⁻¹ := by
  have h1 := theta_le_one scheme θ hθ
  have hrw (j : Fin (T+1)) :
      (((j : Nat) + 1 : Nat) : ℝ≥0∞) = ∑ i ∈ Finset.Iic j, (1 : ℝ≥0∞) := by
    rw [Finset.sum_const,Fin.card_Iic,nsmul_eq_mul,mul_one]
  unfold roundsMean
  simp_rw [hrw]
  rw [tail_sum]
  calc
    _ ≤ ∑ i : Fin (T+1), (1 - θ) ^ (i : Nat) :=
      Finset.sum_le_sum fun i _ => by rw [one_mul]; exact stop_tail scheme θ hθ i
    _ ≤ θ⁻¹ := geom_sum_le θ h1 (T+1)

/-- `E[T_ρ(T_ρ−1)] ≤ 2/θ²`, for every cap on the number of rounds. -/
theorem roundsMean_sq_le (scheme : Scheme K P N S) (θ : ℝ≥0∞)
    (hθ : ∀ keys : Fin k → K, (∀ i, keys i ∈ support scheme.keygen) →
      θ ≤ roundSuccess scheme keys B D) :
    roundsMean scheme k T B D (fun t => (t : ℝ≥0∞) * ((t : ℝ≥0∞) - 1)) ≤
      2 * (θ⁻¹ * θ⁻¹) := by
  by_cases h0 : θ = 0
  · subst h0
    simp
  have h1 := theta_le_one scheme θ hθ
  unfold roundsMean
  simp_rw [← two_mul_sum_Iic]
  rw [tail_sum]
  calc
    _ ≤ ∑ i : Fin (T+1), 2 * (((i : Nat) : ℝ≥0∞) * (1 - θ) ^ (i : Nat)) :=
      Finset.sum_le_sum fun i _ => by
        rw [mul_assoc]
        exact mul_le_mul_right (mul_le_mul_right (stop_tail scheme θ hθ i) _) _
    _ = 2 * ∑ i ∈ Finset.range (T+1), (i : ℝ≥0∞) * (1 - θ) ^ i := by
      rw [← Finset.mul_sum,Fin.sum_univ_eq_sum_range (fun i => (i : ℝ≥0∞) * (1 - θ) ^ i) (T+1)]
    _ ≤ _ := mul_le_mul_right (weighted_geom_le θ h0 h1 (T+1)) _

end rounds

section uniform
variable {K P M₀ R N S : Type} {k T B D : Nat} [NeZero D] [SampleableType N]
variable [Fintype M₀] [Fintype R] [Fintype S] [DecidableEq M₀] [DecidableEq R] [DecidableEq S]
variable [SampleableType R]

/-- Corollary 1, generic form, with the nonce term of the remark that follows
    it: `Adv(retry, A) ≤ θ⁻¹ · Adv(single round, A') + (q/θ + 1/θ²) / |R|`. The
    bound does not depend on the cap `T ≥ 1` on the number of rounds. -/
theorem retry_bound_uniform [Nonempty R] (scheme : Scheme K P N S)
    (client : AdversaryGen P M₀ R N S k) (q : Nat) (θ : ℝ≥0∞) (hT : 0 < T)
    (hθ : ∀ keys : Fin k → K, (∀ i, keys i ∈ support scheme.keygen) →
      θ ≤ roundSuccess scheme keys B D)
    (hq : ∀ pk a, a ∈ support (client pk) → ∀ reply, Within reply a q) :
    Pr{let w ← experiment scheme client T B D}[w.win scheme.verify] ≤
      θ⁻¹ * Pr{let w ← Sampled.experiment scheme (reduction client) B D}[
          w.realWin scheme.verify] +
        (q * θ⁻¹ + θ⁻¹ * θ⁻¹ : ℝ≥0∞) / Fintype.card R := by
  obtain ⟨T,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hT)
  refine (retry_bound_expected scheme client q θ hθ hq).trans (add_le_add le_rfl ?_)
  refine ENNReal.div_le_div_right (add_le_add
    (mul_le_mul_right (roundsMean_id_le scheme θ hθ) _) ?_) _
  calc
    _ ≤ 2 * (θ⁻¹ * θ⁻¹) / 2 := ENNReal.div_le_div_right (roundsMean_sq_le scheme θ hθ) _
    _ = θ⁻¹ * θ⁻¹ := by
      rw [mul_comm,ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)]

/-- Corollary 1 of the paper, combined with the one-round theorem, with a
    bound that is independent of the cap `T ≥ 1` on the number of rounds. -/
theorem corollary_one_uniform [NeZero k] [Fintype K] [Fintype N] [Nonempty M₀] [Nonempty R]
    [Nonempty S] [DecidableEq N] (scheme : Scheme K P N S)
    (client : AdversaryGen P M₀ R N S k) (q ell : Nat) (θ : ℝ≥0∞) (hB : 0 < B) (hT : 0 < T)
    (hN : Fintype.card N = 2^ell)
    (hθ : ∀ keys : Fin k → K, (∀ i, keys i ∈ support scheme.keygen) →
      θ ≤ roundSuccess scheme keys B D)
    (hq : ∀ pk a, a ∈ support (client pk) → ∀ reply, Within reply a q) :
    ∃ best : Attacker P N S,
      Pr{let w ← experiment scheme client T B D}[w.win scheme.verify] ≤
        θ⁻¹ * ((q+1 : ℝ≥0∞)/D^k + (k^2*D : Nat)*advantage scheme best +
          (k*D : Nat)/(2 : ℝ≥0∞)^ell) +
        (q * θ⁻¹ + θ⁻¹ * θ⁻¹ : ℝ≥0∞) / Fintype.card R := by
  obtain ⟨best,hbest⟩ := theorem_five (B := B) (D := D) scheme (reduction client) q ell hB hN
    (reduction_within client q hq)
  exact ⟨best,(retry_bound_uniform scheme client q θ hT hθ hq).trans
    (add_le_add (mul_le_mul_right hbest _) le_rfl)⟩

end uniform
end Introspection.Retry
