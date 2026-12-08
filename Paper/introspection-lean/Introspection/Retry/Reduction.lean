import Introspection.Retry.Coupling
import Introspection.Retry.Probability

/-! The reduction of Corollary 1: the retry game is won with probability at
    most `θ⁻¹` times the probability that the reduction `A'` wins the
    single-round game, plus the probability of the nonce events. -/
namespace Introspection.Retry
open OracleComp OracleSpec RowClient Collision Independent Products
open scoped ENNReal

section budget
variable {M₀ R N S : Type} [DecidableEq M₀] [DecidableEq R] [DecidableEq S]

/-- The queries before the request and the queries after the reply of a single
    round together stay within the client's budget. -/
theorem nonce_lengths (base : (M₀ × R) × S → Bool) (adv : Adversary M₀ R N S) (q : Nat)
    (hq : ∀ reply, Within reply adv q) (sl : List (List (Attempt N S))) (r : R) :
    (preNonces base adv).length + (postNonces base sl (reduce r adv)).length ≤ q := by
  unfold preNonces postNonces
  simp only [observe_reduce,List.length_map]
  cases hp : (observe adv base).1 with
  | finish c =>
    have h := within_length adv q base none (hq none)
    simp only [hp] at h
    simpa [lift] using h
  | request m next =>
    simp only [lift,List.length_map]
    have h := within_length adv q base
      (((sign sl).real (preCache base (m,r) (observe adv base).2)).1.map (fun ps => (r,ps)))
      (hq _)
    simp only [hp] at h
    exact h _

end budget

section sampled
variable {K P M₀ R N S : Type} {k T B D : Nat} [NeZero D] [SampleableType N]
variable [Fintype M₀] [Fintype R] [Fintype S] [DecidableEq M₀] [DecidableEq R] [DecidableEq S]
variable [SampleableType R]

/-- The nonce events have probability at most `((T+1)·q + C(T+1,2)) / |R|` in
    the retry experiment with `T+1` rounds. -/
theorem bad_bound [Nonempty R] (scheme : Scheme K P N S) (client : AdversaryGen P M₀ R N S k) (q : Nat)
    (hq : ∀ pk a, a ∈ support (client pk) → ∀ reply, Within reply a q) :
    Pr{let w ← experiment scheme client (T+1) B D}[w.bad] ≤
      (((T+1 : Nat) * q : ℝ≥0∞) + ((T+1).choose 2 : Nat)) / Fintype.card R := by
  unfold experiment
  apply prEvent_bind_le_of_forall_le
  intro keys
  apply prEvent_bind_le_of_forall_le
  intro tapes
  apply prEvent_bind_le_of_forall_le_of_support
  intro adv hadv
  apply prEvent_bind_le_of_forall_le
  intro table
  simp only [← map_eq_pure_bind,prEvent_map]
  let base : (M₀ × R) × S → Bool := fun x => decide (table x.1 x.2 = 0)
  let sl (j : Fin (T+1)) : List (List (Attempt N S)) := List.ofFn (slots (tapes j))
  let j₀ : Fin (T+1) := stopIndex T (fun j => roundOk (sl j))
  let pre := preNonces base adv
  let post (r : R) := postNonces base (sl j₀) (reduce r adv)
  calc
    _ ≤ Pr{let ρ ← draws ($ᵗ R) (T+1)}[(∃ i, ρ i ∈ pre ∨ (i ≠ j₀ ∧ ρ i ∈ post (ρ j₀))) ∨
          ∃ i i', i < i' ∧ ρ i = ρ i'] := by
      apply prEvent_mono
      intro ρ hbad
      rcases hbad with ⟨i,_,hi⟩ | ⟨i,i',hlt,_,he⟩ | ⟨i,hlt,hi⟩
      · exact Or.inl ⟨i,Or.inl hi⟩
      · exact Or.inr ⟨i,i',hlt,he⟩
      · exact Or.inl ⟨i,Or.inr ⟨ne_of_lt hlt,hi⟩⟩
    _ ≤ _ := (prEvent_or_le _ _ _).trans ?_
  rw [ENNReal.add_div]
  exact add_le_add
    (hit_bound (T+1) q j₀ pre post (fun r => nonce_lengths base adv q (hq _ _ hadv) _ r))
    (coll_bound (T+1))

/-- The retry experiment after key generation. -/
noncomputable def afterKeys (scheme : Scheme K P N S) (client : AdversaryGen P M₀ R N S k)
    (T B D : Nat) [NeZero D] (keys : Fin k → K) : ProbComp (Execution P M₀ R N S k T) := do
  let tapes ← draws (tape scheme keys B D) T
  let adv ← client (fun i => scheme.pk (keys i))
  let table ← $ᵗ (M₀ × R → S → Fin D)
  let nonces ← draws ($ᵗ R) T
  return prepare scheme keys tapes adv table nonces

/-- The single-round experiment of the reduction `A'` after key generation:
    one tape, the client's coins, the table and the nonce of `A'`. -/
noncomputable def singleAfterKeys (scheme : Scheme K P N S) (client : AdversaryGen P M₀ R N S k)
    (B D : Nat) [NeZero D] (keys : Fin k → K) :
    ProbComp (Security.Execution P (M₀ × R) N S k) := do
  let t ← tape scheme keys B D
  let adv ← client (fun i => scheme.pk (keys i))
  let table ← $ᵗ (M₀ × R → S → Fin D)
  let ρ ← $ᵗ R
  return Sampled.prepare scheme (fun i => (keys i,t.2 i)) t.1 table (reduce ρ adv)

/-- Under fixed keys the rounds are independent. The rounds before `j` all fail
    on a fresh message and the reduction wins the single-round game of round
    `j` with probability at most `c^j` times its winning probability, where `c`
    bounds the probability that a round fails on a fresh message. -/
theorem round_term (scheme : Scheme K P N S) (client : AdversaryGen P M₀ R N S k)
    (keys : Fin k → K) (c : ℝ≥0∞)
    (hc : Pr{let t ← tape scheme keys B D}[roundOk (List.ofFn (slots t)) = false] ≤ c)
    (j : Fin T) :
    Pr{let w ← afterKeys scheme client T B D keys}[
        (∀ i, i < j → w.ok i = false) ∧ (w.round j).realWin scheme.verify] ≤
      c ^ (j : Nat) *
        Pr{let w ← singleAfterKeys scheme client B D keys}[w.realWin scheme.verify] := by
  unfold afterKeys singleAfterKeys
  simp only [map_bind,map_pure]
  conv_lhs => rw [pr_swap3]
  conv_rhs => rw [pr_swap3]
  apply pr_bind_le_mul
  intro adv _
  apply pr_bind_le_mul
  intro table _
  let F (ρ : R) : ProbComp Prop := do
    let t ← tape scheme keys B D
    pure ((Sampled.prepare scheme (fun i => (keys i,t.2 i)) t.1 table (reduce ρ adv)).realWin
      scheme.verify)
  have hm := EvalDistEq.pr (first_marginal ($ᵗ R) j F)
  refine le_trans ?_ (le_of_eq (congrArg (fun x => c ^ (j : Nat) * x) hm))
  apply pr_bind_le_mul
  intro nonces _
  have h := draws_prefix (tape scheme keys B D)
    (fun t => roundOk (List.ofFn (slots t)) = false)
    (fun t => (Sampled.prepare scheme (fun i => (keys i,t.2 i)) t.1 table
      (reduce (nonces j) adv)).realWin scheme.verify) c hc j
  simp only [F,bind_pure_comp]
  exact h

omit [Fintype M₀] [Fintype R] [Fintype S] [DecidableEq M₀] [DecidableEq R] [SampleableType R] in
theorem fail_prob (scheme : Scheme K P N S) (keys : Fin k → K) :
    Pr{let t ← tape scheme keys B D}[roundOk (List.ofFn (slots t)) = false] =
      1 - roundSuccess scheme keys B D := by
  unfold roundSuccess
  rw [← prEvent_not_eq_one_sub]
  exact prEvent_congr _ _ _ (fun t => by simp)

/-- Under fixed keys whose rounds succeed on a fresh message with probability
    at least `θ`: some round is preceded only by rounds that fail on a fresh
    message and has the reduction win its single-round game, with probability
    at most `θ⁻¹` times the winning probability of the reduction. -/
theorem main_term (scheme : Scheme K P N S) (client : AdversaryGen P M₀ R N S k)
    (keys : Fin k → K) (θ : ℝ≥0∞) (hθ : θ ≤ roundSuccess scheme keys B D) :
    Pr{let w ← afterKeys scheme client T B D keys}[
        ∃ j, (∀ i, i < j → w.ok i = false) ∧ (w.round j).realWin scheme.verify] ≤
      θ⁻¹ * Pr{let w ← singleAfterKeys scheme client B D keys}[w.realWin scheme.verify] := by
  calc
    _ ≤ ∑ j : Fin T, Pr{let w ← afterKeys scheme client T B D keys}[
          (∀ i, i < j → w.ok i = false) ∧ (w.round j).realWin scheme.verify] :=
      prEvent_exists_le _ _
    _ ≤ ∑ j : Fin T, (1 - roundSuccess scheme keys B D) ^ (j : Nat) *
          Pr{let w ← singleAfterKeys scheme client B D keys}[w.realWin scheme.verify] :=
      Finset.sum_le_sum fun j _ => round_term scheme client keys _ (fail_prob scheme keys).le j
    _ = (∑ j : Fin T, (1 - roundSuccess scheme keys B D) ^ (j : Nat)) *
          Pr{let w ← singleAfterKeys scheme client B D keys}[w.realWin scheme.verify] :=
      (Finset.sum_mul _ _ _).symm
    _ ≤ (roundSuccess scheme keys B D)⁻¹ *
          Pr{let w ← singleAfterKeys scheme client B D keys}[w.realWin scheme.verify] :=
      mul_le_mul_left (geom_sum_le _ (prEvent_le_one _) T) _
    _ ≤ _ := mul_le_mul_left (ENNReal.inv_le_inv.mpr hθ) _

omit [DecidableEq M₀] [DecidableEq R] [DecidableEq S] in
/-- The single-round experiment of the reduction `A'`, with the keys sampled
    first. This is `Sampled.experiment` with its independent draws reordered. -/
theorem single_law (scheme : Scheme K P N S) (client : AdversaryGen P M₀ R N S k) :
    Sampled.experiment scheme (reduction client) B D =ᵈ
      (draws scheme.keygen k >>= singleAfterKeys scheme client B D) := by
  unfold Sampled.experiment
  refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
  unfold bank
  rw [← const_seq]
  refine (defer_seq (fun _ => scheme.keygen) (fun _ key => draws (one scheme key) B) _).trans ?_
  rw [const_seq]
  apply EvalDistEq.bind_right
  intro keys
  unfold singleAfterKeys tape reduction
  simp only [bind_assoc,pure_bind]
  refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
  apply EvalDistEq.bind_right
  intro marks
  apply EvalDistEq.bind_right
  intro sigs
  apply EvalDistEq.bind_right
  intro adv
  exact OracleComp.EvalDistEq.bind_bind_swap _ _ _

/-- The conditioning step of Corollary 1 for a signer with `T+1` rounds. If
    every key tuple that key generation can output has rounds that succeed on a
    fresh message with probability at least `θ`, the retry game is won with
    probability at most `θ⁻¹` times the probability that the reduction `A'`
    wins the single-round game, plus the probability of the nonce events. -/
theorem win_le_single_add_bad (scheme : Scheme K P N S)
    (client : AdversaryGen P M₀ R N S k) (θ : ℝ≥0∞)
    (hθ : ∀ keys : Fin k → K, (∀ i, keys i ∈ support scheme.keygen) →
      θ ≤ roundSuccess scheme keys B D) :
    Pr{let w ← experiment scheme client (T+1) B D}[w.win scheme.verify] ≤
      θ⁻¹ * Pr{let w ← Sampled.experiment scheme (reduction client) B D}[
          w.realWin scheme.verify] +
        Pr{let w ← experiment scheme client (T+1) B D}[w.bad] := by
  calc
    _ ≤ Pr{let w ← experiment scheme client (T+1) B D}[
          (∃ j, (∀ i, i < j → w.ok i = false) ∧ (w.round j).realWin scheme.verify) ∨ w.bad] :=
      prEvent_mono _ _ _ (fun w h => w.win_cover scheme.verify h)
    _ ≤ _ := (prEvent_or_le _ _ _).trans (add_le_add ?_ le_rfl)
  rw [(single_law scheme client).prEvent_eq]
  exact prEvent_bind_le_mul (draws scheme.keygen k) _ _ _ _ θ⁻¹ (fun keys hkeys =>
    main_term scheme client keys θ (hθ keys (Sampled.draws_support _ keys hkeys)))

/-- The reduction of Corollary 1 for a signer with `T+1` rounds, with the
    nonce events bounded by `((T+1)·q + C(T+1,2)) / |R|`. -/
theorem retry_reduction [Nonempty R] (scheme : Scheme K P N S)
    (client : AdversaryGen P M₀ R N S k) (q : Nat) (θ : ℝ≥0∞)
    (hθ : ∀ keys : Fin k → K, (∀ i, keys i ∈ support scheme.keygen) →
      θ ≤ roundSuccess scheme keys B D)
    (hq : ∀ pk a, a ∈ support (client pk) → ∀ reply, Within reply a q) :
    Pr{let w ← experiment scheme client (T+1) B D}[w.win scheme.verify] ≤
      θ⁻¹ * Pr{let w ← Sampled.experiment scheme (reduction client) B D}[
          w.realWin scheme.verify] +
        (((T+1 : Nat) * q : ℝ≥0∞) + ((T+1).choose 2 : Nat)) / Fintype.card R :=
  (win_le_single_add_bad scheme client θ hθ).trans
    (add_le_add le_rfl (bad_bound scheme client q hq))

end sampled
end Introspection.Retry
