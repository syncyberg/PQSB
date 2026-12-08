import Introspection.Retry.Corollary

/-! The nonce term of Corollary 1 in the paper's expectation form. `T_ρ` is the
    number of rounds of an ideal signing execution, in which every round runs
    on a fresh message, for the signer capped at `T+1` rounds. -/
namespace Introspection.Retry
open OracleComp OracleSpec RowClient Collision Independent Products BaseGame
open scoped ENNReal

section
variable {K P M₀ R N S : Type} {k T B D : Nat} [NeZero D] [SampleableType N]

/-- The index of the round at which an ideal signing execution stops: the keys
    and `T+1` round tapes are sampled as in the retry experiment and every round
    runs on a fresh message. The number of rounds is `T_ρ = idealStop + 1`. -/
noncomputable def idealStop [DecidableEq S] (scheme : Scheme K P N S) (k T B D : Nat)
    [NeZero D] : ProbComp (Fin (T+1)) := do
  let keys ← draws scheme.keygen k
  let tapes ← draws (tape scheme keys B D) (T+1)
  return stopIndex T (fun j => roundOk (List.ofFn (slots (tapes j))))

/-- The expectation `E[f(T_ρ)]` of a function of the number of rounds of the
    ideal signing execution, as a finite sum over the possible values. -/
noncomputable def roundsMean [DecidableEq S] (scheme : Scheme K P N S) (k T B D : Nat)
    [NeZero D] (f : Nat → ℝ≥0∞) : ℝ≥0∞ :=
  ∑ j : Fin (T+1), Pr{let J ← idealStop scheme k T B D}[J = j] * f ((j : Nat) + 1)

/-- The expectation of a monotone function of `T_ρ` is at most its value at the
    cap `T+1`. In particular the expectation form of the nonce term is at most
    the capped form. -/
theorem roundsMean_le [DecidableEq S] (scheme : Scheme K P N S) (f : Nat → ℝ≥0∞)
    (hf : Monotone f) : roundsMean scheme k T B D f ≤ f (T+1) := by
  unfold roundsMean
  have hsum : ∑ j : Fin (T+1), Pr{let J ← idealStop scheme k T B D}[J = j] ≤ 1 := by
    have h := prEvent_exists_finset_eq_sum Finset.univ (idealStop scheme k T B D)
      (fun j x => x = j) (fun x i _ j _ hi hj => hi.symm.trans hj)
    simp only [Finset.mem_univ,true_and] at h
    rw [← h]
    exact prEvent_le_one _
  calc
    _ ≤ ∑ j : Fin (T+1), Pr{let J ← idealStop scheme k T B D}[J = j] * f (T+1) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_right (hf (Nat.succ_le_of_lt j.isLt)) _
    _ = (∑ j : Fin (T+1), Pr{let J ← idealStop scheme k T B D}[J = j]) * f (T+1) :=
      (Finset.sum_mul _ _ _).symm
    _ ≤ 1 * f (T+1) := mul_le_mul_left hsum _
    _ = _ := one_mul _

variable [Fintype M₀] [Fintype R] [Fintype S] [DecidableEq M₀] [DecidableEq R] [DecidableEq S]
variable [SampleableType R]

omit [SampleableType N] in
/-- For fixed keys and tapes the signer stops at a fixed round `j₀`, and the
    nonce events have probability at most `((j₀+1)·q + C(j₀+1,2)) / |R|`. -/
theorem bad_given_tapes [Nonempty R] (scheme : Scheme K P N S)
    (client : AdversaryGen P M₀ R N S k) (q : Nat)
    (hq : ∀ pk a, a ∈ support (client pk) → ∀ reply, Within reply a q) (keys : Fin k → K)
    (tapes : Fin (T+1) → (Fin k → Fin B → Fin D) × (Fin k → Fin B → N × S)) :
    Pr{let w ← (do
        let adv ← client (fun i => scheme.pk (keys i))
        let table ← $ᵗ (M₀ × R → S → Fin D)
        let nonces ← draws ($ᵗ R) (T+1)
        return prepare scheme keys tapes adv table nonces)}[w.bad] ≤
      let j₀ := stopIndex T (fun j => roundOk (List.ofFn (slots (tapes j))))
      ((((j₀ : Nat) + 1 : Nat) * q : ℝ≥0∞) + ((((j₀ : Nat) + 1).choose 2 : Nat) : ℝ≥0∞)) /
        Fintype.card R := by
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
    _ ≤ Pr{let ρ ← draws ($ᵗ R) (T+1)}[
          (∃ i, i ≤ j₀ ∧ (ρ i ∈ pre ∨ (i ≠ j₀ ∧ ρ i ∈ post (ρ j₀)))) ∨
          ∃ i i', i < i' ∧ i' ≤ j₀ ∧ ρ i = ρ i'] := by
      apply prEvent_mono
      intro ρ hbad
      rcases hbad with ⟨i,hle,hi⟩ | ⟨i,i',hlt,hle,he⟩ | ⟨i,hlt,hi⟩
      · exact Or.inl ⟨i,hle,Or.inl hi⟩
      · exact Or.inr ⟨i,i',hlt,hle,he⟩
      · exact Or.inl ⟨i,le_of_lt hlt,Or.inr ⟨ne_of_lt hlt,hi⟩⟩
    _ ≤ _ := (prEvent_or_le _ _ _).trans ?_
  rw [ENNReal.add_div]
  exact add_le_add
    (hit_bound_upto (T+1) q j₀ pre post (fun r => nonce_lengths base adv q (hq _ _ hadv) _ r))
    (coll_bound_upto (T+1) j₀)

/-- The nonce events have probability at most
    `E[(T_ρ·q + C(T_ρ,2))] / |R|` in the retry experiment with `T+1` rounds. -/
theorem bad_bound_sharp [Nonempty R] (scheme : Scheme K P N S)
    (client : AdversaryGen P M₀ R N S k) (q : Nat)
    (hq : ∀ pk a, a ∈ support (client pk) → ∀ reply, Within reply a q) :
    Pr{let w ← experiment scheme client (T+1) B D}[w.bad] ≤
      roundsMean scheme k T B D (fun t =>
        ((t * q : ℝ≥0∞) + ((t.choose 2 : Nat) : ℝ≥0∞)) / Fintype.card R) := by
  classical
  let mx : ProbComp ((Fin k → K) ×
      (Fin (T+1) → (Fin k → Fin B → Fin D) × (Fin k → Fin B → N × S))) := do
    let keys ← draws scheme.keygen k
    let tapes ← draws (tape scheme keys B D) (T+1)
    return (keys,tapes)
  let rest (a : (Fin k → K) ×
      (Fin (T+1) → (Fin k → Fin B → Fin D) × (Fin k → Fin B → N × S))) :
      ProbComp (Execution P M₀ R N S k (T+1)) := do
    let adv ← client (fun i => scheme.pk (a.1 i))
    let table ← $ᵗ (M₀ × R → S → Fin D)
    let nonces ← draws ($ᵗ R) (T+1)
    return prepare scheme a.1 a.2 adv table nonces
  let J (a : (Fin k → K) ×
      (Fin (T+1) → (Fin k → Fin B → Fin D) × (Fin k → Fin B → N × S))) : Fin (T+1) :=
    stopIndex T (fun j => roundOk (List.ofFn (slots (a.2 j))))
  have hexp : experiment scheme client (T+1) B D = mx >>= rest := by
    simp only [experiment,mx,rest,bind_assoc,pure_bind]
  have hJ (j : Fin (T+1)) :
      Pr{let J' ← idealStop scheme k T B D}[J' = j] = Pr{let a ← mx}[J a = j] := by
    simp only [idealStop,mx,J,prEvent_norm]
  have hsupp (a : (Fin k → K) ×
      (Fin (T+1) → (Fin k → Fin B → Fin D) × (Fin k → Fin B → N × S)))
      (w : Execution P M₀ R N S k (T+1)) (hw : w ∈ support (rest a)) : w.stop = J a := by
    simp only [rest,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hw
    obtain ⟨adv,_,table,_,nonces,_,rfl⟩ := hw
    rfl
  rw [hexp]
  unfold roundsMean
  calc
    _ ≤ Pr{let w ← mx >>= rest}[∃ j, w.stop = j ∧ w.bad] :=
      prEvent_mono _ _ _ (fun w h => ⟨w.stop,rfl,h⟩)
    _ ≤ ∑ j, Pr{let w ← mx >>= rest}[w.stop = j ∧ w.bad] := prEvent_exists_le _ _
    _ ≤ _ := Finset.sum_le_sum fun j _ => ?_
  rw [hJ j]
  apply prEvent_bind_le_prEvent_mul_of_forall_le_of_support mx rest (fun a => J a = j)
    (fun w => w.stop = j ∧ w.bad)
  · intro a _ hj
    refine (prEvent_mono _ _ _ (fun w h => h.2)).trans ?_
    have h := bad_given_tapes scheme client q hq a.1 a.2
    simp only [← hj,J]
    simpa only [Nat.cast_add,Nat.cast_one] using h
  · intro a _ hj
    apply prEvent_eq_zero_of_forall_mem_support
    intro w hw h
    exact hj ((hsupp a w hw).symm.trans h.1)

omit [Fintype M₀] [Fintype S] [DecidableEq M₀] [DecidableEq R] [SampleableType R] in
/-- The expectation of `T_ρ·q + C(T_ρ,2)` over `|R|`, in the paper's form
    `(q·E[T_ρ] + E[T_ρ(T_ρ−1)]/2) / |R|`. -/
theorem roundsMean_split (scheme : Scheme K P N S) (q : Nat) :
    roundsMean scheme k T B D (fun t =>
        ((t * q : ℝ≥0∞) + ((t.choose 2 : Nat) : ℝ≥0∞)) / Fintype.card R) =
      (q * roundsMean scheme k T B D (fun t => (t : ℝ≥0∞)) +
        roundsMean scheme k T B D (fun t => (t : ℝ≥0∞) * ((t : ℝ≥0∞) - 1)) / 2) /
          Fintype.card R := by
  unfold roundsMean
  simp only [div_eq_mul_inv,Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [choose_two_cast]
  simp only [div_eq_mul_inv]
  ring

/-- Corollary 1, generic form, with the nonce term in the paper's expectation
    form: for the signer capped at `T+1` rounds,
    `Adv(retry, A) ≤ θ⁻¹ · Adv(single round, A') + (q·E[T_ρ] + E[T_ρ(T_ρ−1)]/2) / |R|`. -/
theorem retry_bound_expected [Nonempty R] (scheme : Scheme K P N S)
    (client : AdversaryGen P M₀ R N S k) (q : Nat) (θ : ℝ≥0∞)
    (hθ : ∀ keys : Fin k → K, (∀ i, keys i ∈ support scheme.keygen) →
      θ ≤ roundSuccess scheme keys B D)
    (hq : ∀ pk a, a ∈ support (client pk) → ∀ reply, Within reply a q) :
    Pr{let w ← experiment scheme client (T+1) B D}[w.win scheme.verify] ≤
      θ⁻¹ * Pr{let w ← Sampled.experiment scheme (reduction client) B D}[
          w.realWin scheme.verify] +
        (q * roundsMean scheme k T B D (fun t => (t : ℝ≥0∞)) +
          roundsMean scheme k T B D (fun t => (t : ℝ≥0∞) * ((t : ℝ≥0∞) - 1)) / 2) /
            Fintype.card R := by
  rw [← roundsMean_split]
  exact (win_le_single_add_bad scheme client θ hθ).trans
    (add_le_add le_rfl (bad_bound_sharp scheme client q hq))

/-- Corollary 1 of the paper with the nonce term in expectation form, combined
    with the one-round theorem, for the signer capped at `T+1` rounds. -/
theorem corollary_one_expected [NeZero k] [Fintype K] [Fintype N] [Nonempty M₀] [Nonempty R]
    [Nonempty S] [DecidableEq N] (scheme : Scheme K P N S)
    (client : AdversaryGen P M₀ R N S k) (q ell : Nat) (θ : ℝ≥0∞) (hB : 0 < B)
    (hN : Fintype.card N = 2^ell)
    (hθ : ∀ keys : Fin k → K, (∀ i, keys i ∈ support scheme.keygen) →
      θ ≤ roundSuccess scheme keys B D)
    (hq : ∀ pk a, a ∈ support (client pk) → ∀ reply, Within reply a q) :
    ∃ best : Attacker P N S,
      Pr{let w ← experiment scheme client (T+1) B D}[w.win scheme.verify] ≤
        θ⁻¹ * ((q+1 : ℝ≥0∞)/D^k + (k^2*D : Nat)*advantage scheme best +
          (k*D : Nat)/(2 : ℝ≥0∞)^ell) +
        (q * roundsMean scheme k T B D (fun t => (t : ℝ≥0∞)) +
          roundsMean scheme k T B D (fun t => (t : ℝ≥0∞) * ((t : ℝ≥0∞) - 1)) / 2) /
            Fintype.card R := by
  obtain ⟨best,hbest⟩ := theorem_five (B := B) (D := D) scheme (reduction client) q ell hB hN
    (reduction_within client q hq)
  exact ⟨best,(retry_bound_expected scheme client q θ hθ hq).trans
    (add_le_add (mul_le_mul_right hbest _) le_rfl)⟩

end
end Introspection.Retry
