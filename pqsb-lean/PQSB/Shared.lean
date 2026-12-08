/-
Practical Quantum Safe Bitcoin: Lean 4 formalization.

Appendix B: reusing hashes between neighboring positions. This proves the chained-digest bound
stated in Section 5.2.4 ("Reusing transaction hashes").

`h` positions use `h + 1` independent canonical digests `z_0, …, z_h`; position `i` uses the pair
`(z_{i-1}, z_i)` and the difference `d_i = (z_i - z_{i-1}) / κ`, with `κ = 2⁻¹ mod q`. Adjacent
positions share a digest, so their digest pairs are not independent. The bound is

  `α ≤ h! ∏ p_i + ∑_i (h)_i (∏_{j<i} p_j) Δ_i`.

Positions are numbered `0, …, h-1` here, so the paper's `(h)_i` appears as `(h)_{i+1}`.
-/
module

public import PQSB.Counting
public import PQSB.Lemma1
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

namespace PQSB

open Finset

variable {q : ℕ} [Fact q.Prime]

/-! ### Peeling off the first digest -/

theorem dAt_tail {n : ℕ} (z : Fin (n + 2) → ZMod q) (j : Fin n) :
    dAt (Fin.tail z) j = dAt z j.succ := rfl

omit [Fact q.Prime] in
theorem pairAt_tail {n : ℕ} (z : Fin (n + 2) → ZMod q) (j : Fin n) :
    pairAt (Fin.tail z) j = pairAt z j.succ := rfl

/-- **Appendix B, the independence step.** The map
`(z_0, …, z_i) ↦ (d_1, …, d_{i-1}, z_{i-1}, z_i)` is invertible, so the earlier differences are
independent of the current digest pair. In counting form: the digest vectors whose differences
before position `i` lie in prescribed sets `D j`, and whose pair at position `i` lies in `X`,
number at most `(∏_{j<i} |D j|) · |X| · q^(n-1-i)`, out of `q^(n+1)`. -/
theorem card_chain_le (hq : q ≠ 2) : ∀ (n : ℕ) (i : Fin n) (D : Fin n → Finset (ZMod q))
    (X : Finset (ZMod q × ZMod q)),
    (univ.filter fun z : Fin (n + 1) → ZMod q =>
        (∀ j : Fin n, j < i → dAt z j ∈ D j) ∧ pairAt z i ∈ X).card
      ≤ (∏ j : Fin n, if j < i then (D j).card else 1) * X.card * q ^ (n - 1 - i) := by
  have : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  have h2 := two_ne_zero_zmod hq
  intro n
  induction n with
  | zero => intro i; exact i.elim0
  | succ n ih =>
    intro i D X
    induction i using Fin.cases with
    | zero =>
      have hprod : (∏ j : Fin (n + 1), if j < (0 : Fin (n + 1)) then (D j).card else 1) = 1 := by
        apply prod_eq_one
        intro j _
        simp
      have hcard : (X ×ˢ (univ : Finset (Fin n → ZMod q))).card
          = X.card * q ^ (n + 1 - 1 - ((0 : Fin (n + 1)) : ℕ)) := by
        rw [card_product, card_univ, Fintype.card_pi_const, ZMod.card]
        simp
      rw [hprod, one_mul, ← hcard]
      apply card_le_card_of_injOn (fun z => (pairAt z 0, fun k : Fin n => z k.succ.succ))
      · intro z hz
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hz
        simp [hz.2]
      · intro z _ z' _ hzz
        simp only [Prod.mk.injEq, pairAt] at hzz
        obtain ⟨⟨h0, h1⟩, ht⟩ := hzz
        funext k
        induction k using Fin.cases with
        | zero => simpa using h0
        | succ k =>
          induction k using Fin.cases with
          | zero => simpa using h1
          | succ k => exact congrFun ht k
    | succ i =>
      have hIH := ih i (fun j => D j.succ) X
      have hinj : (univ.filter fun z : Fin (n + 1 + 1) → ZMod q =>
          (∀ j : Fin (n + 1), j < i.succ → dAt z j ∈ D j) ∧ pairAt z i.succ ∈ X).card
          ≤ ((D 0) ×ˢ (univ.filter fun z' : Fin (n + 1) → ZMod q =>
              (∀ j : Fin n, j < i → dAt z' j ∈ D j.succ) ∧ pairAt z' i ∈ X)).card := by
        apply card_le_card_of_injOn (fun z => (dAt z 0, Fin.tail z))
        · intro z hz
          simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hz
          simp only [coe_product, Set.mem_prod, mem_coe, mem_filter, mem_univ, true_and]
          refine ⟨hz.1 0 (Fin.succ_pos i), fun j hj => ?_, ?_⟩
          · rw [dAt_tail]; exact hz.1 j.succ (Fin.succ_lt_succ_iff.mpr hj)
          · rw [pairAt_tail]; exact hz.2
        · intro z _ z' _ hzz
          simp only [Prod.mk.injEq] at hzz
          obtain ⟨hd, ht⟩ := hzz
          have h1 : z 1 = z' 1 := by
            have := congrFun ht 0
            simpa [Fin.tail] using this
          have h0 : z 0 = z' 0 := by
            unfold dAt at hd
            have h3 := mul_left_cancel₀ h2 hd
            simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one] at h3
            rw [h1] at h3
            exact sub_right_injective h3
          rw [← Fin.cons_self_tail z, ← Fin.cons_self_tail z', h0, ht]
      calc _ ≤ ((D 0) ×ˢ (univ.filter fun z' : Fin (n + 1) → ZMod q =>
              (∀ j : Fin n, j < i → dAt z' j ∈ D j.succ) ∧ pairAt z' i ∈ X)).card := hinj
        _ = (D 0).card * (univ.filter fun z' : Fin (n + 1) → ZMod q =>
              (∀ j : Fin n, j < i → dAt z' j ∈ D j.succ) ∧ pairAt z' i ∈ X).card := card_product _ _
        _ ≤ (D 0).card * ((∏ j : Fin n, if j < i then (D j.succ).card else 1) * X.card
              * q ^ (n - 1 - i)) := Nat.mul_le_mul_left _ hIH
        _ = (∏ j : Fin (n + 1), if j < i.succ then (D j).card else 1) * X.card
              * q ^ (n + 1 - 1 - (i.succ : ℕ)) := by
            rw [Fin.prod_univ_succ]
            simp only [Fin.succ_pos, ite_true, Fin.succ_lt_succ_iff, Fin.val_succ]
            have he : n + 1 - 1 - (i + 1) = n - 1 - (i : ℕ) := by omega
            rw [he]; ring

/-- When every distance test passes, the count is `q · ∏ |D j|`: the differences are uniform
and independent. -/
theorem card_alldist (hq : q ≠ 2) {n : ℕ} (D : Fin n → Finset (ZMod q)) :
    (univ.filter fun z : Fin (n + 1) → ZMod q => ∀ j, dAt z j ∈ D j).card
      = q * ∏ j, (D j).card := by
  have := card_dAt_mem hq (Fintype.piFinset D)
  simp only [Fintype.mem_piFinset, Fintype.card_piFinset] at this
  exact this

/-! ### Assignments of distinct secrets to the first positions -/

/-- Extend an assignment `τ` of distinct secrets to positions `0, …, i` to a function on all
positions (the values after `i` are irrelevant). -/
def extAssign {h : ℕ} (i : Fin h) (τ : Fin (i + 1) ↪ Fin h) : Fin h → Fin h :=
  fun j => if hj : (j : ℕ) ≤ i then τ ⟨j, Nat.lt_succ_of_le hj⟩ else i

/-- The assignments of distinct secrets to the first `i + 1` positions. -/
noncomputable def partialAssignments {h : ℕ} (i : Fin h) : Finset (Fin h → Fin h) :=
  (univ : Finset (Fin (i + 1) ↪ Fin h)).image (extAssign i)

/-- "There are `(h)_i` ways to assign distinct secrets to the first `i` positions." -/
theorem card_partialAssignments_le {h : ℕ} (i : Fin h) :
    (partialAssignments i).card ≤ h.descFactorial (i + 1) := by
  unfold partialAssignments
  refine card_image_le.trans ?_
  rw [card_univ, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]

theorem assignment_mem_partialAssignments {h : ℕ} (i : Fin h) (σ : (Fin h ↪ Fin h)) :
    ∃ g ∈ partialAssignments i, ∀ j : Fin h, j ≤ i → g j = σ j := by
  let τ : Fin (i + 1) ↪ Fin h :=
    ⟨fun k => σ ⟨k, lt_of_lt_of_le k.2 (Nat.succ_le_of_lt i.2)⟩,
      fun a b hab => Fin.ext (by
        have hinj := σ.injective hab
        exact Fin.mk.inj hinj)⟩
  refine ⟨extAssign i τ, mem_image_of_mem _ (mem_univ _), ?_⟩
  intro j hj
  have hj' : (j : ℕ) ≤ i := hj
  unfold extAssign
  rw [dite_eq_left hj']
  rfl

/-! ### The bound -/

/-- **Appendix B, the chained-digest bound, in counting form.**

`Dst i j` is the set of differences accepted by the distance test at position `i` for disclosed
secret `j`, with at most `P i` elements (`p_i = P i / q`). `Exc i j` is the exceptional set of
digest pairs from Lemma 1 for that position and secret, with at most `X i` elements
(`Δ_i = X i / q²`). A digest vector is accepted if some assignment `σ` of the `h` disclosed
secrets to the `h` positions passes, at every position, either the distance test or the
exceptional-pair test. The number of accepted digest vectors, out of `q^(h+1)`, is at most

  `h! (∏ P i) q + ∑_i (h)_{i+1} (∏_{j<i} P j) (X i) q^(h-1-i)`.

Dividing by `q^(h+1)` gives `h! ∏ p_i + ∑_i (h)_{i+1} (∏_{j<i} p_j) Δ_i`. The proof does not
assume that the exceptional events at neighboring positions are independent. -/
theorem shared_bound (hq : q ≠ 2) {h : ℕ}
    (Dst : Fin h → Fin h → Finset (ZMod q)) (Exc : Fin h → Fin h → Finset (ZMod q × ZMod q))
    (P X : Fin h → ℕ) (hP : ∀ i j, (Dst i j).card ≤ P i) (hX : ∀ i j, (Exc i j).card ≤ X i) :
    (univ.filter fun z : Fin (h + 1) → ZMod q =>
        ∃ σ : (Fin h ↪ Fin h), ∀ i, dAt z i ∈ Dst i (σ i) ∨ pairAt z i ∈ Exc i (σ i)).card
      ≤ h.factorial * (∏ i, P i) * q
        + ∑ i : Fin h, h.descFactorial (i + 1) * (∏ j : Fin h, if j < i then P j else 1) * X i
            * q ^ (h - 1 - i) := by
  classical
  -- every distance test passes under some assignment
  obtain ⟨A1, hA1def⟩ : ∃ A1 : Finset (Fin (h + 1) → ZMod q), A1 =
      (univ : Finset ((Fin h ↪ Fin h))).biUnion fun σ =>
        univ.filter fun z => ∀ i, dAt z i ∈ Dst i (σ i) := ⟨_, rfl⟩
  -- distance tests pass before position `i`, and the pair at `i` is exceptional
  obtain ⟨B, hBdef⟩ : ∃ B : Fin h → (Fin h → Fin h) → Finset (Fin (h + 1) → ZMod q), B =
      fun i g => univ.filter fun z =>
        (∀ j : Fin h, j < i → dAt z j ∈ Dst j (g j)) ∧ pairAt z i ∈ Exc i (g i) := ⟨_, rfl⟩
  obtain ⟨A2, hA2def⟩ : ∃ A2 : Finset (Fin (h + 1) → ZMod q), A2 =
      (univ : Finset (Fin h)).biUnion fun i => (partialAssignments i).biUnion fun g => B i g :=
    ⟨_, rfl⟩
  have hsub : (univ.filter fun z : Fin (h + 1) → ZMod q =>
      ∃ σ : (Fin h ↪ Fin h), ∀ i, dAt z i ∈ Dst i (σ i) ∨ pairAt z i ∈ Exc i (σ i))
      ⊆ A1 ∪ A2 := by
    intro z hz
    rw [mem_filter] at hz
    obtain ⟨σ, hσ⟩ := hz.2
    by_cases hall : ∀ i, dAt z i ∈ Dst i (σ i)
    · refine mem_union_left _ ?_
      rw [hA1def, mem_biUnion]
      exact ⟨σ, mem_univ _, mem_filter.mpr ⟨mem_univ _, hall⟩⟩
    · -- there is a first position where the distance test fails
      rw [not_forall] at hall
      obtain ⟨bad, hbad⟩ : ∃ bad : Finset (Fin h), bad =
          univ.filter fun i : Fin h => dAt z i ∉ Dst i (σ i) := ⟨_, rfl⟩
      have hne : bad.Nonempty := by
        obtain ⟨i, hi⟩ := hall
        exact ⟨i, by rw [hbad]; exact mem_filter.mpr ⟨mem_univ _, hi⟩⟩
      obtain ⟨i, hidef⟩ : ∃ i, i = bad.min' hne := ⟨_, rfl⟩
      have hi : dAt z i ∉ Dst i (σ i) := by
        have := min'_mem bad hne
        rw [← hidef, hbad, mem_filter] at this
        exact this.2
      have hmin : ∀ j, j < i → dAt z j ∈ Dst j (σ j) := by
        intro j hj
        by_contra hcon
        have hjbad : j ∈ bad := by rw [hbad]; exact mem_filter.mpr ⟨mem_univ _, hcon⟩
        have : i ≤ j := by rw [hidef]; exact min'_le bad j hjbad
        exact absurd hj (not_lt.mpr this)
      have hexc : pairAt z i ∈ Exc i (σ i) := (hσ i).resolve_left hi
      obtain ⟨g, hg, hgσ⟩ := assignment_mem_partialAssignments i σ
      refine mem_union_right _ ?_
      rw [hA2def, mem_biUnion]
      refine ⟨i, mem_univ _, ?_⟩
      rw [mem_biUnion]
      refine ⟨g, hg, ?_⟩
      rw [hBdef, mem_filter]
      refine ⟨mem_univ _, ?_, ?_⟩
      · intro j hj
        rw [hgσ j hj.le]; exact hmin j hj
      · rw [hgσ i le_rfl]; exact hexc
  have hA1 : A1.card ≤ h.factorial * (∏ i, P i) * q := by
    rw [hA1def]
    calc _ ≤ ∑ σ : (Fin h ↪ Fin h),
            (univ.filter fun z : Fin (h + 1) → ZMod q => ∀ i, dAt z i ∈ Dst i (σ i)).card :=
          card_biUnion_le
      _ ≤ ∑ _σ : (Fin h ↪ Fin h), q * ∏ i, P i := by
          apply sum_le_sum
          intro σ _
          rw [card_alldist hq]
          exact Nat.mul_le_mul_left _ (prod_le_prod (fun i _ => hP i (σ i)))
      _ = h.factorial * (∏ i, P i) * q := by
          rw [sum_const, card_univ, Fintype.card_embedding_eq, Fintype.card_fin,
            Nat.descFactorial_self, smul_eq_mul]; ring
  have hB : ∀ i g, (B i g).card
      ≤ (∏ j : Fin h, if j < i then P j else 1) * X i * q ^ (h - 1 - i) := by
    intro i g
    rw [hBdef]
    calc _ ≤ (∏ j : Fin h, if j < i then (Dst j (g j)).card else 1) * (Exc i (g i)).card
              * q ^ (h - 1 - i) := card_chain_le hq h i (fun j => Dst j (g j)) (Exc i (g i))
      _ ≤ (∏ j : Fin h, if j < i then P j else 1) * X i * q ^ (h - 1 - i) := by
          apply Nat.mul_le_mul_right
          apply Nat.mul_le_mul
          · apply prod_le_prod
            intro j _
            split_ifs
            · exact hP j (g j)
            · exact le_rfl
          · exact hX i (g i)
  have hA2 : A2.card ≤ ∑ i : Fin h, h.descFactorial (i + 1)
      * (∏ j : Fin h, if j < i then P j else 1) * X i * q ^ (h - 1 - i) := by
    rw [hA2def]
    calc _ ≤ ∑ i : Fin h, ((partialAssignments i).biUnion fun g => B i g).card := card_biUnion_le
      _ ≤ ∑ i : Fin h, h.descFactorial (i + 1)
            * (∏ j : Fin h, if j < i then P j else 1) * X i * q ^ (h - 1 - i) := by
          apply sum_le_sum
          intro i _
          calc _ ≤ ∑ g ∈ partialAssignments i, (B i g).card := card_biUnion_le
            _ ≤ ∑ _g ∈ partialAssignments i,
                  ((∏ j : Fin h, if j < i then P j else 1) * X i * q ^ (h - 1 - i)) :=
                sum_le_sum fun g _ => hB i g
            _ = (partialAssignments i).card
                  * ((∏ j : Fin h, if j < i then P j else 1) * X i * q ^ (h - 1 - i)) := by
                rw [sum_const, smul_eq_mul]
            _ ≤ h.descFactorial (i + 1)
                  * ((∏ j : Fin h, if j < i then P j else 1) * X i * q ^ (h - 1 - i)) :=
                Nat.mul_le_mul_right _ (card_partialAssignments_le i)
            _ = _ := by ring
  calc _ ≤ (A1 ∪ A2).card := card_le_card hsub
    _ ≤ A1.card + A2.card := card_union_le _ _
    _ ≤ _ := Nat.add_le_add hA1 hA2

end PQSB
