/-
Practical Quantum Safe Bitcoin: Lean 4 formalization.

The chained-digest forgery bound with arrangements (paper Appendix `app:shared`, last paragraph,
and Section `sec:segwit-params`, "Signing and forging probabilities").

The bound of `shared_bound` and `relaxed_alpha_shared` has first term `h! ∏ p_i`, because every
order of the disclosed secrets is allowed. "If the script accepts only `A` of these orders, the
first case has probability at most `A ∏ p_i`. The second case is unchanged, since `(h)_i` bounds
the assignments to the first `i` positions for any set of orders." Here the set of allowed
assignments is arbitrary:

  `α ≤ A ∏ p_i + ∑_i (h)_i (∏_{j<i} p_j) Δ_i`.

Positions are numbered `0, …, h-1`, so the paper's `(h)_i` appears as `(h)_{i+1}`.
-/
module

public import PQSB.Alpha
public import PQSB.Pins
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr

@[expose] public section

namespace PQSB

open Finset

/-! ### Assignments restricted to the first positions -/

/-- The restriction of an assignment of secrets to the positions `0, …, i`. -/
def restrictAssign {h : ℕ} {J : Type*} (i : Fin h) (f : Fin h → J) : Fin (i + 1) → J :=
  fun k => f ⟨k, Nat.lt_of_lt_of_le k.2 (Nat.succ_le_of_lt i.2)⟩

/-- An assignment to the positions `0, …, i`, read at every position (positions after `i` read
the value at `i`; these values are irrelevant). -/
def clampAssign {h : ℕ} {J : Type*} (i : Fin h) (g : Fin (i + 1) → J) : Fin h → J :=
  fun j => g ⟨min j i, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩

theorem clampAssign_restrictAssign {h : ℕ} {J : Type*} (i : Fin h) (f : Fin h → J) (j : Fin h)
    (hj : j ≤ i) : clampAssign i (restrictAssign i f) j = f j := by
  unfold clampAssign restrictAssign
  congr 1
  exact Fin.ext (Nat.min_eq_left hj)

variable {q : ℕ} [Fact q.Prime]

/-! ### The bound in counting form -/

/-- **Appendix `app:shared`, the chained-digest bound for an arbitrary set of allowed
assignments, in counting form.**

The disclosed secrets are indexed by a set `G` of a type `J`. `Dst i j` is the set of
differences accepted by the distance test at position `i` for secret `j`, with at most `P i`
elements (`p_i = P i / q`). `Exc i j` is the exceptional set of digest pairs of Lemma 1, with at
most `X i` elements (`Δ_i = X i / q²`). `S` is the set of allowed assignments: each assigns
distinct secrets of `G` to the `h` positions. A digest vector is accepted if some assignment in
`S` passes, at every position, the distance test or the exceptional-pair test. The accepted
digest vectors, out of `q^(h+1)`, number at most

  `|S| (∏ P i) q + ∑_i (|G|)_{i+1} (∏_{j<i} P j) (X i) q^(h-1-i)`.

The second term does not depend on `S`: it counts the assignments of distinct secrets of `G` to
the first `i + 1` positions. With `|G| = h` and `|S| = A`, dividing by `q^(h+1)` gives
`A ∏ p_i + ∑_i (h)_{i+1} (∏_{j<i} p_j) Δ_i`. The proof is that of `shared_bound`, with the
union over all orders replaced by the union over `S`. -/
theorem shared_bound_assign (hq : q ≠ 2) {h : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    (Dst : Fin h → J → Finset (ZMod q)) (Exc : Fin h → J → Finset (ZMod q × ZMod q))
    (P X : Fin h → ℕ) (hP : ∀ i j, (Dst i j).card ≤ P i) (hX : ∀ i j, (Exc i j).card ≤ X i)
    (G : Finset J) (S : Finset (Fin h → J))
    (hS : ∀ f ∈ S, Function.Injective f ∧ ∀ i, f i ∈ G) :
    (univ.filter fun z : Fin (h + 1) → ZMod q =>
        ∃ f ∈ S, ∀ i, dAt z i ∈ Dst i (f i) ∨ pairAt z i ∈ Exc i (f i)).card
      ≤ S.card * (∏ i, P i) * q
        + ∑ i : Fin h, G.card.descFactorial (i + 1) * (∏ j : Fin h, if j < i then P j else 1)
            * X i * q ^ (h - 1 - i) := by
  classical
  -- every distance test passes under some allowed assignment
  obtain ⟨A1, hA1def⟩ : ∃ A1 : Finset (Fin (h + 1) → ZMod q), A1 =
      S.biUnion fun f => univ.filter fun z => ∀ i, dAt z i ∈ Dst i (f i) := ⟨_, rfl⟩
  -- distance tests pass before position `i`, and the pair at `i` is exceptional
  obtain ⟨B, hBdef⟩ : ∃ B : Fin h → (Fin h → J) → Finset (Fin (h + 1) → ZMod q), B =
      fun i g => univ.filter fun z =>
        (∀ j : Fin h, j < i → dAt z j ∈ Dst j (g j)) ∧ pairAt z i ∈ Exc i (g i) := ⟨_, rfl⟩
  obtain ⟨A2, hA2def⟩ : ∃ A2 : Finset (Fin (h + 1) → ZMod q), A2 =
      (univ : Finset (Fin h)).biUnion fun i =>
        (S.image (restrictAssign i)).biUnion fun g => B i (clampAssign i g) := ⟨_, rfl⟩
  have hsub : (univ.filter fun z : Fin (h + 1) → ZMod q =>
      ∃ f ∈ S, ∀ i, dAt z i ∈ Dst i (f i) ∨ pairAt z i ∈ Exc i (f i)) ⊆ A1 ∪ A2 := by
    intro z hz
    rw [mem_filter] at hz
    obtain ⟨f, hfS, hf⟩ := hz.2
    by_cases hall : ∀ i, dAt z i ∈ Dst i (f i)
    · refine mem_union_left _ ?_
      rw [hA1def, mem_biUnion]
      exact ⟨f, hfS, mem_filter.mpr ⟨mem_univ _, hall⟩⟩
    · -- there is a first position where the distance test fails
      rw [not_forall] at hall
      obtain ⟨bad, hbad⟩ : ∃ bad : Finset (Fin h), bad =
          univ.filter fun i : Fin h => dAt z i ∉ Dst i (f i) := ⟨_, rfl⟩
      have hne : bad.Nonempty := by
        obtain ⟨i, hi⟩ := hall
        exact ⟨i, by rw [hbad]; exact mem_filter.mpr ⟨mem_univ _, hi⟩⟩
      obtain ⟨i, hidef⟩ : ∃ i, i = bad.min' hne := ⟨_, rfl⟩
      have hi : dAt z i ∉ Dst i (f i) := by
        have := min'_mem bad hne
        rw [← hidef, hbad, mem_filter] at this
        exact this.2
      have hmin : ∀ j, j < i → dAt z j ∈ Dst j (f j) := by
        intro j hj
        by_contra hcon
        have hjbad : j ∈ bad := by rw [hbad]; exact mem_filter.mpr ⟨mem_univ _, hcon⟩
        have : i ≤ j := by rw [hidef]; exact min'_le bad j hjbad
        exact absurd hj (not_lt.mpr this)
      have hexc : pairAt z i ∈ Exc i (f i) := (hf i).resolve_left hi
      refine mem_union_right _ ?_
      rw [hA2def, mem_biUnion]
      refine ⟨i, mem_univ _, ?_⟩
      rw [mem_biUnion]
      refine ⟨restrictAssign i f, mem_image_of_mem _ hfS, ?_⟩
      rw [hBdef, mem_filter]
      refine ⟨mem_univ _, ?_, ?_⟩
      · intro j hj
        rw [clampAssign_restrictAssign i f j hj.le]; exact hmin j hj
      · rw [clampAssign_restrictAssign i f i le_rfl]; exact hexc
  have hA1 : A1.card ≤ S.card * (∏ i, P i) * q := by
    rw [hA1def]
    calc _ ≤ ∑ f ∈ S,
            (univ.filter fun z : Fin (h + 1) → ZMod q => ∀ i, dAt z i ∈ Dst i (f i)).card :=
          card_biUnion_le
      _ ≤ ∑ _f ∈ S, q * ∏ i, P i := by
          apply sum_le_sum
          intro f _
          rw [card_alldist hq]
          exact Nat.mul_le_mul_left _ (prod_le_prod (fun i _ => hP i (f i)))
      _ = S.card * (∏ i, P i) * q := by
          rw [sum_const, smul_eq_mul]; ring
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
  -- "There are `(h)_i` ways to assign distinct secrets to the first `i` positions", whatever `S`
  have hT : ∀ i : Fin h, (S.image (restrictAssign i)).card ≤ G.card.descFactorial (i + 1) := by
    intro i
    rw [← card_injective_into]
    apply card_le_card
    intro g hg
    obtain ⟨f, hfS, rfl⟩ := mem_image.mp hg
    obtain ⟨hinj, hmem⟩ := hS f hfS
    refine mem_filter.mpr ⟨mem_univ _, ?_, fun k => hmem _⟩
    intro a b hab
    exact Fin.ext (Fin.mk.inj (hinj hab))
  have hA2 : A2.card ≤ ∑ i : Fin h, G.card.descFactorial (i + 1)
      * (∏ j : Fin h, if j < i then P j else 1) * X i * q ^ (h - 1 - i) := by
    rw [hA2def]
    calc _ ≤ ∑ i : Fin h,
            ((S.image (restrictAssign i)).biUnion fun g => B i (clampAssign i g)).card :=
          card_biUnion_le
      _ ≤ ∑ i : Fin h, G.card.descFactorial (i + 1)
            * (∏ j : Fin h, if j < i then P j else 1) * X i * q ^ (h - 1 - i) := by
          apply sum_le_sum
          intro i _
          calc _ ≤ ∑ g ∈ S.image (restrictAssign i), (B i (clampAssign i g)).card :=
                card_biUnion_le
            _ ≤ ∑ _g ∈ S.image (restrictAssign i),
                  ((∏ j : Fin h, if j < i then P j else 1) * X i * q ^ (h - 1 - i)) :=
                sum_le_sum fun g _ => hB i _
            _ = (S.image (restrictAssign i)).card
                  * ((∏ j : Fin h, if j < i then P j else 1) * X i * q ^ (h - 1 - i)) := by
                rw [sum_const, smul_eq_mul]
            _ ≤ G.card.descFactorial (i + 1)
                  * ((∏ j : Fin h, if j < i then P j else 1) * X i * q ^ (h - 1 - i)) :=
                Nat.mul_le_mul_right _ (hT i)
            _ = _ := by ring
  calc _ ≤ (A1 ∪ A2).card := card_le_card hsub
    _ ≤ A1.card + A2.card := card_union_le _ _
    _ ≤ _ := Nat.add_le_add hA1 hA2

/-- **Appendix `app:shared`, last paragraph, in counting form**: `shared_bound` for a set `S` of
allowed orders of the `h` disclosed secrets. "If the script accepts only `A` of these orders,
the first case has probability at most `A ∏ p_i`. The second case is unchanged." The accepted
digest vectors, out of `q^(h+1)`, number at most

  `|S| (∏ P i) q + ∑_i (h)_{i+1} (∏_{j<i} P j) (X i) q^(h-1-i)`.

With `S` the set of all orders this is `shared_bound`. -/
theorem shared_bound_orders (hq : q ≠ 2) {h : ℕ}
    (Dst : Fin h → Fin h → Finset (ZMod q)) (Exc : Fin h → Fin h → Finset (ZMod q × ZMod q))
    (P X : Fin h → ℕ) (hP : ∀ i j, (Dst i j).card ≤ P i) (hX : ∀ i j, (Exc i j).card ≤ X i)
    (S : Finset (Fin h ↪ Fin h)) :
    (univ.filter fun z : Fin (h + 1) → ZMod q =>
        ∃ σ ∈ S, ∀ i, dAt z i ∈ Dst i (σ i) ∨ pairAt z i ∈ Exc i (σ i)).card
      ≤ S.card * (∏ i, P i) * q
        + ∑ i : Fin h, h.descFactorial (i + 1) * (∏ j : Fin h, if j < i then P j else 1) * X i
            * q ^ (h - 1 - i) := by
  classical
  have h1 := shared_bound_assign hq Dst Exc P X hP hX (univ : Finset (Fin h))
    (S.image fun σ : Fin h ↪ Fin h => (σ : Fin h → Fin h))
    (fun f hf => by
      obtain ⟨σ, -, rfl⟩ := mem_image.mp hf
      exact ⟨σ.injective, fun i => mem_univ _⟩)
  rw [card_univ, Fintype.card_fin] at h1
  have hsub : (univ.filter fun z : Fin (h + 1) → ZMod q =>
        ∃ σ ∈ S, ∀ i, dAt z i ∈ Dst i (σ i) ∨ pairAt z i ∈ Exc i (σ i))
      ⊆ (univ.filter fun z : Fin (h + 1) → ZMod q =>
        ∃ f ∈ S.image fun σ : Fin h ↪ Fin h => (σ : Fin h → Fin h),
          ∀ i, dAt z i ∈ Dst i (f i) ∨ pairAt z i ∈ Exc i (f i)) := by
    intro z hz
    rw [mem_filter] at hz ⊢
    obtain ⟨σ, hσS, hσ⟩ := hz.2
    exact ⟨mem_univ _, σ, mem_image_of_mem _ hσS, hσ⟩
  refine (card_le_card hsub).trans (h1.trans ?_)
  gcongr
  exact card_image_le

/-! ### The bound for the relaxed predicate -/

variable {E : Type*} [AddCommGroup E] [Module (ZMod q) E] (C : CurveData q E)

open scoped Classical in
/-- **The chained-digest bound for an arbitrary set of allowed assignments, combined with
Lemma 1.** The disclosed secrets are `s j` for `j` in a set `G`, and `S` is a set of
assignments of distinct secrets of `G` to the `h` positions. Position `i` checks the relaxed
predicate with `z₀ = z_{i+1}` and `z₁ = z_i`, as in `relaxed_alpha_shared`. The digest vectors
accepted under some assignment of `S`, out of `q^(h+1)`, number at most

  `|S| (∏ 4 L_i) q + ∑_i (|G|)_{i+1} (∏_{j<i} 4 L_j) (excCount (D i)) q^(h-1-i)`. -/
theorem relaxed_alpha_assign (hq : q ≠ 2)
    (hfr : ∀ U : E, U ≠ 0 → C.xc U = C.r → U = C.R ∨ U = -C.R)
    (hneg : C.c ≤ (-C.r).val) {h : ℕ} (D : Fin h → ℕ)
    (hL : ∀ i, 2 * Lmax (D i - 7 - derLen C.r.val) < q)
    {J : Type*} [Fintype J] [DecidableEq J] (s : J → ZMod q)
    (y0 y1 : Fin h → Fin 256 → ZMod q) (G : Finset J) (S : Finset (Fin h → J))
    (hS : ∀ f ∈ S, Function.Injective f ∧ ∀ i, f i ∈ G) :
    (univ.filter fun z : Fin (h + 1) → ZMod q =>
        ∃ f ∈ S,
          ∀ i, RelaxedAccepts C (D i) (s (f i)) (y0 i) (y1 i) (z i.succ) (z i.castSucc)).card
      ≤ S.card * (∏ i, 4 * Lmax (D i - 7 - derLen C.r.val)) * q
        + ∑ i : Fin h, G.card.descFactorial (i + 1)
            * (∏ j : Fin h, if j < i then 4 * Lmax (D j - 7 - derLen C.r.val) else 1)
            * excCount C (D i) * q ^ (h - 1 - i) := by
  have : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  have hsub : (univ.filter fun z : Fin (h + 1) → ZMod q =>
        ∃ f ∈ S,
          ∀ i, RelaxedAccepts C (D i) (s (f i)) (y0 i) (y1 i) (z i.succ) (z i.castSucc))
      ⊆ (univ.filter fun z : Fin (h + 1) → ZMod q =>
        ∃ f ∈ S, ∀ i,
          dAt z i ∈ accSet q (Lmax (D i - 7 - derLen C.r.val)) (s (f i))
          ∨ pairAt z i ∈ (excSet C (D i) (s (f i)) (y0 i) (y1 i)).image Prod.swap) := by
    intro z hz
    rw [mem_filter] at hz ⊢
    obtain ⟨f, hfS, hf⟩ := hz.2
    refine ⟨mem_univ _, f, hfS, fun i => ?_⟩
    rcases relaxed_imp C hq hfr (hL i) (hf i) with hd | he
    · exact Or.inl ((distPred_iff_mem_accSet (hL i) _ _).mp hd)
    · exact Or.inr (mem_image.mpr ⟨(z i.succ, z i.castSucc), he, rfl⟩)
  refine (card_le_card hsub).trans ?_
  exact shared_bound_assign hq
    (fun i j => accSet q (Lmax (D i - 7 - derLen C.r.val)) (s j))
    (fun i j => (excSet C (D i) (s j) (y0 i) (y1 i)).image Prod.swap)
    (fun i => 4 * Lmax (D i - 7 - derLen C.r.val)) (fun i => excCount C (D i))
    (fun i j => card_accSet_le q _ (s j))
    (fun i j => card_image_le.trans (card_excSet_le C hneg (D i) (s j) (y0 i) (y1 i)))
    G S hS

open scoped Classical in
/-- `relaxed_alpha_assign` with the two digests of each position in the opposite roles
(`z₀ = z_i` and `z₁ = z_{i+1}`), as in `relaxed_alpha_shared'`. -/
theorem relaxed_alpha_assign' (hq : q ≠ 2)
    (hfr : ∀ U : E, U ≠ 0 → C.xc U = C.r → U = C.R ∨ U = -C.R)
    (hneg : C.c ≤ (-C.r).val) {h : ℕ} (D : Fin h → ℕ)
    (hL : ∀ i, 2 * Lmax (D i - 7 - derLen C.r.val) < q)
    {J : Type*} [Fintype J] [DecidableEq J] (s : J → ZMod q)
    (y0 y1 : Fin h → Fin 256 → ZMod q) (G : Finset J) (S : Finset (Fin h → J))
    (hS : ∀ f ∈ S, Function.Injective f ∧ ∀ i, f i ∈ G) :
    (univ.filter fun z : Fin (h + 1) → ZMod q =>
        ∃ f ∈ S,
          ∀ i, RelaxedAccepts C (D i) (s (f i)) (y0 i) (y1 i) (z i.castSucc) (z i.succ)).card
      ≤ S.card * (∏ i, 4 * Lmax (D i - 7 - derLen C.r.val)) * q
        + ∑ i : Fin h, G.card.descFactorial (i + 1)
            * (∏ j : Fin h, if j < i then 4 * Lmax (D j - 7 - derLen C.r.val) else 1)
            * excCount C (D i) * q ^ (h - 1 - i) := by
  have : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  have hsub : (univ.filter fun z : Fin (h + 1) → ZMod q =>
        ∃ f ∈ S,
          ∀ i, RelaxedAccepts C (D i) (s (f i)) (y0 i) (y1 i) (z i.castSucc) (z i.succ))
      ⊆ (univ.filter fun z : Fin (h + 1) → ZMod q =>
        ∃ f ∈ S, ∀ i,
          dAt z i ∈ accSet q (Lmax (D i - 7 - derLen C.r.val)) (s (f i))
          ∨ pairAt z i ∈ excSet C (D i) (s (f i)) (y0 i) (y1 i)) := by
    intro z hz
    rw [mem_filter] at hz ⊢
    obtain ⟨f, hfS, hf⟩ := hz.2
    refine ⟨mem_univ _, f, hfS, fun i => ?_⟩
    rcases relaxed_imp C hq hfr (hL i) (hf i) with hd | he
    · left
      have e : 2 * (z i.castSucc - z i.succ) = -(dAt z i) := by unfold dAt; ring
      rw [e, distPred_neg_diff] at hd
      exact (distPred_iff_mem_accSet (hL i) _ _).mp hd
    · exact Or.inr he
  refine (card_le_card hsub).trans ?_
  exact shared_bound_assign hq
    (fun i j => accSet q (Lmax (D i - 7 - derLen C.r.val)) (s j))
    (fun i j => excSet C (D i) (s j) (y0 i) (y1 i))
    (fun i => 4 * Lmax (D i - 7 - derLen C.r.val)) (fun i => excCount C (D i))
    (fun i j => card_accSet_le q _ (s j))
    (fun i j => card_excSet_le C hneg (D i) (s j) (y0 i) (y1 i))
    G S hS

open scoped Classical in
/-- **Appendix `app:shared`, last paragraph, combined with Lemma 1: the forgery bound with
arrangements, for an arbitrary set of allowed orders.** The setting is that of
`relaxed_alpha_shared`: `h` positions use `h + 1` canonical digests, and position `i` checks the
relaxed predicate with `z₀ = z_{i+1}` and `z₁ = z_i`. The attacker may assign the `h` disclosed
secrets to the positions only in the orders of a set `S`. The accepted digest vectors, out of
`q^(h+1)`, number at most

  `|S| (∏ 4 L_i) q + ∑_i (h)_{i+1} (∏_{j<i} 4 L_j) (excCount (D i)) q^(h-1-i)`,

that is, `α ≤ A ∏ p_i + ∑_i (h)_{i+1} (∏_{j<i} p_j) Δ_i` with `A = |S|`
(`relaxed_alpha_arranged_prob`). The second term is that of `relaxed_alpha_shared`; with `S` the
set of all orders, `A = h!` and the bound is `relaxed_alpha_shared`. -/
theorem relaxed_alpha_arranged (hq : q ≠ 2)
    (hfr : ∀ U : E, U ≠ 0 → C.xc U = C.r → U = C.R ∨ U = -C.R)
    (hneg : C.c ≤ (-C.r).val) {h : ℕ} (D : Fin h → ℕ)
    (hL : ∀ i, 2 * Lmax (D i - 7 - derLen C.r.val) < q)
    (s : Fin h → ZMod q) (y0 y1 : Fin h → Fin 256 → ZMod q) (S : Finset (Fin h ↪ Fin h)) :
    (univ.filter fun z : Fin (h + 1) → ZMod q =>
        ∃ σ ∈ S,
          ∀ i, RelaxedAccepts C (D i) (s (σ i)) (y0 i) (y1 i) (z i.succ) (z i.castSucc)).card
      ≤ S.card * (∏ i, 4 * Lmax (D i - 7 - derLen C.r.val)) * q
        + ∑ i : Fin h, h.descFactorial (i + 1)
            * (∏ j : Fin h, if j < i then 4 * Lmax (D j - 7 - derLen C.r.val) else 1)
            * excCount C (D i) * q ^ (h - 1 - i) := by
  have h1 := relaxed_alpha_assign C hq hfr hneg D hL s y0 y1 (univ : Finset (Fin h))
    (S.image fun σ : Fin h ↪ Fin h => (σ : Fin h → Fin h))
    (fun f hf => by
      obtain ⟨σ, -, rfl⟩ := mem_image.mp hf
      exact ⟨σ.injective, fun i => mem_univ _⟩)
  rw [card_univ, Fintype.card_fin] at h1
  have hsub : (univ.filter fun z : Fin (h + 1) → ZMod q =>
        ∃ σ ∈ S,
          ∀ i, RelaxedAccepts C (D i) (s (σ i)) (y0 i) (y1 i) (z i.succ) (z i.castSucc))
      ⊆ (univ.filter fun z : Fin (h + 1) → ZMod q =>
        ∃ f ∈ S.image fun σ : Fin h ↪ Fin h => (σ : Fin h → Fin h),
          ∀ i, RelaxedAccepts C (D i) (s (f i)) (y0 i) (y1 i) (z i.succ) (z i.castSucc)) := by
    intro z hz
    rw [mem_filter] at hz ⊢
    obtain ⟨σ, hσS, hσ⟩ := hz.2
    exact ⟨mem_univ _, σ, mem_image_of_mem _ hσS, hσ⟩
  refine (card_le_card hsub).trans (h1.trans ?_)
  gcongr
  exact card_image_le

open scoped Classical in
/-- `relaxed_alpha_arranged` with the two digests of each position in the opposite roles
(`z₀ = z_i` and `z₁ = z_{i+1}`), as in `relaxed_alpha_shared'`. -/
theorem relaxed_alpha_arranged' (hq : q ≠ 2)
    (hfr : ∀ U : E, U ≠ 0 → C.xc U = C.r → U = C.R ∨ U = -C.R)
    (hneg : C.c ≤ (-C.r).val) {h : ℕ} (D : Fin h → ℕ)
    (hL : ∀ i, 2 * Lmax (D i - 7 - derLen C.r.val) < q)
    (s : Fin h → ZMod q) (y0 y1 : Fin h → Fin 256 → ZMod q) (S : Finset (Fin h ↪ Fin h)) :
    (univ.filter fun z : Fin (h + 1) → ZMod q =>
        ∃ σ ∈ S,
          ∀ i, RelaxedAccepts C (D i) (s (σ i)) (y0 i) (y1 i) (z i.castSucc) (z i.succ)).card
      ≤ S.card * (∏ i, 4 * Lmax (D i - 7 - derLen C.r.val)) * q
        + ∑ i : Fin h, h.descFactorial (i + 1)
            * (∏ j : Fin h, if j < i then 4 * Lmax (D j - 7 - derLen C.r.val) else 1)
            * excCount C (D i) * q ^ (h - 1 - i) := by
  have h1 := relaxed_alpha_assign' C hq hfr hneg D hL s y0 y1 (univ : Finset (Fin h))
    (S.image fun σ : Fin h ↪ Fin h => (σ : Fin h → Fin h))
    (fun f hf => by
      obtain ⟨σ, -, rfl⟩ := mem_image.mp hf
      exact ⟨σ.injective, fun i => mem_univ _⟩)
  rw [card_univ, Fintype.card_fin] at h1
  have hsub : (univ.filter fun z : Fin (h + 1) → ZMod q =>
        ∃ σ ∈ S,
          ∀ i, RelaxedAccepts C (D i) (s (σ i)) (y0 i) (y1 i) (z i.castSucc) (z i.succ))
      ⊆ (univ.filter fun z : Fin (h + 1) → ZMod q =>
        ∃ f ∈ S.image fun σ : Fin h ↪ Fin h => (σ : Fin h → Fin h),
          ∀ i, RelaxedAccepts C (D i) (s (f i)) (y0 i) (y1 i) (z i.castSucc) (z i.succ)) := by
    intro z hz
    rw [mem_filter] at hz ⊢
    obtain ⟨σ, hσS, hσ⟩ := hz.2
    exact ⟨mem_univ _, σ, mem_image_of_mem _ hσS, hσ⟩
  refine (card_le_card hsub).trans (h1.trans ?_)
  gcongr
  exact card_image_le

open scoped Classical in
/-- Consistency with the bound for all orders: with `S` the set of all `h!` orders,
`relaxed_alpha_arranged` gives the statement of `relaxed_alpha_shared`. -/
theorem relaxed_alpha_arranged_univ (hq : q ≠ 2)
    (hfr : ∀ U : E, U ≠ 0 → C.xc U = C.r → U = C.R ∨ U = -C.R)
    (hneg : C.c ≤ (-C.r).val) {h : ℕ} (D : Fin h → ℕ)
    (hL : ∀ i, 2 * Lmax (D i - 7 - derLen C.r.val) < q)
    (s : Fin h → ZMod q) (y0 y1 : Fin h → Fin 256 → ZMod q) :
    (univ.filter fun z : Fin (h + 1) → ZMod q =>
        ∃ σ : Fin h ↪ Fin h,
          ∀ i, RelaxedAccepts C (D i) (s (σ i)) (y0 i) (y1 i) (z i.succ) (z i.castSucc)).card
      ≤ h.factorial * (∏ i, 4 * Lmax (D i - 7 - derLen C.r.val)) * q
        + ∑ i : Fin h, h.descFactorial (i + 1)
            * (∏ j : Fin h, if j < i then 4 * Lmax (D j - 7 - derLen C.r.val) else 1)
            * excCount C (D i) * q ^ (h - 1 - i) := by
  have h1 := relaxed_alpha_arranged C hq hfr hneg D hL s y0 y1 univ
  rw [card_univ, Fintype.card_embedding_eq, Fintype.card_fin, Nat.descFactorial_self] at h1
  simpa using h1

/-! ### The pinned lock -/

open scoped Classical in
/-- **The forgery bound of the pinned lock** (Section `sec:segwit-params`: "the chained-digest
bound …, proved in Appendix `app:shared`, holds with the number of arrangements in place of
`h!`").

The pool has `N` commitments with secrets `s j`. A disclosure has gate entries `G` and tag
entries `Tg`. The attacker places the disclosed secrets at the `h` positions in an arrangement
`f` of the disclosure (`IsArrangement`), and position `i` checks the relaxed predicate with
`z₀ = z_{i+1}` and `z₁ = z_i`. The accepted digest vectors, out of `q^(h+1)`, number at most

  `A (∏ 4 L_i) q + ∑_i (h)_{i+1} (∏_{j<i} 4 L_j) (excCount (D i)) q^(h-1-i)`,

with `A = arrangementCount N p h G Tg` the number of arrangements. -/
theorem relaxed_alpha_pinned (hq : q ≠ 2)
    (hfr : ∀ U : E, U ≠ 0 → C.xc U = C.r → U = C.R ∨ U = -C.R)
    (hneg : C.c ≤ (-C.r).val) {N p h : ℕ} (D : Fin h → ℕ)
    (hL : ∀ i, 2 * Lmax (D i - 7 - derLen C.r.val) < q)
    (s : Fin N → ZMod q) (y0 y1 : Fin h → Fin 256 → ZMod q) (G Tg : Finset (Fin N)) :
    (univ.filter fun z : Fin (h + 1) → ZMod q =>
        ∃ f : Fin h → Fin N, IsArrangement N p G Tg f ∧
          ∀ i, RelaxedAccepts C (D i) (s (f i)) (y0 i) (y1 i) (z i.succ) (z i.castSucc)).card
      ≤ arrangementCount N p h G Tg * (∏ i, 4 * Lmax (D i - 7 - derLen C.r.val)) * q
        + ∑ i : Fin h, h.descFactorial (i + 1)
            * (∏ j : Fin h, if j < i then 4 * Lmax (D j - 7 - derLen C.r.val) else 1)
            * excCount C (D i) * q ^ (h - 1 - i) := by
  by_cases hG : G.card = h
  · have h1 := relaxed_alpha_assign C hq hfr hneg D hL s y0 y1 G
      (univ.filter fun f : Fin h → Fin N => IsArrangement N p G Tg f)
      (fun f hf => by
        obtain ⟨hinj, himg, -⟩ := (mem_filter.mp hf).2
        exact ⟨hinj, fun i => himg ▸ mem_image_of_mem _ (mem_univ i)⟩)
    rw [hG] at h1
    refine le_trans (card_le_card ?_) h1
    intro z hz
    rw [mem_filter] at hz ⊢
    obtain ⟨f, hf, hacc⟩ := hz.2
    exact ⟨mem_univ _, f, mem_filter.mpr ⟨mem_univ _, hf⟩, hacc⟩
  · -- no arrangement exists unless `G` has `h` elements
    have hempty : (univ.filter fun z : Fin (h + 1) → ZMod q =>
        ∃ f : Fin h → Fin N, IsArrangement N p G Tg f ∧
          ∀ i, RelaxedAccepts C (D i) (s (f i)) (y0 i) (y1 i) (z i.succ) (z i.castSucc)) = ∅ := by
      refine filter_eq_empty_iff.mpr fun z _ => ?_
      rintro ⟨f, ⟨hinj, himg, -⟩, -⟩
      exact hG (by rw [← himg, card_image_of_injective _ hinj, card_univ, Fintype.card_fin])
    rw [hempty, card_empty]
    exact Nat.zero_le _

/-! ### The bounds as probabilities -/

/-- The counting bound divided by the number `q^(h+1)` of digest vectors is
`A ∏ p_i + ∑_i (h)_{i+1} (∏_{j<i} p_j) Δ_i`, with `p_i = pD C (D i)` and `Δ_i = DeltaD C (D i)`. -/
theorem arranged_count_div (A : ℕ) {h : ℕ} (D : Fin h → ℕ) :
    ((A * (∏ i, 4 * Lmax (D i - 7 - derLen C.r.val)) * q
        + ∑ i : Fin h, h.descFactorial (i + 1)
            * (∏ j : Fin h, if j < i then 4 * Lmax (D j - 7 - derLen C.r.val) else 1)
            * excCount C (D i) * q ^ (h - 1 - i) : ℕ) : ℚ) / (q : ℚ) ^ (h + 1)
      = A * ∏ i, pD C (D i)
        + ∑ i : Fin h, (h.descFactorial (i + 1) : ℚ)
            * (∏ j : Fin h, if j < i then pD C (D j) else 1) * DeltaD C (D i) := by
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero
  push_cast
  rw [add_div, sum_div]
  congr 1
  · have hprod : ∏ i, pD C (D i)
        = (∏ i : Fin h, (4 * (Lmax (D i - 7 - derLen C.r.val) : ℚ))) / (q : ℚ) ^ h := by
      unfold pD
      rw [prod_div_distrib, prod_const, card_univ, Fintype.card_fin]
    rw [hprod, pow_succ]
    field_simp
  · refine sum_congr rfl fun i _ => ?_
    have hqi : (q : ℚ) ^ (i : ℕ) = ∏ j : Fin h, if j < i then (q : ℚ) else 1 := by
      have hcard : (univ.filter fun j : Fin h => j < i).card = i := by
        have := Fin.card_filter_val_lt (n := h) (m := (i : ℕ))
        simp only [Fin.val_fin_lt] at this
        rw [this]
        exact Nat.min_eq_right i.2.le
      rw [prod_ite, prod_const_one, mul_one, prod_const, hcard]
    have hprod : (∏ j : Fin h, if j < i then pD C (D j) else 1)
        = (∏ j : Fin h, if j < i then (4 * (Lmax (D j - 7 - derLen C.r.val) : ℚ)) else 1)
          / (q : ℚ) ^ (i : ℕ) := by
      rw [hqi, ← prod_div_distrib]
      refine prod_congr rfl fun j _ => ?_
      split_ifs <;> simp [pD]
    have hpow : (q : ℚ) ^ (h + 1)
        = (q : ℚ) ^ (h - 1 - (i : ℕ)) * (q : ℚ) ^ (i : ℕ) * (q : ℚ) ^ 2 := by
      rw [← pow_add, ← pow_add]
      congr 1
      have := i.2
      omega
    rw [hprod, ← excCount_div C (D i), hpow]
    field_simp

open scoped Classical in
/-- **The forgery bound with arrangements, as a probability** (Appendix `app:shared`, last
paragraph; the displayed bound of Section `sec:segwit-params`):

  `α ≤ A ∏ p_i + ∑_i (h)_{i+1} (∏_{j<i} p_j) Δ_i`,

for a uniform digest vector `z_0, …, z_h` and a set `S` of `A` allowed orders of the disclosed
secrets. Here `p_i = pD C (D i)` and `Δ_i = DeltaD C (D i)`. -/
theorem relaxed_alpha_arranged_prob (hq : q ≠ 2)
    (hfr : ∀ U : E, U ≠ 0 → C.xc U = C.r → U = C.R ∨ U = -C.R)
    (hneg : C.c ≤ (-C.r).val) {h : ℕ} (D : Fin h → ℕ)
    (hL : ∀ i, 2 * Lmax (D i - 7 - derLen C.r.val) < q)
    (s : Fin h → ZMod q) (y0 y1 : Fin h → Fin 256 → ZMod q) (S : Finset (Fin h ↪ Fin h)) :
    ((univ.filter fun z : Fin (h + 1) → ZMod q =>
        ∃ σ ∈ S,
          ∀ i, RelaxedAccepts C (D i) (s (σ i)) (y0 i) (y1 i) (z i.succ) (z i.castSucc)).card : ℚ)
        / (q : ℚ) ^ (h + 1)
      ≤ S.card * ∏ i, pD C (D i)
        + ∑ i : Fin h, (h.descFactorial (i + 1) : ℚ)
            * (∏ j : Fin h, if j < i then pD C (D j) else 1) * DeltaD C (D i) := by
  rw [← arranged_count_div]
  exact div_le_div_of_nonneg_right
    (by exact_mod_cast relaxed_alpha_arranged C hq hfr hneg D hL s y0 y1 S) (by positivity)

open scoped Classical in
/-- **The forgery bound of the pinned lock, as a probability** (Section `sec:segwit-params`):

  `α ≤ A ∏ p_i + ∑_i (h)_{i+1} (∏_{j<i} p_j) Δ_i`,

with `A = arrangementCount N p h G Tg` the number of arrangements of the disclosure. -/
theorem relaxed_alpha_pinned_prob (hq : q ≠ 2)
    (hfr : ∀ U : E, U ≠ 0 → C.xc U = C.r → U = C.R ∨ U = -C.R)
    (hneg : C.c ≤ (-C.r).val) {N p h : ℕ} (D : Fin h → ℕ)
    (hL : ∀ i, 2 * Lmax (D i - 7 - derLen C.r.val) < q)
    (s : Fin N → ZMod q) (y0 y1 : Fin h → Fin 256 → ZMod q) (G Tg : Finset (Fin N)) :
    ((univ.filter fun z : Fin (h + 1) → ZMod q =>
        ∃ f : Fin h → Fin N, IsArrangement N p G Tg f ∧
          ∀ i, RelaxedAccepts C (D i) (s (f i)) (y0 i) (y1 i) (z i.succ) (z i.castSucc)).card : ℚ)
        / (q : ℚ) ^ (h + 1)
      ≤ arrangementCount N p h G Tg * ∏ i, pD C (D i)
        + ∑ i : Fin h, (h.descFactorial (i + 1) : ℚ)
            * (∏ j : Fin h, if j < i then pD C (D j) else 1) * DeltaD C (D i) := by
  rw [← arranged_count_div]
  exact div_le_div_of_nonneg_right
    (by exact_mod_cast relaxed_alpha_pinned C hq hfr hneg D hL s y0 y1 G Tg) (by positivity)

end PQSB
