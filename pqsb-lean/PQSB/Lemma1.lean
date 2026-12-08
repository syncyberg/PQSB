/-
Practical Quantum Safe Bitcoin: Lean 4 formalization.

Lemma 1 (Relaxed predicate, Section 5.2.4) and its proof in Appendix A: soundness of the relaxed
ECDSA predicate.

The statement is a count over digest pairs. For a fixed authentic opening `Σ = (r, s)` and any
fixed digests for the other signature-hash types, the canonical digest pairs `(z₀, z₁)` for which
*some* witness `(A, B, T)` passes the length check and the four ECDSA checks number at most

  `4 L_b q + 4 L_c q + 256 (16 K_D + 48 J_D)`,

out of `q²`. Dividing by `q²` gives the paper's bound `p + Δ_D`.
-/
module

public import PQSB.DER
public import PQSB.ECDSA

@[expose] public section

namespace PQSB

open Finset

variable {q : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod q) E]

/-! ### The relaxed predicate -/

/-- The digest seen by a short signature with hash-type byte `v`: the canonical digest `z` when
`v = 1` (`SIGHASH_ALL`, the opening's type), and the fixed digest `y v` otherwise. -/
def dig (y : Fin 256 → ZMod q) (v : Fin 256) (z : ZMod q) : ZMod q := if v = 1 then z else y v

/-- The relaxed predicate `P̃` for an authentic opening `Σ = (r, s)`, as a property of the
canonical digest pair `(z₀, z₁)`: there is a witness, namely keys `A, B` and a short signature
`T = (x, t, v)` with arbitrary first component `x` and hash-type byte `v`, such that

* `x, t` are nonzero scalars with `7 + Len(x) + Len(t) ≤ D`, and
* the four ECDSA checks accept: `Σ` under `A` at `z₁`, `Σ` under `B` at `z₀`,
  `T` under `B` at `z₁'`, and `T` under `A` at `z₀'`.

Here `(z₀', z₁') = (z₀, z₁)` when `v = 1`, and otherwise `(z₀', z₁') = (y0 v, y1 v)` are the
digests computed for byte `v`, which are fixed in this count. The witness may depend on all
digests. -/
def RelaxedAccepts (C : CurveData q E) (D : ℕ) (s : ZMod q) (y0 y1 : Fin 256 → ZMod q)
    (z0 z1 : ZMod q) : Prop :=
  ∃ (A B : E) (x t : ℕ) (v : Fin 256),
    0 < x ∧ x < q ∧ 0 < t ∧ t < q ∧ derLen x + derLen t + 7 ≤ D ∧
    ECV C.G C.xc A z1 C.r s ∧ ECV C.G C.xc B z0 C.r s ∧
    ECV C.G C.xc B (dig y1 v z1) (x : ZMod q) (t : ZMod q) ∧
    ECV C.G C.xc A (dig y0 v z0) (x : ZMod q) (t : ZMod q)

/-! ### Eliminating the keys (Appendix A.1) -/

/-- From `z G + r A = es R` and `y G + x A = t U`, eliminating `A` gives
`(r y - x z) G = r t U - x es R`. These are equations (1) of Appendix A.1. -/
theorem eliminate {G R A U : E} {r x y z t es : ZMod q}
    (h1 : z • G + r • A = es • R) (h4 : y • G + x • A = t • U) :
    (r * y - x * z) • G = (r * t) • U - (x * es) • R := by
  linear_combination (norm := module) r • h4 - x • h1

variable (C : CurveData q E)

/-- The scalar determined by a candidate signature `(x, t)`, an opening sign `e`, and a
verification point `U`: the `c` with `c G = r t U - x e s R`. -/
noncomputable def cval (s : ZMod q) (x t : ℕ) (e : ZMod q) (U : E) : ZMod q :=
  C.coord ((C.r * (t : ZMod q)) • U - ((x : ZMod q) * (e * s)) • C.R)

theorem cval_eq {A U : E} {z y s e : ZMod q} {x t : ℕ}
    (h1 : z • C.G + C.r • A = (e * s) • C.R)
    (h4 : y • C.G + (x : ZMod q) • A = (t : ZMod q) • U) :
    C.r * y - x * z = cval C s x t e U := by
  unfold cval
  rw [← eliminate h1 h4, C.coord_smul]

/-! ### The exceptional set `E_s` -/

/-- The two signs. -/
def signs (q : ℕ) : Finset (ZMod q) := {1, -1}

theorem card_signs_le (q : ℕ) : (signs q).card ≤ 2 := Finset.card_le_two

/-- Sign and point choices `(e, f, U, V)` for a candidate with first component `x`. -/
def idx (x : ZMod q) : Finset (ZMod q × ZMod q × E × E) :=
  signs q ×ˢ signs q ×ˢ C.fib x ×ˢ C.fib x

/-- "For `x ≥ p_curve - q`, each of `U, V` has at most two choices, giving at most 16 pairs per
candidate signature. For smaller `x`, there are at most four choices each, giving at most 64." -/
theorem card_idx_le (x : ZMod q) : (idx C x).card ≤ if x.val < C.c then 64 else 16 := by
  unfold idx
  rw [card_product, card_product, card_product]
  have hs := card_signs_le q
  have hf := C.card_fib x
  split_ifs at hf ⊢ with h
  · calc (signs q).card * ((signs q).card * ((C.fib x).card * (C.fib x).card))
        ≤ 2 * (2 * (4 * 4)) := by gcongr
      _ = 64 := by norm_num
  · calc (signs q).card * ((signs q).card * ((C.fib x).card * (C.fib x).card))
        ≤ 2 * (2 * (2 * 2)) := by gcongr
      _ = 16 := by norm_num

/-- Case `x ∉ {r, -r}` with the opening's hash type: the unique digest pair solving the two
eliminated equations, whose coefficient matrix has determinant `r² - x²`. -/
noncomputable def sol1 (s : ZMod q) (p : ℕ × ℕ) (i : ZMod q × ZMod q × E × E) : ZMod q × ZMod q :=
  ((C.r * cval C s p.1 p.2 i.1 i.2.2.1 + (p.1 : ZMod q) * cval C s p.1 p.2 i.2.1 i.2.2.2)
      / (C.r ^ 2 - (p.1 : ZMod q) ^ 2),
   ((p.1 : ZMod q) * cval C s p.1 p.2 i.1 i.2.2.1 + C.r * cval C s p.1 p.2 i.2.1 i.2.2.2)
      / (C.r ^ 2 - (p.1 : ZMod q) ^ 2))

/-- Another hash type, with fixed digests `(y0, y1)`: the unique canonical pair (Appendix A.3). -/
noncomputable def sol2 (s y0 y1 : ZMod q) (p : ℕ × ℕ) (i : ZMod q × ZMod q × E × E) :
    ZMod q × ZMod q :=
  ((C.r * y1 - cval C s p.1 p.2 i.2.1 i.2.2.2) / (p.1 : ZMod q),
   (C.r * y0 - cval C s p.1 p.2 i.1 i.2.2.1) / (p.1 : ZMod q))

/-- Exceptional pairs from candidates with `x ∉ {r, -r}` and the opening's hash type. -/
noncomputable def excGen (D : ℕ) (s : ZMod q) : Finset (ZMod q × ZMod q) :=
  (pairsD q D).biUnion fun p => (idx C (p.1 : ZMod q)).image (sol1 C s p)

/-- Exceptional pairs from candidates with another hash-type byte `v ≠ 1`. -/
noncomputable def excOther (D : ℕ) (s : ZMod q) (y0 y1 : Fin 256 → ZMod q) :
    Finset (ZMod q × ZMod q) :=
  ((univ : Finset (Fin 256)).erase 1).biUnion fun v =>
    (pairsD q D).biUnion fun p => (idx C (p.1 : ZMod q)).image (sol2 C s (y0 v) (y1 v) p)

/-- Case `x = q - r`: the possible values of the sum `z₀ + z₁`. -/
noncomputable def sumsNeg (D : ℕ) (s : ZMod q) : Finset (ZMod q) :=
  ((Icc 1 (Lmax (D - 7 - derLen (-C.r).val))) ×ˢ C.fib (-C.r) ×ˢ signs q).image
    fun j => C.coord ((j.1 : ZMod q) • j.2.1 + (j.2.2 * s) • C.R)

/-- Exceptional pairs from candidates with `x = q - r`. -/
noncomputable def excNeg (D : ℕ) (s : ZMod q) : Finset (ZMod q × ZMod q) :=
  (sumsNeg C D s ×ˢ (univ : Finset (ZMod q))).image fun w => (w.1 - w.2, w.2)

/-- The exceptional set `E_s` of Appendix A.3. -/
noncomputable def excSet (D : ℕ) (s : ZMod q) (y0 y1 : Fin 256 → ZMod q) :
    Finset (ZMod q × ZMod q) :=
  excNeg C D s ∪ (excGen C D s ∪ excOther C D s y0 y1)

/-! ### Counting the exceptional set -/

theorem card_image_idx_le (f : ℕ × ℕ → ZMod q × ZMod q × E × E → ZMod q × ZMod q) (D : ℕ) :
    ((pairsD q D).biUnion fun p => (idx C (p.1 : ZMod q)).image (f p)).card
      ≤ 16 * KD q D + 48 * JD q C.c D := by
  calc ((pairsD q D).biUnion fun p => (idx C (p.1 : ZMod q)).image (f p)).card
      ≤ ∑ p ∈ pairsD q D, ((idx C (p.1 : ZMod q)).image (f p)).card := card_biUnion_le
    _ ≤ ∑ p ∈ pairsD q D, (if p.1 < C.c then 64 else 16) := by
        apply sum_le_sum
        intro p hp
        have hlt : p.1 < q := (mem_pairsD.mp hp).1.2
        have h := (card_image_le (f := f p) (s := idx C (p.1 : ZMod q))).trans
          (card_idx_le C (p.1 : ZMod q))
        rwa [ZMod.val_cast_of_lt hlt] at h
    _ = 16 * KD q D + 48 * JD q C.c D := sum_weights_pairsD q C.c D

/-- "Summing over every permitted `(x, t)` gives `16 K_D + 48 J_D` pairs." -/
theorem card_excGen_le (D : ℕ) (s : ZMod q) :
    (excGen C D s).card ≤ 16 * KD q D + 48 * JD q C.c D :=
  card_image_idx_le C (sol1 C s) D

/-- "The same count `16 K_D + 48 J_D` applies to each byte." -/
theorem card_excOther_le (D : ℕ) (s : ZMod q) (y0 y1 : Fin 256 → ZMod q) :
    (excOther C D s y0 y1).card ≤ 255 * (16 * KD q D + 48 * JD q C.c D) := by
  unfold excOther
  calc _ ≤ ∑ v ∈ (univ : Finset (Fin 256)).erase 1,
          ((pairsD q D).biUnion fun p =>
            (idx C (p.1 : ZMod q)).image (sol2 C s (y0 v) (y1 v) p)).card := card_biUnion_le
    _ ≤ ∑ _v ∈ (univ : Finset (Fin 256)).erase 1, (16 * KD q D + 48 * JD q C.c D) :=
        sum_le_sum fun v _ => card_image_idx_le C (sol2 C s (y0 v) (y1 v)) D
    _ = 255 * (16 * KD q D + 48 * JD q C.c D) := by
        rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, smul_eq_mul]

/-- Case `x = q - r`: "the two signs on the right give at most `4 L_c` values of the sum.
Each sum permits `q` challenge pairs." -/
theorem card_excNeg_le (hneg : C.c ≤ (-C.r).val) (D : ℕ) (s : ZMod q) :
    (excNeg C D s).card ≤ 4 * Lmax (D - 7 - derLen (-C.r).val) * q := by
  have hfib : (C.fib (-C.r)).card ≤ 2 := by
    have := C.card_fib (-C.r)
    rwa [ite_eq_right (by omega)] at this
  have hsums : (sumsNeg C D s).card ≤ 4 * Lmax (D - 7 - derLen (-C.r).val) := by
    unfold sumsNeg
    refine card_image_le.trans ?_
    rw [card_product, card_product, Nat.card_Icc, Nat.add_sub_cancel]
    calc Lmax (D - 7 - derLen (-C.r).val) * ((C.fib (-C.r)).card * (signs q).card)
        ≤ Lmax (D - 7 - derLen (-C.r).val) * (2 * 2) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hfib (card_signs_le q))
      _ = 4 * Lmax (D - 7 - derLen (-C.r).val) := by ring
  unfold excNeg
  refine card_image_le.trans ?_
  rw [card_product, card_univ, ZMod.card]
  exact Nat.mul_le_mul_right q hsums

/-- `|E_s| ≤ 4 L_c q + 256 (16 K_D + 48 J_D)`. -/
theorem card_excSet_le (hneg : C.c ≤ (-C.r).val) (D : ℕ) (s : ZMod q)
    (y0 y1 : Fin 256 → ZMod q) :
    (excSet C D s y0 y1).card
      ≤ 4 * Lmax (D - 7 - derLen (-C.r).val) * q + 256 * (16 * KD q D + 48 * JD q C.c D) := by
  unfold excSet
  have h1 := card_excNeg_le C hneg D s
  have h2 := card_excGen_le C D s
  have h3 := card_excOther_le C D s y0 y1
  have h4 := card_union_le (excNeg C D s) (excGen C D s ∪ excOther C D s y0 y1)
  have h5 := card_union_le (excGen C D s) (excOther C D s y0 y1)
  omega

/-! ### The implication (Appendix A.2 and A.3) -/

/-- **Appendix A.** If some witness satisfies the relaxed predicate at the canonical digest pair
`(z₀, z₁)`, then either the distance predicate holds for the same secret `s`, with
`L = L_b` and `b = D - 7 - Len(r)`, or the pair lies in the exceptional set `E_s`. -/
theorem relaxed_imp (hq : q ≠ 2)
    (hfr : ∀ U : E, U ≠ 0 → C.xc U = C.r → U = C.R ∨ U = -C.R)
    {D : ℕ} (hL : 2 * Lmax (D - 7 - derLen C.r.val) < q)
    {s : ZMod q} {y0 y1 : Fin 256 → ZMod q} {z0 z1 : ZMod q}
    (h : RelaxedAccepts C D s y0 y1 z0 z1) :
    DistPred (Lmax (D - 7 - derLen C.r.val)) (2 * (z0 - z1)) s ∨ (z0, z1) ∈ excSet C D s y0 y1 := by
  have : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  obtain ⟨A, B, x, t, v, hx0, hxq, ht0, htq, hlen, hA1, hB0, hBT, hAT⟩ := h
  -- the opening fixes the relation to the keys
  obtain ⟨e, he, h1⟩ := opening_eq C hfr hA1
  obtain ⟨f, hf, h2⟩ := opening_eq C hfr hB0
  -- verification points of the short signature
  obtain ⟨U, hU, hxU, h4⟩ := hAT.exists_point
  obtain ⟨V, hV, hxV, h3⟩ := hBT.exists_point
  have hUfib : U ∈ C.fib (x : ZMod q) := hxU ▸ C.mem_fib U hU
  have hVfib : V ∈ C.fib (x : ZMod q) := hxV ▸ C.mem_fib V hV
  have hp : (x, t) ∈ pairsD q D := mem_pairsD.mpr ⟨⟨hx0, hxq⟩, ⟨ht0, htq⟩, hlen⟩
  have hsign : ∀ g : ZMod q, (g = 1 ∨ g = -1) → g ∈ signs q := by
    intro g hg
    simp only [signs, mem_insert, mem_singleton]
    exact hg
  have hi : (e, f, U, V) ∈ idx C (x : ZMod q) := by
    simp only [idx, mem_product]
    exact ⟨hsign e he, hsign f hf, hUfib, hVfib⟩
  have hx0' : (x : ZMod q) ≠ 0 := by
    intro h0
    have := ZMod.val_cast_of_lt hxq
    rw [h0, ZMod.val_zero] at this
    omega
  by_cases hv : v = 1
  · -- the opening's hash type: the short signature is checked at the canonical digests
    subst hv
    rw [dig, ite_eq_left rfl] at h3 h4
    by_cases hxr : (x : ZMod q) = C.r
    · -- Case `x = r`: the distance predicate
      left
      have hxval : x = C.r.val := by
        rw [← hxr, ZMod.val_cast_of_lt hxq]
      have htL : t ≤ Lmax (D - 7 - derLen C.r.val) := by
        rw [← hxval]; exact le_Lmax_of_len ht0 hlen
      rw [hxr] at h4 hxU
      -- the verification point of `T` under `A` is `± R`
      obtain ⟨a, ha, hUa⟩ : ∃ a : ZMod q, (a = 1 ∨ a = -1) ∧ U = a • C.R := by
        rcases hfr U hU hxU with rfl | rfl
        · exact ⟨1, Or.inl rfl, (one_smul _ _).symm⟩
        · exact ⟨-1, Or.inr rfl, (neg_one_smul _ _).symm⟩
      have h4' : z0 • C.G + C.r • A = (a * (t : ZMod q)) • C.R := by
        rw [h4, hUa, smul_smul, mul_comm]
      exact distPred_of_relation hL he ha ht0 htL (fixed_r_relation C hq h1 h4')
    · right
      by_cases hxnr : (x : ZMod q) = -C.r
      · -- Case `x = q - r`: the sum `z₀ + z₁` is restricted
        have hxval : x = (-C.r).val := by
          rw [← hxnr, ZMod.val_cast_of_lt hxq]
        have htL : t ≤ Lmax (D - 7 - derLen (-C.r).val) := by
          rw [← hxval]; exact le_Lmax_of_len ht0 hlen
        rw [hxnr] at h4 hUfib
        have hsum : (z0 + z1) • C.G = (t : ZMod q) • U + (e * s) • C.R := by
          linear_combination (norm := module) h4 + h1
        have hsum' : z0 + z1 = C.coord ((t : ZMod q) • U + (e * s) • C.R) := by
          rw [← hsum, C.coord_smul]
        have hmem : z0 + z1 ∈ sumsNeg C D s := by
          unfold sumsNeg
          rw [mem_image]
          exact ⟨(t, U, e), by
            simp only [mem_product, mem_Icc]
            exact ⟨⟨ht0, htL⟩, hUfib, hsign e he⟩, hsum'.symm⟩
        unfold excSet excNeg
        rw [mem_union, mem_image]
        exact Or.inl ⟨(z0 + z1, z1), by simp [hmem], by simp⟩
      · -- Case `x ∉ {r, -r}`: a linear system with determinant `r² - x²`
        have c1 := cval_eq C h1 h4
        have c2 := cval_eq C h2 h3
        have hdet : C.r ^ 2 - (x : ZMod q) ^ 2 ≠ 0 := by
          have hfac : C.r ^ 2 - (x : ZMod q) ^ 2 = (C.r - x) * (C.r + x) := by ring
          rw [hfac]
          refine mul_ne_zero (sub_ne_zero.mpr (Ne.symm hxr)) ?_
          intro h0
          exact hxnr (by linear_combination h0)
        have hsol : sol1 C s (x, t) (e, f, U, V) = (z0, z1) := by
          simp only [sol1, Prod.mk.injEq]
          rw [← c1, ← c2]
          constructor
          · rw [div_eq_iff hdet]; ring
          · rw [div_eq_iff hdet]; ring
        unfold excSet excGen
        rw [mem_union, mem_union, mem_biUnion]
        exact Or.inr (Or.inl ⟨(x, t), hp, mem_image.mpr ⟨(e, f, U, V), hi, hsol⟩⟩)
  · -- another hash type: each candidate determines at most one canonical pair
    right
    rw [dig, ite_eq_right hv] at h3 h4
    have c1 := cval_eq C h1 h4
    have c2 := cval_eq C h2 h3
    have hsol : sol2 C s (y0 v) (y1 v) (x, t) (e, f, U, V) = (z0, z1) := by
      simp only [sol2, Prod.mk.injEq]
      rw [← c1, ← c2]
      constructor
      · rw [div_eq_iff hx0']; ring
      · rw [div_eq_iff hx0']; ring
    unfold excSet excOther
    rw [mem_union, mem_union, mem_biUnion]
    refine Or.inr (Or.inr ⟨v, mem_erase.mpr ⟨hv, mem_univ _⟩, ?_⟩)
    rw [mem_biUnion]
    exact ⟨(x, t), hp, mem_image.mpr ⟨(e, f, U, V), hi, hsol⟩⟩

/-! ### Honest signatures satisfy the relaxed predicate -/

/-- "The signer chooses `x = r`, so its search still uses the distance predicate" and "every
signature returned by the signing algorithm satisfies `P̃`": if the distance predicate holds
with `L = L_b`, then the witness of Section 5.2.3, with `T = (r, u)` and the opening's hash
type, satisfies the relaxed predicate, provided neither key is the identity. So the term `p`
in Lemma 1 cannot be improved. -/
theorem relaxed_of_distPred (hq : q ≠ 2) (hr : C.r ≠ 0)
    {D : ℕ} (hL : 2 * Lmax (D - 7 - derLen C.r.val) < q)
    {s : ZMod q} (hs : s ≠ 0) (y0 y1 : Fin 256 → ZMod q) {z0 z1 : ZMod q}
    (h : DistPred (Lmax (D - 7 - derLen C.r.val)) (2 * (z0 - z1)) s) :
    ∃ e : ZMod q, (e = 1 ∨ e = -1) ∧
      (C.r⁻¹ • ((e * s) • C.R - z1 • C.G) ≠ 0 → C.r⁻¹ • ((-(e * s)) • C.R - z0 • C.G) ≠ 0 →
        RelaxedAccepts C D s y0 y1 z0 z1) := by
  have : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  obtain ⟨e, u, he, hu1, huL, hchecks⟩ := signer_correct C hq hr hL hs h
  refine ⟨e, he, fun hA hB => ?_⟩
  obtain ⟨c1, c2, c3, c4⟩ := hchecks _ _ rfl rfl hA hB
  have hrpos : 0 < C.r.val := by
    rcases Nat.eq_zero_or_pos C.r.val with h0 | h0
    · exact absurd ((ZMod.val_eq_zero C.r).mp h0) hr
    · exact h0
  have hcast : ((C.r.val : ℕ) : ZMod q) = C.r := ZMod.natCast_zmod_val C.r
  have hlen : derLen C.r.val + derLen u + 7 ≤ D := by
    have h1 := (derLen_le_iff hu1).mpr huL
    have h2 := derLen_pos u
    omega
  refine ⟨_, _, C.r.val, u, 1, hrpos, ZMod.val_lt C.r, hu1, by omega, hlen, c1, c2, ?_, ?_⟩
  · rw [dig, ite_eq_left rfl, hcast]; exact c4
  · rw [dig, ite_eq_left rfl, hcast]; exact c3

/-! ### Lemma 1 -/

open scoped Classical in
/-- **Lemma 1, counting form.** Fix an authentic opening `Σ = (r, s)` and any digests `y0, y1`
for the other signature-hash types. Among the `q²` canonical digest pairs, at most

  `4 L_b q + 4 L_c q + 256 (16 K_D + 48 J_D)`

admit a witness for the relaxed predicate, where `b = D - 7 - Len(r)` and
`c = D - 7 - Len(q - r)`. There is no restriction on `D`: when `L_b ≥ q / 2` the bound exceeds
`q²` and holds trivially. -/
theorem lemma1_card (hq : q ≠ 2)
    (hfr : ∀ U : E, U ≠ 0 → C.xc U = C.r → U = C.R ∨ U = -C.R)
    (hneg : C.c ≤ (-C.r).val)
    (D : ℕ) (s : ZMod q) (y0 y1 : Fin 256 → ZMod q) :
    (univ.filter fun z : ZMod q × ZMod q => RelaxedAccepts C D s y0 y1 z.1 z.2).card
      ≤ 4 * Lmax (D - 7 - derLen C.r.val) * q
        + (4 * Lmax (D - 7 - derLen (-C.r).val) * q + 256 * (16 * KD q D + 48 * JD q C.c D)) := by
  have : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  by_cases hL : 2 * Lmax (D - 7 - derLen C.r.val) < q
  swap
  · -- `L_b ≥ q / 2`: the bound is at least `q²`, the number of all digest pairs
    have hall : (univ.filter fun z : ZMod q × ZMod q =>
        RelaxedAccepts C D s y0 y1 z.1 z.2).card ≤ q * q := by
      refine (card_filter_le _ _).trans ?_
      rw [card_univ, Fintype.card_prod, ZMod.card]
    have hbig : q * q ≤ 4 * Lmax (D - 7 - derLen C.r.val) * q :=
      Nat.mul_le_mul_right q (by omega)
    omega
  have hsub : (univ.filter fun z : ZMod q × ZMod q => RelaxedAccepts C D s y0 y1 z.1 z.2)
      ⊆ (univ.filter fun z : ZMod q × ZMod q =>
          2 * (z.1 - z.2) ∈ accSet q (Lmax (D - 7 - derLen C.r.val)) s) ∪ excSet C D s y0 y1 := by
    intro z hz
    rw [mem_filter] at hz
    rw [mem_union, mem_filter]
    rcases relaxed_imp C hq hfr hL hz.2 with h | h
    · exact Or.inl ⟨mem_univ _, (distPred_iff_mem_accSet hL _ _).mp h⟩
    · exact Or.inr h
  calc _ ≤ ((univ.filter fun z : ZMod q × ZMod q =>
          2 * (z.1 - z.2) ∈ accSet q (Lmax (D - 7 - derLen C.r.val)) s) ∪ excSet C D s y0 y1).card :=
        card_le_card hsub
    _ ≤ (univ.filter fun z : ZMod q × ZMod q =>
          2 * (z.1 - z.2) ∈ accSet q (Lmax (D - 7 - derLen C.r.val)) s).card
          + (excSet C D s y0 y1).card := card_union_le _ _
    _ ≤ _ := Nat.add_le_add (card_pairs_distPred_le hq _ s) (card_excSet_le C hneg D s y0 y1)

/-- The intended distance-test probability `p = 4 L_b / q`. -/
noncomputable def pD (C : CurveData q E) (D : ℕ) : ℚ :=
  4 * (Lmax (D - 7 - derLen C.r.val) : ℚ) / q

/-- The additive correction `Δ_D = 4 L_c / q + 256 (16 K_D + 48 J_D) / q²`. -/
noncomputable def DeltaD (C : CurveData q E) (D : ℕ) : ℚ :=
  4 * (Lmax (D - 7 - derLen (-C.r).val) : ℚ) / q
    + 256 * (16 * (KD q D : ℚ) + 48 * (JD q C.c D : ℚ)) / (q : ℚ) ^ 2

open scoped Classical in
/-- **Lemma 1.** For a uniform canonical digest pair, the probability that any witness satisfies
the relaxed predicate is at most `p + Δ_D`. The bound holds for every choice of the digests of
the other hash types, and the witness may depend on all digests. -/
theorem lemma1 (hq : q ≠ 2)
    (hfr : ∀ U : E, U ≠ 0 → C.xc U = C.r → U = C.R ∨ U = -C.R)
    (hneg : C.c ≤ (-C.r).val)
    (D : ℕ) (s : ZMod q) (y0 y1 : Fin 256 → ZMod q) :
    ((univ.filter fun z : ZMod q × ZMod q => RelaxedAccepts C D s y0 y1 z.1 z.2).card : ℚ)
        / (q : ℚ) ^ 2
      ≤ pD C D + DeltaD C D := by
  have hq0 : (0 : ℚ) < q := by exact_mod_cast (Fact.out : q.Prime).pos
  have hq0' : (q : ℚ) ≠ 0 := hq0.ne'
  have h := lemma1_card C hq hfr hneg D s y0 y1
  have hcast : ((univ.filter fun z : ZMod q × ZMod q => RelaxedAccepts C D s y0 y1 z.1 z.2).card : ℚ)
      ≤ 4 * (Lmax (D - 7 - derLen C.r.val) : ℚ) * q
        + (4 * (Lmax (D - 7 - derLen (-C.r).val) : ℚ) * q
          + 256 * (16 * (KD q D : ℚ) + 48 * (JD q C.c D : ℚ))) := by
    exact_mod_cast h
  unfold pD DeltaD
  rw [div_le_iff₀ (pow_pos hq0 2)]
  calc _ ≤ _ := hcast
    _ = _ := by field_simp

open scoped Classical in
/-- Lemma 1 with the two facts about `r` derived from `r, q - r ≥ p_curve - q`, as in the second
paragraph of Appendix A. -/
theorem lemma1' (hq : q ≠ 2) (hr : C.c ≤ C.r.val) (hneg : C.c ≤ (-C.r).val)
    (D : ℕ) (s : ZMod q) (y0 y1 : Fin 256 → ZMod q) :
    ((univ.filter fun z : ZMod q × ZMod q => RelaxedAccepts C D s y0 y1 z.1 z.2).card : ℚ)
        / (q : ℚ) ^ 2
      ≤ pD C D + DeltaD C D :=
  lemma1 C hq (C.fiber_r hq hr) hneg D s y0 y1

end PQSB
