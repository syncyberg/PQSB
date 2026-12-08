/-
Practical Quantum Safe Bitcoin: Lean 4 formalization.

DER integer lengths (Section 5.2.4, "The predicate", and Appendix A.4).
-/
module

public import Mathlib.Data.Nat.Size
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

set_option exponentiation.threshold 600

namespace PQSB

open Finset

/-- `Len(x)`: the DER integer-payload length in bytes of a positive integer `x`.
A positive integer of bit length `n` needs `n / 8 + 1` bytes: one byte per eight bits, plus a
leading zero byte when the top bit of the leading byte would otherwise be set. -/
def derLen (x : ℕ) : ℕ := Nat.size x / 8 + 1

/-- `L_a = 2^(8a-1) - 1`: the largest positive integer whose DER payload fits in `a` bytes.
With truncated subtraction this is `0` for `a = 0`, matching the paper's convention `L_c = 0`
for `c < 1`. -/
def Lmax (a : ℕ) : ℕ := 2 ^ (8 * a - 1) - 1

@[simp] theorem Lmax_zero : Lmax 0 = 0 := by simp [Lmax]

theorem derLen_pos (x : ℕ) : 0 < derLen x := Nat.succ_pos _

/-- A positive integer has payload length at most `a` exactly when it is at most `L_a`. -/
theorem derLen_le_iff {x a : ℕ} (hx : 0 < x) : derLen x ≤ a ↔ x ≤ Lmax a := by
  unfold derLen Lmax
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp only [Nat.mul_zero, Nat.zero_sub, pow_zero, Nat.sub_self]
    omega
  · have h2 : 0 < 2 ^ (8 * a - 1) := by positivity
    have h3 : x ≤ 2 ^ (8 * a - 1) - 1 ↔ Nat.size x ≤ 8 * a - 1 := by
      rw [Nat.size_le]; omega
    rw [h3]; omega

theorem Lmax_mono {a b : ℕ} (h : a ≤ b) : Lmax a ≤ Lmax b := by
  unfold Lmax
  have : 2 ^ (8 * a - 1) ≤ 2 ^ (8 * b - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- The byte limit `D` leaves `D - 7 - Len(x)` bytes for the second component. -/
theorem le_Lmax_of_len {D x t : ℕ} (ht : 0 < t) (h : derLen x + derLen t + 7 ≤ D) :
    t ≤ Lmax (D - 7 - derLen x) := by
  rw [← derLen_le_iff ht]; omega

/-! ### The encoding counts `K_D` and `J_D` -/

/-- The nonzero scalar pairs `(x, t)` below `q` with `Len(x) + Len(t) ≤ D - 7`. -/
def pairsD (q D : ℕ) : Finset (ℕ × ℕ) :=
  ((Ioo 0 q) ×ˢ (Ioo 0 q)).filter fun p => derLen p.1 + derLen p.2 + 7 ≤ D

/-- `K_D`: the number of nonzero scalar pairs `(x, t)` with `Len(x) + Len(t) ≤ D - 7`. -/
def KD (q D : ℕ) : ℕ := (pairsD q D).card

/-- `J_D`: the number of those pairs with `x < c`, where `c = p_curve - q`. -/
def JD (q c D : ℕ) : ℕ := ((pairsD q D).filter fun p => p.1 < c).card

theorem mem_pairsD {q D : ℕ} {p : ℕ × ℕ} :
    p ∈ pairsD q D ↔ (0 < p.1 ∧ p.1 < q) ∧ (0 < p.2 ∧ p.2 < q) ∧ derLen p.1 + derLen p.2 + 7 ≤ D := by
  simp [pairsD, and_assoc]

/-- `∑_{p} (64 if x < c else 16) = 16 K_D + 48 J_D`. -/
theorem sum_weights_pairsD (q c D : ℕ) :
    ∑ p ∈ pairsD q D, (if p.1 < c then 64 else 16) = 16 * KD q D + 48 * JD q c D := by
  have h : ∀ p ∈ pairsD q D, (if p.1 < c then 64 else 16) = 16 + 48 * (if p.1 < c then 1 else 0) := by
    intro p _; split_ifs <;> rfl
  rw [sum_congr rfl h, sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, KD, JD, card_filter]
  ring

/-! ### Closed forms for the counts (Appendix A.4) -/

/-- The number of `x` with `0 < x < n` and `Len(x) ≤ a` is `min L_a (n - 1)`. -/
theorem card_derLen_le (n a : ℕ) :
    ((Ioo 0 n).filter fun x => derLen x ≤ a).card = min (Lmax a) (n - 1) := by
  have h : ((Ioo 0 n).filter fun x => derLen x ≤ a) = Icc 1 (min (Lmax a) (n - 1)) := by
    ext x
    simp only [mem_filter, mem_Ioo, mem_Icc]
    constructor
    · rintro ⟨⟨h0, hn⟩, hl⟩
      rw [derLen_le_iff h0] at hl
      exact ⟨h0, le_min hl (by omega)⟩
    · rintro ⟨h0, hm⟩
      have h1 := le_min_iff.mp hm
      exact ⟨⟨h0, by omega⟩, (derLen_le_iff h0).mpr h1.1⟩
  rw [h, Nat.card_Icc]; omega

/-- `n_a`: the number of nonzero scalars below `n` whose DER payload has exactly `a` bytes. -/
def nLen (n a : ℕ) : ℕ := ((Ioo 0 n).filter fun x => derLen x = a).card

/-- `n_a = min L_a (n-1) - min L_{a-1} (n-1)` for `a ≥ 1`. -/
theorem nLen_eq (n a : ℕ) (ha : 1 ≤ a) :
    nLen n a = min (Lmax a) (n - 1) - min (Lmax (a - 1)) (n - 1) := by
  have hsplit : ((Ioo 0 n).filter fun x => derLen x ≤ a)
      = ((Ioo 0 n).filter fun x => derLen x ≤ a - 1) ∪ ((Ioo 0 n).filter fun x => derLen x = a) := by
    ext x; simp only [mem_filter, mem_union]; constructor
    · rintro ⟨hx, hl⟩
      by_cases h : derLen x = a
      · exact Or.inr ⟨hx, h⟩
      · exact Or.inl ⟨hx, by omega⟩
    · rintro (⟨hx, hl⟩ | ⟨hx, hl⟩)
      · exact ⟨hx, by omega⟩
      · exact ⟨hx, by omega⟩
  have hdisj : Disjoint ((Ioo 0 n).filter fun x => derLen x ≤ a - 1)
      ((Ioo 0 n).filter fun x => derLen x = a) := by
    rw [disjoint_left]; intro x h1 h2
    simp only [mem_filter] at h1 h2; omega
  have hcard := congrArg Finset.card hsplit
  rw [card_union_of_disjoint hdisj, card_derLen_le, card_derLen_le] at hcard
  unfold nLen; omega

/-- For the secp256k1 size range `2^255 < n ≤ 2^256`, the paper's values
`n_1 = 127`, `n_a = 255 · 2^(8a-9)` for `2 ≤ a ≤ 32`, and `n_33 = n - 2^255`. -/
theorem nLen_one {n : ℕ} (hn : 128 ≤ n) : nLen n 1 = 127 := by
  rw [nLen_eq n 1 le_rfl]; simp [Lmax]; omega

theorem nLen_mid {n a : ℕ} (hn : 2 ^ 255 < n) (ha2 : 2 ≤ a) (ha32 : a ≤ 32) :
    nLen n a = 255 * 2 ^ (8 * a - 9) := by
  rw [nLen_eq n a (by omega)]
  have h1 : Lmax a ≤ n - 1 := by
    have : Lmax a ≤ Lmax 32 := Lmax_mono ha32
    have h32 : Lmax 32 = 2 ^ 255 - 1 := by simp [Lmax]
    omega
  have h2 : Lmax (a - 1) ≤ n - 1 := (Lmax_mono (Nat.sub_le a 1)).trans h1
  rw [min_eq_left h1, min_eq_left h2]
  unfold Lmax
  have e1 : 8 * a - 1 = (8 * a - 9) + 8 := by omega
  have e2 : 8 * (a - 1) - 1 = 8 * a - 9 := by omega
  rw [e1, e2, pow_add]
  have : 0 < 2 ^ (8 * a - 9) := by positivity
  omega

theorem nLen_top {n : ℕ} (hn : 2 ^ 255 < n) (hn' : n ≤ 2 ^ 256) : nLen n 33 = n - 2 ^ 255 := by
  rw [nLen_eq n 33 (by norm_num)]
  have h33 : Lmax 33 = 2 ^ 263 - 1 := by simp [Lmax]
  have h32 : Lmax 32 = 2 ^ 255 - 1 := by simp [Lmax]
  have hp : (2:ℕ) ^ 256 ≤ 2 ^ 263 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
  have h1 : min (Lmax 33) (n - 1) = n - 1 := by rw [h33]; apply min_eq_right; omega
  have h2 : min (Lmax (33 - 1)) (n - 1) = 2 ^ 255 - 1 := by
    rw [show (33 - 1 : ℕ) = 32 by norm_num, h32]; apply min_eq_left; omega
  rw [h1, h2]
  have : 0 < 2 ^ 255 := by positivity
  omega

/-- `K_D = ∑_x #{t : Len(t) ≤ D - 7 - Len(x)}`, grouped by the length of `x`:
`K_D = ∑_{a=1}^{m} n_a · min(L_{D-7-a}, q-1)` whenever every `x < q` has `Len(x) ≤ m`.
For `2^255 < q < 2^256` take `m = 33`. This is the paper's double sum `∑_{a+b ≤ D-7} n_a n_b`
with the inner sum over `b` evaluated. -/
theorem KD_eq_sum (q D m : ℕ) (hm : ∀ x, 0 < x → x < q → derLen x ≤ m) :
    KD q D = ∑ a ∈ Icc 1 m, nLen q a * min (Lmax (D - 7 - a)) (q - 1) := by
  unfold KD pairsD
  rw [card_filter, sum_product]
  have hinner : ∀ x ∈ Ioo 0 q,
      (∑ t ∈ Ioo 0 q, if derLen (x, t).1 + derLen (x, t).2 + 7 ≤ D then 1 else 0)
        = min (Lmax (D - 7 - derLen x)) (q - 1) := by
    intro x _
    dsimp only
    rw [← card_filter, ← card_derLen_le]
    congr 1; ext t
    simp only [mem_filter]
    have hl := derLen_pos x
    have hl' := derLen_pos t
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by omega⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by omega⟩
  rw [sum_congr rfl hinner]
  rw [← sum_fiberwise_of_maps_to (g := derLen) (t := Icc 1 m)
    (fun x hx => by
      rw [mem_Ioo] at hx
      exact mem_Icc.mpr ⟨derLen_pos x, hm x hx.1 hx.2⟩)]
  apply sum_congr rfl
  intro a _
  rw [sum_congr rfl (g := fun _ => min (Lmax (D - 7 - a)) (q - 1))
    (fun x hx => by rw [(mem_filter.mp hx).2])]
  rw [sum_const, smul_eq_mul, nLen]

/-- The same grouping for `J_D`, with `x` restricted to `x < c`. -/
theorem JD_eq_sum (q c D m : ℕ) (hc : c ≤ q) (hm : ∀ x, 0 < x → x < q → derLen x ≤ m) :
    JD q c D = ∑ a ∈ Icc 1 m, nLen c a * min (Lmax (D - 7 - a)) (q - 1) := by
  have hset : ((pairsD q D).filter fun p => p.1 < c)
      = ((Ioo 0 c) ×ˢ (Ioo 0 q)).filter fun p => derLen p.1 + derLen p.2 + 7 ≤ D := by
    ext p
    simp only [pairsD, mem_filter, mem_product, mem_Ioo]
    constructor
    · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩; exact ⟨⟨⟨h1, h5⟩, h3⟩, h4⟩
    · rintro ⟨⟨⟨h1, h5⟩, h3⟩, h4⟩; exact ⟨⟨⟨⟨h1, by omega⟩, h3⟩, h4⟩, h5⟩
  unfold JD
  rw [hset, card_filter, sum_product]
  have hinner : ∀ x ∈ Ioo 0 c,
      (∑ t ∈ Ioo 0 q, if derLen (x, t).1 + derLen (x, t).2 + 7 ≤ D then 1 else 0)
        = min (Lmax (D - 7 - derLen x)) (q - 1) := by
    intro x _
    dsimp only
    rw [← card_filter, ← card_derLen_le]
    congr 1; ext t
    simp only [mem_filter]
    have hl := derLen_pos x
    have hl' := derLen_pos t
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by omega⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by omega⟩
  rw [sum_congr rfl hinner]
  rw [← sum_fiberwise_of_maps_to (g := derLen) (t := Icc 1 m)
    (fun x hx => by
      rw [mem_Ioo] at hx
      exact mem_Icc.mpr ⟨derLen_pos x, hm x hx.1 (by omega)⟩)]
  apply sum_congr rfl
  intro a _
  rw [sum_congr rfl (g := fun _ => min (Lmax (D - 7 - a)) (q - 1))
    (fun x hx => by rw [(mem_filter.mp hx).2])]
  rw [sum_const, smul_eq_mul, nLen]

/-- **Appendix A.4:** `K_D = ∑_{1 ≤ a, b ≤ m, a + b ≤ D - 7} n_a n_b`, and for `J_D` "replace the
first factor by the count of values `1 ≤ x < p_curve - q` with that payload length". The first
factor counts `x` below `c`, the second counts `t` below `q`. -/
theorem card_pairs_eq_double_sum (c q D m : ℕ) (hc : c ≤ q)
    (hm : ∀ x, 0 < x → x < q → derLen x ≤ m) :
    (((Ioo 0 c) ×ˢ (Ioo 0 q)).filter fun p => derLen p.1 + derLen p.2 + 7 ≤ D).card
      = ∑ a ∈ Icc 1 m, ∑ b ∈ Icc 1 m, if a + b + 7 ≤ D then nLen c a * nLen q b else 0 := by
  have hmaps : ∀ p ∈ ((Ioo 0 c) ×ˢ (Ioo 0 q)).filter (fun p => derLen p.1 + derLen p.2 + 7 ≤ D),
      (derLen p.1, derLen p.2) ∈ (Icc 1 m) ×ˢ (Icc 1 m) := by
    intro p hp
    simp only [mem_filter, mem_product, mem_Ioo] at hp
    simp only [mem_product, mem_Icc]
    exact ⟨⟨derLen_pos _, hm _ hp.1.1.1 (by omega)⟩, ⟨derLen_pos _, hm _ hp.1.2.1 hp.1.2.2⟩⟩
  rw [card_eq_sum_card_fiberwise (f := fun p : ℕ × ℕ => (derLen p.1, derLen p.2))
    (t := (Icc 1 m) ×ˢ (Icc 1 m)) (fun p hp => mem_coe.mpr (hmaps p (mem_coe.mp hp))), sum_product]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  split_ifs with hab
  · rw [nLen, nLen, ← card_product]
    congr 1
    ext p
    simp only [mem_filter, mem_product, mem_Ioo, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hx, _⟩, h1, h2⟩
      exact ⟨⟨hx.1, h1⟩, ⟨hx.2, h2⟩⟩
    · rintro ⟨⟨hx, h1⟩, ⟨ht, h2⟩⟩
      exact ⟨⟨⟨hx, ht⟩, by omega⟩, h1, h2⟩
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro p hp
    simp only [mem_filter] at hp
    simp only [Prod.mk.injEq, not_and]
    intro h1 h2
    omega

theorem KD_eq_double_sum (q D m : ℕ) (hm : ∀ x, 0 < x → x < q → derLen x ≤ m) :
    KD q D = ∑ a ∈ Icc 1 m, ∑ b ∈ Icc 1 m, if a + b + 7 ≤ D then nLen q a * nLen q b else 0 :=
  card_pairs_eq_double_sum q q D m le_rfl hm

theorem JD_eq_double_sum (q c D m : ℕ) (hc : c ≤ q) (hm : ∀ x, 0 < x → x < q → derLen x ≤ m) :
    JD q c D = ∑ a ∈ Icc 1 m, ∑ b ∈ Icc 1 m, if a + b + 7 ≤ D then nLen c a * nLen q b else 0 := by
  have hset : ((pairsD q D).filter fun p => p.1 < c)
      = ((Ioo 0 c) ×ˢ (Ioo 0 q)).filter fun p => derLen p.1 + derLen p.2 + 7 ≤ D := by
    ext p
    simp only [pairsD, mem_filter, mem_product, mem_Ioo]
    constructor
    · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩; exact ⟨⟨⟨h1, h5⟩, h3⟩, h4⟩
    · rintro ⟨⟨⟨h1, h5⟩, h3⟩, h4⟩; exact ⟨⟨⟨⟨h1, by omega⟩, h3⟩, h4⟩, h5⟩
  unfold JD
  rw [hset]
  exact card_pairs_eq_double_sum c q D m hc hm

/-- The paper's expression for the count below `c`:
`m_a = max {0, min(c - 1, L_a) - L_{a-1}}` (with truncated subtraction). -/
theorem nLen_eq_paper (c a : ℕ) (ha : 1 ≤ a) :
    nLen c a = min (c - 1) (Lmax a) - Lmax (a - 1) := by
  rw [nLen_eq c a ha]
  have hmono : Lmax (a - 1) ≤ Lmax a := Lmax_mono (Nat.sub_le a 1)
  rcases le_total (Lmax (a - 1)) (c - 1) with h | h
  · rw [min_eq_left h, min_comm]
  · have h1 : min (Lmax a) (c - 1) ≤ c - 1 := min_le_right _ _
    have h2 : min (c - 1) (Lmax a) ≤ c - 1 := min_le_left _ _
    rw [min_eq_right h]
    omega

/-- Every scalar below `2^256` has a DER payload of at most 33 bytes. -/
theorem derLen_le_33 {q : ℕ} (hq : q ≤ 2 ^ 256) (x : ℕ) (_ : 0 < x) (hx : x < q) : derLen x ≤ 33 := by
  unfold derLen
  have : Nat.size x ≤ 256 := Nat.size_le.mpr (by omega)
  omega

end PQSB
