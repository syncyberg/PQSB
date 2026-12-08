/-
Practical Quantum Safe Bitcoin: Lean 4 formalization.

Section 5.2.1: the distance predicate for one position (`h = 1`).
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace PQSB

open Finset

variable {q : ℕ}

/-- Distance modulo `q`: `dist_q(a, b) = min {(a - b) mod q, (b - a) mod q}`,
using residues in `{0, …, q - 1}`. The paper writes it as `|a - b|`, the absolute
value of the representative of `a - b` in `{-(q-1)/2, …, (q-1)/2}`; the two agree
by `distq_eq_natAbs_valMinAbs`. -/
def distq (a b : ZMod q) : ℕ := min (a - b).val (b - a).val

/-- The distance as the paper defines it: the absolute value of the representative
of `a - b` in `(-q/2, q/2]`, which for odd `q` is `{-(q-1)/2, …, (q-1)/2}`. -/
theorem distq_eq_natAbs_valMinAbs [NeZero q] (a b : ZMod q) :
    distq a b = (a - b).valMinAbs.natAbs := by
  rw [ZMod.valMinAbs_natAbs_eq_min, distq, ← neg_sub a b, ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · rfl

/-- The window `W_L = {-L, …, -1, 1, …, L}` as a set of residues modulo `q`. -/
def window (q L : ℕ) : Finset (ZMod q) :=
  (Icc 1 L).image (fun i : ℕ => (i : ZMod q)) ∪ (Icc 1 L).image (fun i : ℕ => -(i : ZMod q))

theorem mem_window {L : ℕ} {x : ZMod q} :
    x ∈ window q L ↔ ∃ i : ℕ, 1 ≤ i ∧ i ≤ L ∧ (x = (i : ZMod q) ∨ x = -(i : ZMod q)) := by
  simp only [window, mem_union, mem_image, mem_Icc]
  constructor
  · rintro (⟨i, ⟨h1, h2⟩, rfl⟩ | ⟨i, ⟨h1, h2⟩, rfl⟩)
    · exact ⟨i, h1, h2, Or.inl rfl⟩
    · exact ⟨i, h1, h2, Or.inr rfl⟩
  · rintro ⟨i, h1, h2, (rfl | rfl)⟩
    · exact Or.inl ⟨i, ⟨h1, h2⟩, rfl⟩
    · exact Or.inr ⟨i, ⟨h1, h2⟩, rfl⟩

/-- `W_L` is symmetric. -/
theorem neg_mem_window {L : ℕ} {x : ZMod q} (hx : x ∈ window q L) : -x ∈ window q L := by
  rw [mem_window] at hx ⊢
  obtain ⟨i, h1, h2, (rfl | rfl)⟩ := hx
  · exact ⟨i, h1, h2, Or.inr rfl⟩
  · exact ⟨i, h1, h2, Or.inl (neg_neg _)⟩

/-- For `L < q/2`, membership in `W_L` says that the smaller of the two residues of `x` and
`-x` is positive and at most `L`. -/
theorem mem_window_iff_val [NeZero q] {L : ℕ} (hL : 2 * L < q) (x : ZMod q) :
    x ∈ window q L ↔ 0 < min x.val (-x).val ∧ min x.val (-x).val ≤ L := by
  rw [mem_window, lt_min_iff, min_le_iff]
  constructor
  · rintro ⟨i, h1, h2, hx⟩
    have hiq : i < q := by omega
    have hval : ((i : ℕ) : ZMod q).val = i := ZMod.val_cast_of_lt hiq
    have hne : ((i : ℕ) : ZMod q) ≠ 0 := by
      intro h0
      rw [h0, ZMod.val_zero] at hval
      omega
    have hneg : (-((i : ℕ) : ZMod q)).val = q - i := by
      rw [ZMod.neg_val, ite_eq_right hne, hval]
    rcases hx with rfl | rfl
    · rw [hval, hneg]
      exact ⟨⟨by omega, by omega⟩, Or.inl h2⟩
    · rw [neg_neg, hval, hneg]
      exact ⟨⟨by omega, by omega⟩, Or.inr h2⟩
  · rintro ⟨⟨hpos1, hpos2⟩, hle⟩
    rcases hle with h | h
    · exact ⟨x.val, hpos1, h, Or.inl (ZMod.natCast_zmod_val x).symm⟩
    · refine ⟨(-x).val, hpos2, h, Or.inr ?_⟩
      rw [ZMod.natCast_zmod_val, neg_neg]

/-- `0 < dist_q(a, b) ≤ L` exactly when `a - b ∈ W_L`. -/
theorem distq_pos_le_iff [NeZero q] {L : ℕ} (hL : 2 * L < q) (a b : ZMod q) :
    (0 < distq a b ∧ distq a b ≤ L) ↔ a - b ∈ window q L := by
  unfold distq
  rw [mem_window_iff_val hL, neg_sub]

/-- The distance predicate of Section 5.2.1 for a difference `d` and a committed
scalar `s`: `0 < dist_q(s, d) ≤ L` or `0 < dist_q(s, -d) ≤ L`. -/
def DistPred (L : ℕ) (d s : ZMod q) : Prop :=
  (0 < distq s d ∧ distq s d ≤ L) ∨ (0 < distq s (-d) ∧ distq s (-d) ≤ L)

/-- The acceptance set `(W_L - s) ∪ (W_L + s)`. -/
def accSet (q L : ℕ) (s : ZMod q) : Finset (ZMod q) :=
  (window q L).image (fun w => w - s) ∪ (window q L).image (fun w => w + s)

theorem distPred_iff_window [NeZero q] {L : ℕ} (hL : 2 * L < q) (d s : ZMod q) :
    DistPred L d s ↔ (d - s ∈ window q L ∨ d + s ∈ window q L) := by
  unfold DistPred
  rw [distq_pos_le_iff hL, distq_pos_le_iff hL, sub_neg_eq_add, add_comm s d]
  constructor
  · rintro (h | h)
    · left; have := neg_mem_window h; rwa [neg_sub] at this
    · right; exact h
  · rintro (h | h)
    · left; have := neg_mem_window h; rwa [neg_sub] at this
    · right; exact h

theorem mem_accSet {L : ℕ} {d s : ZMod q} :
    d ∈ accSet q L s ↔ (d + s ∈ window q L ∨ d - s ∈ window q L) := by
  simp only [accSet, mem_union, mem_image]
  constructor
  · rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
    · left; rwa [sub_add_cancel]
    · right; rwa [add_sub_cancel_right]
  · rintro (h | h)
    · exact Or.inl ⟨d + s, h, add_sub_cancel_right d s⟩
    · exact Or.inr ⟨d - s, h, sub_add_cancel d s⟩

/-- Section 5.2.1: for fixed `s`, the predicate accepts exactly when
`d ∈ (W_L - s) ∪ (W_L + s)`. -/
theorem distPred_iff_mem_accSet [NeZero q] {L : ℕ} (hL : 2 * L < q) (d s : ZMod q) :
    DistPred L d s ↔ d ∈ accSet q L s := by
  rw [distPred_iff_window hL, mem_accSet, or_comm]

/-- Replacing `s` by `-s` leaves the distance predicate unchanged (Section 5.2.4). -/
theorem distPred_neg [NeZero q] {L : ℕ} (hL : 2 * L < q) (d s : ZMod q) :
    DistPred L d (-s) ↔ DistPred L d s := by
  rw [distPred_iff_window hL, distPred_iff_window hL, sub_neg_eq_add, ← sub_eq_add_neg, or_comm]

/-- The predicate depends on the difference `d` only up to sign. -/
theorem distPred_neg_diff (L : ℕ) (d s : ZMod q) : DistPred L (-d) s ↔ DistPred L d s := by
  unfold DistPred
  rw [neg_neg, or_comm]

/-! ### Cardinalities -/

theorem card_window_le (q L : ℕ) : (window q L).card ≤ 2 * L := by
  unfold window
  calc _ ≤ ((Icc 1 L).image (fun i : ℕ => (i : ZMod q))).card
          + ((Icc 1 L).image (fun i : ℕ => -(i : ZMod q))).card := card_union_le _ _
    _ ≤ (Icc 1 L).card + (Icc 1 L).card := Nat.add_le_add card_image_le card_image_le
    _ = 2 * L := by rw [Nat.card_Icc]; omega

/-- `|W_L| = 2L` when `L < q/2`. -/
theorem card_window [NeZero q] {L : ℕ} (hL : 2 * L < q) : (window q L).card = 2 * L := by
  have hinj : ∀ i ∈ Icc 1 L, ∀ j ∈ Icc 1 L, ((i : ℕ) : ZMod q) = (j : ZMod q) → i = j := by
    intro i hi j hj h
    rw [mem_Icc] at hi hj
    have := congrArg ZMod.val h
    rwa [ZMod.val_cast_of_lt (by omega), ZMod.val_cast_of_lt (by omega)] at this
  have h1 : ((Icc 1 L).image (fun i : ℕ => (i : ZMod q))).card = L := by
    rw [card_image_of_injOn, Nat.card_Icc]
    · omega
    · intro i hi j hj h
      exact hinj i (mem_coe.mp hi) j (mem_coe.mp hj) h
  have h2 : ((Icc 1 L).image (fun i : ℕ => -(i : ZMod q))).card = L := by
    rw [card_image_of_injOn, Nat.card_Icc]
    · omega
    · intro i hi j hj h
      exact hinj i (mem_coe.mp hi) j (mem_coe.mp hj) (neg_injective h)
  have hd : Disjoint ((Icc 1 L).image (fun i : ℕ => (i : ZMod q)))
      ((Icc 1 L).image (fun i : ℕ => -(i : ZMod q))) := by
    rw [disjoint_left]
    intro x hx1 hx2
    simp only [mem_image, mem_Icc] at hx1 hx2
    obtain ⟨i, ⟨hi1, hi2⟩, rfl⟩ := hx1
    obtain ⟨j, ⟨hj1, hj2⟩, hij⟩ := hx2
    have h0 : ((i + j : ℕ) : ZMod q) = 0 := by
      push_cast; rw [← hij]; ring
    rw [ZMod.natCast_eq_zero_iff] at h0
    have := Nat.le_of_dvd (by omega) h0
    omega
  unfold window
  rw [card_union_of_disjoint hd, h1, h2]; omega

theorem card_accSet_le (q L : ℕ) (s : ZMod q) : (accSet q L s).card ≤ 4 * L := by
  unfold accSet
  calc _ ≤ ((window q L).image (fun w => w - s)).card
          + ((window q L).image (fun w => w + s)).card := card_union_le _ _
    _ ≤ (window q L).card + (window q L).card := Nat.add_le_add card_image_le card_image_le
    _ ≤ 4 * L := by have := card_window_le q L; omega

/-- Section 5.2.1: if the two sets `W_L - s` and `W_L + s` are disjoint, the predicate accepts
exactly `4L` of the `q` values of `d`. -/
theorem card_accSet [NeZero q] {L : ℕ} (hL : 2 * L < q) (s : ZMod q)
    (hdisj : Disjoint ((window q L).image (fun w => w - s)) ((window q L).image (fun w => w + s))) :
    (accSet q L s).card = 4 * L := by
  unfold accSet
  rw [card_union_of_disjoint hdisj, card_image_of_injective _ (sub_left_injective),
    card_image_of_injective _ (add_left_injective s), card_window hL]
  omega

/-! ### Exact length: the honest probability `p_D - p_{D-1}`

The honest signer uses a short signature of exact length `D`, so its scalar `u` satisfies
`L' < u ≤ L` with `L = L_b` and `L' = L_{b-1}`. -/

theorem window_subset {L' L : ℕ} (h : L' ≤ L) : window q L' ⊆ window q L := by
  intro x hx
  rw [mem_window] at hx ⊢
  obtain ⟨i, h1, h2, hi⟩ := hx
  exact ⟨i, h1, h2.trans h, hi⟩

theorem accSet_subset {L' L : ℕ} (h : L' ≤ L) (s : ZMod q) : accSet q L' s ⊆ accSet q L s := by
  unfold accSet
  exact union_subset_union (image_subset_image (window_subset h))
    (image_subset_image (window_subset h))

/-- The distance predicate with distances restricted to `(L', L]`. -/
def DistPredExact (L' L : ℕ) (d s : ZMod q) : Prop :=
  (L' < distq s d ∧ distq s d ≤ L) ∨ (L' < distq s (-d) ∧ distq s (-d) ≤ L)

theorem distq_exact_iff [NeZero q] {L' L : ℕ} (hL : 2 * L < q) (h : L' ≤ L) (a b : ZMod q) :
    (L' < distq a b ∧ distq a b ≤ L) ↔ a - b ∈ window q L ∧ a - b ∉ window q L' := by
  rw [← distq_pos_le_iff hL, ← distq_pos_le_iff (by omega : 2 * L' < q)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨by omega, h2⟩, fun h3 => by omega⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨?_, h2⟩
    by_contra hcon
    exact h3 ⟨h1, by omega⟩

/-- With `W_L - s` and `W_L + s` disjoint, the exact-length predicate accepts exactly the
differences in `accSet L s \ accSet L' s`. -/
theorem distPredExact_iff [NeZero q] {L' L : ℕ} (hL : 2 * L < q) (h : L' ≤ L) (d s : ZMod q)
    (hdisj : Disjoint ((window q L).image (fun w => w - s)) ((window q L).image (fun w => w + s))) :
    DistPredExact L' L d s ↔ d ∈ accSet q L s \ accSet q L' s := by
  unfold DistPredExact
  rw [distq_exact_iff hL h, distq_exact_iff hL h, sub_neg_eq_add, add_comm s d, mem_sdiff,
    mem_accSet, mem_accSet]
  have hsym : ∀ M : ℕ, s - d ∈ window q M ↔ d - s ∈ window q M := by
    intro M
    constructor <;> intro hm <;> have := neg_mem_window hm <;> rwa [neg_sub] at this
  rw [hsym L, hsym L']
  have hboth : ¬ (d - s ∈ window q L ∧ d + s ∈ window q L) := by
    rintro ⟨h1, h2⟩
    have m1 : d ∈ (window q L).image (fun w => w + s) :=
      mem_image.mpr ⟨d - s, h1, sub_add_cancel d s⟩
    have m2 : d ∈ (window q L).image (fun w => w - s) :=
      mem_image.mpr ⟨d + s, h2, add_sub_cancel_right d s⟩
    exact disjoint_left.mp hdisj m2 m1
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨Or.inr h1, fun h3 => h3.elim (fun h4 => hboth ⟨h1, window_subset h h4⟩) h2⟩
    · exact ⟨Or.inl h1, fun h3 => h3.elim h2 (fun h4 => hboth ⟨window_subset h h4, h1⟩)⟩
  · rintro ⟨h1 | h1, h2⟩
    · exact Or.inr ⟨h1, fun h3 => h2 (Or.inl h3)⟩
    · exact Or.inl ⟨h1, fun h3 => h2 (Or.inr h3)⟩

/-- **The honest probability at exact length** (Sections 7.2.3 and 8.2): the exact-length
predicate accepts `4 (L - L')` differences, so with `L = L_b`, `L' = L_{b-1}` its probability is
`p_D - p_{D-1}`. -/
theorem card_accSet_sdiff [NeZero q] {L' L : ℕ} (hL : 2 * L < q) (h : L' ≤ L) (s : ZMod q)
    (hdisj : Disjoint ((window q L).image (fun w => w - s)) ((window q L).image (fun w => w + s))) :
    (accSet q L s \ accSet q L' s).card = 4 * (L - L') := by
  have hdisj' : Disjoint ((window q L').image (fun w => w - s))
      ((window q L').image (fun w => w + s)) :=
    hdisj.mono (image_subset_image (window_subset h)) (image_subset_image (window_subset h))
  rw [card_sdiff_of_subset (accSet_subset h s), card_accSet hL s hdisj,
    card_accSet (by omega) s hdisj']
  omega

/-! ### From digest pairs to differences

The challenge is a pair `(z₀, z₁)` and the difference is `d = (z₀ - z₁) / κ` with
`κ = 2⁻¹ mod q`, that is `d = 2 (z₀ - z₁)`. -/

theorem two_ne_zero_zmod [Fact q.Prime] (hq : q ≠ 2) : (2 : ZMod q) ≠ 0 := by
  intro h
  have h2 : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h2
  exact hq ((Nat.prime_dvd_prime_iff_eq (Fact.out : q.Prime) Nat.prime_two).mp h2)

/-- `d = (z₀ - z₁) / κ` with `κ = 2⁻¹` is `2 (z₀ - z₁)`. -/
theorem diff_eq [Fact q.Prime] (z0 z1 : ZMod q) :
    (z0 - z1) / (2 : ZMod q)⁻¹ = 2 * (z0 - z1) := by
  rw [div_inv_eq_mul, mul_comm]

/-- The paper's `κ = (q + 1) / 2` is `2⁻¹` modulo an odd prime `q`. -/
theorem half_eq [Fact q.Prime] (hq : q ≠ 2) : (((q + 1) / 2 : ℕ) : ZMod q) = (2 : ZMod q)⁻¹ := by
  have hodd : q % 2 = 1 := by
    rcases (Fact.out : q.Prime).eq_two_or_odd with h | h
    · exact absurd h hq
    · exact h
  have h2 := two_ne_zero_zmod hq
  have hnat : 2 * ((q + 1) / 2) = q + 1 := by omega
  have hcast : (2 : ZMod q) * (((q + 1) / 2 : ℕ) : ZMod q) = 1 := by
    have := congrArg (fun n : ℕ => (n : ZMod q)) hnat
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, ZMod.natCast_self,
      zero_add] at this
    exact this
  exact eq_inv_of_mul_eq_one_right hcast

/-- The map `(z₀, z₁) ↦ 2 (z₀ - z₁)` is `q`-to-one: a set `S` of differences corresponds to
`|S| · q` digest pairs. Hence a uniform digest pair gives a uniform difference. -/
theorem card_pairs_diff_mem [Fact q.Prime] (hq : q ≠ 2) (S : Finset (ZMod q)) :
    (univ.filter fun z : ZMod q × ZMod q => 2 * (z.1 - z.2) ∈ S).card = S.card * q := by
  have h2 := two_ne_zero_zmod hq
  have hcard : (S ×ˢ (univ : Finset (ZMod q))).card = S.card * q := by
    rw [card_product, card_univ, ZMod.card]
  rw [← hcard]
  refine card_nbij' (fun z => (2 * (z.1 - z.2), z.2)) (fun w => (2⁻¹ * w.1 + w.2, w.2)) ?_ ?_ ?_ ?_
  · intro z hz
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hz
    simp [hz]
  · intro w hw
    simp only [coe_product, coe_univ, Set.mem_prod, mem_coe, Set.mem_univ, and_true] at hw
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, add_sub_cancel_right]
    rwa [mul_inv_cancel_left₀ h2]
  · intro z _
    ext
    · simp only; rw [inv_mul_cancel_left₀ h2]; ring
    · rfl
  · intro w _
    ext
    · simp only [add_sub_cancel_right]; rw [mul_inv_cancel_left₀ h2]
    · rfl

/-- Probability form: a uniform digest pair satisfies the one-position predicate for a fixed `s`
with probability at most `p = 4L / q`. -/
theorem card_pairs_distPred_le [Fact q.Prime] (hq : q ≠ 2) (L : ℕ) (s : ZMod q) :
    (univ.filter fun z : ZMod q × ZMod q => 2 * (z.1 - z.2) ∈ accSet q L s).card ≤ 4 * L * q := by
  rw [card_pairs_diff_mem hq]
  exact Nat.mul_le_mul_right q (card_accSet_le q L s)

/-! ### `N` separated scalars: `α = p` and `θ = N p` -/

/-- Section 5.2.1 with `N` committed scalars whose `2N` sets `W_L ± s_j` are pairwise disjoint:
exactly `N · 4L` of the `q` differences are accepted by some scalar, so `θ = N p`,
while a fixed scalar accepts `4L`, so `α = p`. -/
theorem card_biUnion_accSet [NeZero q] {L N : ℕ} (hL : 2 * L < q) (s : Fin N → ZMod q)
    (hself : ∀ j, Disjoint ((window q L).image (fun w => w - s j))
      ((window q L).image (fun w => w + s j)))
    (hpair : ∀ i j, i ≠ j → Disjoint (accSet q L (s i)) (accSet q L (s j))) :
    ((univ : Finset (Fin N)).biUnion fun j => accSet q L (s j)).card = N * (4 * L) := by
  rw [card_biUnion (fun i _ j _ hij => hpair i j hij)]
  simp only [card_accSet hL _ (hself _), sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

/-- The signer's one-position success count: `∃ j, P(d, s_j)` holds for exactly `N · 4L` values
of `d`. -/
theorem card_exists_distPred [NeZero q] {L N : ℕ} (hL : 2 * L < q) (s : Fin N → ZMod q)
    (hself : ∀ j, Disjoint ((window q L).image (fun w => w - s j))
      ((window q L).image (fun w => w + s j)))
    (hpair : ∀ i j, i ≠ j → Disjoint (accSet q L (s i)) (accSet q L (s j))) :
    ((univ : Finset (ZMod q)).filter fun d =>
      d ∈ (univ : Finset (Fin N)).biUnion fun j => accSet q L (s j)).card = N * (4 * L) := by
  rw [filter_mem_eq_inter, univ_inter, card_biUnion_accSet hL s hself hpair]

theorem mem_biUnion_accSet_iff [NeZero q] {L N : ℕ} (hL : 2 * L < q) (s : Fin N → ZMod q)
    (d : ZMod q) :
    (d ∈ (univ : Finset (Fin N)).biUnion fun j => accSet q L (s j)) ↔ ∃ j, DistPred L d (s j) := by
  simp only [mem_biUnion, mem_univ, true_and, distPred_iff_mem_accSet hL]

end PQSB
