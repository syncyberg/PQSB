/-
Practical Quantum Safe Bitcoin: Lean 4 formalization.

Section 5.2.1: "The displayed parameters satisfy the sufficient packing condition
`4N(L + 1) < q`." Under this condition there are `N` nonzero scalars whose `2N` sets
`W_L ± s_j` are pairwise disjoint, so the exact counts of Sections 5.2.1 and 5.2.2 apply.
-/
module

public import PQSB.Counting

@[expose] public section

namespace PQSB

open Finset

variable {q : ℕ} [NeZero q] {N L : ℕ}

/-- The scalars `s_j = (2j + 1)(L + 1)`: the windows `W_L + s_j` occupy consecutive blocks of
length `2(L + 1)`, and the windows `W_L - s_j` occupy their negatives. -/
def sepScalar (q L j : ℕ) : ZMod q := (((2 * j + 1) * (L + 1) : ℕ) : ZMod q)

omit [NeZero q] in
theorem val_mem_block {j : ℕ} (hj : j < N) (h : 4 * (N * (L + 1)) < q) {x : ZMod q}
    (hx : x ∈ (window q L).image (fun w => w + sepScalar q L j)) :
    2 * (j * (L + 1)) < x.val ∧ x.val < 2 * (j * (L + 1)) + 2 * (L + 1) := by
  have hjN : j * (L + 1) + (L + 1) ≤ N * (L + 1) := by
    have := Nat.mul_le_mul_right (L + 1) (Nat.succ_le_of_lt hj)
    rwa [Nat.succ_mul] at this
  rw [mem_image] at hx
  obtain ⟨w, hw, rfl⟩ := hx
  rw [mem_window] at hw
  obtain ⟨i, hi1, hiL, hw | hw⟩ := hw
  · subst hw
    have e : ((i : ℕ) : ZMod q) + sepScalar q L j
        = ((i + (2 * (j * (L + 1)) + (L + 1)) : ℕ) : ZMod q) := by
      unfold sepScalar; push_cast; ring
    rw [e, ZMod.val_cast_of_lt (by omega)]
    omega
  · subst hw
    have e : -((i : ℕ) : ZMod q) + sepScalar q L j
        = (((2 * (j * (L + 1)) + (L + 1)) - i : ℕ) : ZMod q) := by
      unfold sepScalar
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [e, ZMod.val_cast_of_lt (by omega)]
    omega

omit [NeZero q] in
theorem neg_mem_plus {s x : ZMod q} (hx : x ∈ (window q L).image (fun w => w - s)) :
    -x ∈ (window q L).image (fun w => w + s) := by
  rw [mem_image] at hx ⊢
  obtain ⟨w, hw, rfl⟩ := hx
  exact ⟨-w, neg_mem_window hw, by ring⟩

omit [NeZero q] in
theorem disjoint_plus_plus {i j : ℕ} (hi : i < N) (hj : j < N) (hij : i ≠ j)
    (h : 4 * (N * (L + 1)) < q) :
    Disjoint ((window q L).image (fun w => w + sepScalar q L i))
      ((window q L).image (fun w => w + sepScalar q L j)) := by
  rw [disjoint_left]
  intro x hxi hxj
  have b1 := val_mem_block hi h hxi
  have b2 := val_mem_block hj h hxj
  rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
  · have := Nat.mul_le_mul_right (L + 1) (Nat.succ_le_of_lt hlt)
    rw [Nat.succ_mul] at this
    omega
  · have := Nat.mul_le_mul_right (L + 1) (Nat.succ_le_of_lt hlt)
    rw [Nat.succ_mul] at this
    omega

omit [NeZero q] in
theorem disjoint_minus_minus {i j : ℕ} (hi : i < N) (hj : j < N) (hij : i ≠ j)
    (h : 4 * (N * (L + 1)) < q) :
    Disjoint ((window q L).image (fun w => w - sepScalar q L i))
      ((window q L).image (fun w => w - sepScalar q L j)) := by
  rw [disjoint_left]
  intro x hxi hxj
  exact disjoint_left.mp (disjoint_plus_plus hi hj hij h) (neg_mem_plus hxi) (neg_mem_plus hxj)

theorem disjoint_minus_plus {i j : ℕ} (hi : i < N) (hj : j < N) (h : 4 * (N * (L + 1)) < q) :
    Disjoint ((window q L).image (fun w => w - sepScalar q L i))
      ((window q L).image (fun w => w + sepScalar q L j)) := by
  rw [disjoint_left]
  intro x hxi hxj
  have b1 := val_mem_block hi h (neg_mem_plus hxi)
  have b2 := val_mem_block hj h hxj
  have hiN : i * (L + 1) + (L + 1) ≤ N * (L + 1) := by
    have := Nat.mul_le_mul_right (L + 1) (Nat.succ_le_of_lt hi)
    rwa [Nat.succ_mul] at this
  have hjN : j * (L + 1) + (L + 1) ≤ N * (L + 1) := by
    have := Nat.mul_le_mul_right (L + 1) (Nat.succ_le_of_lt hj)
    rwa [Nat.succ_mul] at this
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0, ZMod.val_zero] at b2
    omega
  have hneg : (-x).val = q - x.val := by rw [ZMod.neg_val, ite_eq_right hx0]
  have hlt := ZMod.val_lt x
  omega

/-- **The packing condition is sufficient.** If `4N(L + 1) < q`, there are `N` nonzero scalars
whose `2N` sets `W_L ± s_j` are pairwise disjoint. -/
theorem exists_separated (h : 4 * N * (L + 1) < q) :
    ∃ s : Fin N → ZMod q, (∀ j, s j ≠ 0)
      ∧ (∀ j, Disjoint ((window q L).image (fun w => w - s j))
            ((window q L).image (fun w => w + s j)))
      ∧ (∀ i j, i ≠ j → Disjoint (accSet q L (s i)) (accSet q L (s j))) := by
  have h' : 4 * (N * (L + 1)) < q := by rw [← mul_assoc]; exact h
  refine ⟨fun j => sepScalar q L j, ?_, ?_, ?_⟩
  · intro j h0
    have h0' : sepScalar q L (j : ℕ) = (0 : ZMod q) := h0
    have hjN : (j : ℕ) * (L + 1) + (L + 1) ≤ N * (L + 1) := by
      have := Nat.mul_le_mul_right (L + 1) (Nat.succ_le_of_lt j.2)
      rwa [Nat.succ_mul] at this
    have hval : (sepScalar q L j : ZMod q).val = (2 * (j : ℕ) + 1) * (L + 1) := by
      unfold sepScalar
      apply ZMod.val_cast_of_lt
      have e : (2 * (j : ℕ) + 1) * (L + 1) = 2 * ((j : ℕ) * (L + 1)) + (L + 1) := by ring
      omega
    rw [h0', ZMod.val_zero] at hval
    have : 0 < (2 * (j : ℕ) + 1) * (L + 1) := by positivity
    omega
  · intro j
    exact disjoint_minus_plus j.2 j.2 h'
  · intro i j hij
    have hne : (i : ℕ) ≠ j := fun e => hij (Fin.ext e)
    unfold accSet
    rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
    exact ⟨⟨disjoint_minus_minus i.2 j.2 hne h', disjoint_minus_plus i.2 j.2 h'⟩,
      ⟨(disjoint_minus_plus j.2 i.2 h').symm, disjoint_plus_plus i.2 j.2 hne h'⟩⟩

/-- **Sections 5.2.1 and 5.2.2 under the packing condition.** If `4N(L + 1) < q` with `N > 0`
and `L > 0`, there are scalars for which the boxed formulas hold exactly: for every choice `ι`
of `h` disclosed scalars, `θ = (N)_h p^h`, `α = h! p^h`, and `θ / α = C(N, h)`. -/
theorem theta_alpha_of_packing {h : ℕ} (hpack : 4 * N * (L + 1) < q) (hN : 0 < N)
    (hL0 : 0 < L) :
    ∃ s : Fin N → ZMod q, (∀ j, s j ≠ 0) ∧ ∀ ι : Fin h ↪ Fin N,
      let p : ℚ := 4 * L / q
      let θ : ℚ := (assignable (fun (_ : Fin h) (j : Fin N) => accSet q L (s j))).card / (q : ℚ) ^ h
      let α : ℚ := (assignable (fun (_ : Fin h) (j : Fin h) => accSet q L (s (ι j)))).card
        / (q : ℚ) ^ h
      θ = N.descFactorial h * p ^ h ∧ α = h.factorial * p ^ h ∧ θ / α = N.choose h := by
  obtain ⟨s, hs0, hself, hpair⟩ := exists_separated (q := q) (N := N) (L := L) hpack
  have hL : 2 * L < q := by
    have : 4 * (L + 1) ≤ 4 * N * (L + 1) := by
      calc 4 * (L + 1) = 4 * 1 * (L + 1) := by ring
        _ ≤ 4 * N * (L + 1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hN)
    omega
  exact ⟨s, hs0, fun ι => theta_alpha hL hL0 s ι hself hpair⟩

end PQSB
