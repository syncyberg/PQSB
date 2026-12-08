/-
Practical Quantum Safe Bitcoin: Lean 4 formalization.

The opening of Section 5 and Section 5.2.3: ECDSA verification in a prime-order group, and the
ECDSA relation for the distance predicate.

The curve group is modelled abstractly. It has prime order `q`, so it is a vector space `E` over
`ZMod q` (written additively, identity `0`). Nothing about discrete logarithms is assumed.
-/
module

public import PQSB.Distance
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace PQSB

open Finset

variable {q : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod q) E]

/-- `ECV(Q, y, (r, s))`: ECDSA verification at digest `y` under key `Q`, for a signature with
scalar components `(r, s)`. As in the opening of Section 5:
`Q ≠ 0`, `r, s ∈ F_q^×`, `U = s⁻¹ (y G + r Q) ≠ 0`, and `xcoord(U) = r`. -/
def ECV (G : E) (xc : E → ZMod q) (Q : E) (y r s : ZMod q) : Prop :=
  Q ≠ 0 ∧ r ≠ 0 ∧ s ≠ 0 ∧ s⁻¹ • (y • G + r • Q) ≠ 0 ∧ xc (s⁻¹ • (y • G + r • Q)) = r

/-- An accepted signature exhibits a verification point `U` with `y G + r Q = s U`. -/
theorem ECV.exists_point {G : E} {xc : E → ZMod q} {Q : E} {y r s : ZMod q}
    (h : ECV G xc Q y r s) : ∃ U : E, U ≠ 0 ∧ xc U = r ∧ y • G + r • Q = s • U := by
  obtain ⟨-, -, hs, hU, hx⟩ := h
  exact ⟨_, hU, hx, (smul_inv_smul₀ hs _).symm⟩

/-- Conversely, such a point makes verification accept. -/
theorem ECV.of_point {G : E} {xc : E → ZMod q} {Q U : E} {y r s : ZMod q}
    (hQ : Q ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0) (hU : U ≠ 0) (hx : xc U = r)
    (h : y • G + r • Q = s • U) : ECV G xc Q y r s := by
  have hU' : s⁻¹ • (y • G + r • Q) = U := by rw [h, inv_smul_smul₀ hs]
  exact ⟨hQ, hr, hs, by rw [hU']; exact hU, by rw [hU']; exact hx⟩

/-- Scalar multiplication of a nonzero point is injective in the scalar. -/
theorem smul_gen_injective {G : E} (hG : G ≠ 0) : Function.Injective (fun c : ZMod q => c • G) := by
  intro a b h
  by_contra hne
  have h0 : (a - b) • G = 0 := by
    rw [sub_smul]; exact sub_eq_zero.mpr h
  have h1 : (a - b)⁻¹ • (a - b) • G = G := inv_smul_smul₀ (sub_ne_zero.mpr hne) G
  rw [h0, smul_zero] at h1
  exact hG h1.symm

/-- The facts about the group and its x-coordinate map that the proofs use.

For secp256k1: `G` is the standard generator, `xc` is the x-coordinate reduced modulo `q`,
and `c = p_curve - q`. An x-coordinate `X < p_curve` has at most two points, and a residue `x`
modulo `q` comes from `X = x`, or also from `X = x + q` when `x < p_curve - q`. This gives
`card_fib` (Appendix A, second paragraph). -/
structure CurveData (q : ℕ) [Fact q.Prime] (E : Type*) [AddCommGroup E] [Module (ZMod q) E] where
  /-- the generator -/
  G : E
  G_ne_zero : G ≠ 0
  /-- first component: the x-coordinate reduced modulo `q` -/
  xc : E → ZMod q
  /-- opposite points have the same first component -/
  xc_neg : ∀ U : E, xc (-U) = xc U
  /-- the threshold `p_curve - q` -/
  c : ℕ
  /-- a finite set containing every nonzero point with first component `x` -/
  fib : ZMod q → Finset E
  mem_fib : ∀ U : E, U ≠ 0 → U ∈ fib (xc U)
  /-- at most two points share a first component, or four when `x < p_curve - q` -/
  card_fib : ∀ x : ZMod q, (fib x).card ≤ if x.val < c then 4 else 2

namespace CurveData

variable (C : CurveData q E)

/-- `R = κ G` with `κ = 2⁻¹ mod q`. -/
def R : E := (2⁻¹ : ZMod q) • C.G

/-- `r = xcoord(R)`. -/
def r : ZMod q := C.xc C.R

theorem R_ne_zero (hq : q ≠ 2) : C.R ≠ 0 := by
  intro h
  have h2 : (2 : ZMod q) • C.R = C.G := smul_inv_smul₀ (two_ne_zero_zmod hq) C.G
  rw [h, smul_zero] at h2
  exact C.G_ne_zero h2.symm

theorem R_ne_neg_R (hq : q ≠ 2) : C.R ≠ -C.R := by
  intro h
  have h2 : (2 : ZMod q) • C.R = (0 : ZMod q) • C.R := by
    rw [two_smul, zero_smul]; nth_rewrite 2 [h]; exact add_neg_cancel _
  exact two_ne_zero_zmod hq (smul_gen_injective (C.R_ne_zero hq) h2)

/-- Appendix A: "the only points with first component `r` are `R, -R`". This follows from
`r ≥ p_curve - q`, which bounds the number of such points by two. -/
theorem fiber_r (hq : q ≠ 2) (hr : C.c ≤ C.r.val) :
    ∀ U : E, U ≠ 0 → C.xc U = C.r → U = C.R ∨ U = -C.R := by
  intro U hU hx
  by_contra hcon
  rw [not_or] at hcon
  have hcard : (C.fib C.r).card ≤ 2 := by
    have := C.card_fib C.r
    rwa [ite_eq_right (by omega)] at this
  have h1 : C.R ∈ C.fib C.r := C.mem_fib C.R (C.R_ne_zero hq)
  have h2 : -C.R ∈ C.fib C.r := by
    have := C.mem_fib (-C.R) (neg_ne_zero.mpr (C.R_ne_zero hq))
    rwa [C.xc_neg] at this
  have h3 : U ∈ C.fib C.r := hx ▸ C.mem_fib U hU
  have : 2 < (C.fib C.r).card :=
    Finset.two_lt_card.mpr ⟨C.R, h1, -C.R, h2, U, h3, C.R_ne_neg_R hq, Ne.symm hcon.1, Ne.symm hcon.2⟩
  omega

/-- The scalar `c` with `c G = P`, when there is one. Only its defining property
`coord (c • G) = c` is used. -/
noncomputable def coord (P : E) : ZMod q :=
  Function.invFun (fun c : ZMod q => c • C.G) P

theorem coord_smul (c : ZMod q) : C.coord (c • C.G) = c :=
  Function.leftInverse_invFun (smul_gen_injective C.G_ne_zero) c

end CurveData

variable (C : CurveData q E)

/-- The two ECDSA checks of an opening `Σ = (r, s)` fix the key up to a sign:
`z G + r A = e s R` with `e ∈ {1, -1}`. -/
theorem opening_eq (hfr : ∀ U : E, U ≠ 0 → C.xc U = C.r → U = C.R ∨ U = -C.R)
    {A : E} {z s : ZMod q} (h : ECV C.G C.xc A z C.r s) :
    ∃ e : ZMod q, (e = 1 ∨ e = -1) ∧ z • C.G + C.r • A = (e * s) • C.R := by
  obtain ⟨U, hU, hxU, hEq⟩ := h.exists_point
  rcases hfr U hU hxU with rfl | rfl
  · exact ⟨1, Or.inl rfl, by rw [hEq, one_mul]⟩
  · exact ⟨-1, Or.inr rfl, by rw [hEq, smul_neg, neg_one_mul, neg_smul]⟩

/-- Section 5.2.3, "Subtracting cancels the public key": from
`z₁ G + r A = e s R` and `z₀ G + r A = a u R` we get `d + e s = a u`,
where `d = (z₀ - z₁) / κ = 2 (z₀ - z₁)`. -/
theorem fixed_r_relation (hq : q ≠ 2) {A : E} {z0 z1 s e u a : ZMod q}
    (h1 : z1 • C.G + C.r • A = (e * s) • C.R) (h4 : z0 • C.G + C.r • A = (a * u) • C.R) :
    2 * (z0 - z1) + e * s = a * u := by
  have h2 := two_ne_zero_zmod hq
  have h : (z0 - z1) • C.G = ((a * u - e * s) * 2⁻¹) • C.G := by
    have hR : C.R = (2⁻¹ : ZMod q) • C.G := rfl
    rw [hR] at h1 h4
    linear_combination (norm := module) h4 - h1
  have h' : z0 - z1 = (a * u - e * s) * 2⁻¹ := smul_gen_injective C.G_ne_zero h
  have h'' : 2 * (z0 - z1) = a * u - e * s := by
    rw [h']
    calc 2 * ((a * u - e * s) * 2⁻¹) = (a * u - e * s) * (2 * 2⁻¹) := by ring
      _ = a * u - e * s := by rw [mul_inv_cancel₀ h2, mul_one]
  linear_combination h''

/-- From `d + e s = a u` with signs `e, a` and `1 ≤ u ≤ L`, the distance predicate holds. -/
theorem distPred_of_relation {L : ℕ} (hL : 2 * L < q) {d s e a : ZMod q} {u : ℕ}
    (he : e = 1 ∨ e = -1) (ha : a = 1 ∨ a = -1) (hu1 : 1 ≤ u) (huL : u ≤ L)
    (h : d + e * s = a * (u : ZMod q)) : DistPred L d s := by
  have : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  rw [distPred_iff_window hL]
  have hw : a * (u : ZMod q) ∈ window q L := by
    rw [mem_window]
    rcases ha with rfl | rfl
    · exact ⟨u, hu1, huL, Or.inl (one_mul _)⟩
    · exact ⟨u, hu1, huL, Or.inr (by ring)⟩
  rw [← h] at hw
  rcases he with rfl | rfl
  · right; rwa [one_mul] at hw
  · left
    have e1 : d + -1 * s = d - s := by ring
    rwa [e1] at hw

/-- **Section 5.2.3, "ECDSA acceptance implies the distance predicate".**
With `T = (r, u)` and `1 ≤ u ≤ L`, the two checks under the key `A`
(`Σ = (r, s)` at `z₁` and `T` at `z₀`) give `d + e s = a u` for signs `e, a`, and hence the
distance predicate for the same secret `s`. -/
theorem distPred_of_ECV_fixed_r (hq : q ≠ 2)
    (hfr : ∀ U : E, U ≠ 0 → C.xc U = C.r → U = C.R ∨ U = -C.R)
    {L : ℕ} (hL : 2 * L < q) {A : E} {z0 z1 s : ZMod q} {u : ℕ} (hu1 : 1 ≤ u) (huL : u ≤ L)
    (hSig : ECV C.G C.xc A z1 C.r s) (hT : ECV C.G C.xc A z0 C.r (u : ZMod q)) :
    (∃ e a : ZMod q, (e = 1 ∨ e = -1) ∧ (a = 1 ∨ a = -1) ∧
        2 * (z0 - z1) + e * s = a * (u : ZMod q)) ∧
      DistPred L (2 * (z0 - z1)) s := by
  obtain ⟨e, he, h1⟩ := opening_eq C hfr hSig
  obtain ⟨a, ha, h4⟩ := opening_eq C hfr hT
  have hrel := fixed_r_relation C hq h1 h4
  exact ⟨⟨e, a, he, ha, hrel⟩, distPred_of_relation hL he ha hu1 huL hrel⟩

/-- **Section 5.2.3, "Correctness for the signer".**
Suppose the distance predicate holds at a position with digest pair `(z₀, z₁)` and secret `s`.
Then there are a sign `e` and a short scalar `1 ≤ u ≤ L` such that the keys
`A = (e s R - z₁ G) / r` and `B = (-e s R - z₀ G) / r` and the signatures `Σ = (r, s)`,
`T = (r, u)` pass all four ECDSA checks, provided neither key is the identity. -/
theorem signer_correct (hq : q ≠ 2) (hr : C.r ≠ 0) {L : ℕ} (hL : 2 * L < q)
    {z0 z1 s : ZMod q} (hs : s ≠ 0) (h : DistPred L (2 * (z0 - z1)) s) :
    ∃ (e : ZMod q) (u : ℕ), (e = 1 ∨ e = -1) ∧ 1 ≤ u ∧ u ≤ L ∧
      ∀ A B : E, A = C.r⁻¹ • ((e * s) • C.R - z1 • C.G) → B = C.r⁻¹ • ((-(e * s)) • C.R - z0 • C.G) →
        A ≠ 0 → B ≠ 0 →
        ECV C.G C.xc A z1 C.r s ∧ ECV C.G C.xc B z0 C.r s ∧
        ECV C.G C.xc A z0 C.r (u : ZMod q) ∧ ECV C.G C.xc B z1 C.r (u : ZMod q) := by
  have : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  have h2 := two_ne_zero_zmod hq
  have hR0 := C.R_ne_zero hq
  have hnR0 : -C.R ≠ 0 := neg_ne_zero.mpr hR0
  have hxR : C.xc C.R = C.r := rfl
  have hxnR : C.xc (-C.R) = C.r := by rw [C.xc_neg]; rfl
  -- `(z₀ - z₁) G = d R` with `d = 2 (z₀ - z₁)`
  have hdR : ∀ z0 z1 : ZMod q, (z0 - z1) • C.G = (2 * (z0 - z1)) • C.R := by
    intro z0 z1
    have : C.R = (2⁻¹ : ZMod q) • C.G := rfl
    rw [this, smul_smul, mul_right_comm, mul_inv_cancel₀ h2, one_mul]
  -- choose the sign `e` and write `d + e s = a u` with `1 ≤ u ≤ L`
  obtain ⟨e, he, a, ha, u, hu1, huL, hrel⟩ :
      ∃ e : ZMod q, (e = 1 ∨ e = -1) ∧ ∃ a : ZMod q, (a = 1 ∨ a = -1) ∧ ∃ u : ℕ, 1 ≤ u ∧ u ≤ L ∧
        2 * (z0 - z1) + e * s = a * (u : ZMod q) := by
    rw [distPred_iff_window hL] at h
    rcases h with h | h
    · rw [mem_window] at h
      obtain ⟨i, h1, h2', hi⟩ := h
      refine ⟨-1, Or.inr rfl, ?_⟩
      rcases hi with hi | hi
      · exact ⟨1, Or.inl rfl, i, h1, h2', by linear_combination hi⟩
      · exact ⟨-1, Or.inr rfl, i, h1, h2', by linear_combination hi⟩
    · rw [mem_window] at h
      obtain ⟨i, h1, h2', hi⟩ := h
      refine ⟨1, Or.inl rfl, ?_⟩
      rcases hi with hi | hi
      · exact ⟨1, Or.inl rfl, i, h1, h2', by linear_combination hi⟩
      · exact ⟨-1, Or.inr rfl, i, h1, h2', by linear_combination hi⟩
  have huq : u < q := by omega
  have hu0 : (u : ZMod q) ≠ 0 := by
    intro h0
    have := ZMod.val_cast_of_lt huq
    rw [h0, ZMod.val_zero] at this
    omega
  refine ⟨e, u, he, hu1, huL, ?_⟩
  intro A B hA hB hA0 hB0
  -- the four verification equations
  have eA : C.r • A = (e * s) • C.R - z1 • C.G := by rw [hA, smul_inv_smul₀ hr]
  have eB : C.r • B = (-(e * s)) • C.R - z0 • C.G := by rw [hB, smul_inv_smul₀ hr]
  have hd := hdR z0 z1
  have v1 : z1 • C.G + C.r • A = s • (e • C.R) := by rw [eA]; module
  have v2 : z0 • C.G + C.r • B = s • ((-e) • C.R) := by rw [eB]; module
  have v3 : z0 • C.G + C.r • A = (u : ZMod q) • (a • C.R) := by
    have : z0 • C.G + C.r • A = (2 * (z0 - z1) + e * s) • C.R := by
      rw [eA, add_smul, ← hd]; module
    rw [this, hrel]; module
  have v4 : z1 • C.G + C.r • B = (u : ZMod q) • ((-a) • C.R) := by
    have : z1 • C.G + C.r • B = -((2 * (z0 - z1) + e * s) • C.R) := by
      rw [eB, add_smul, ← hd]; module
    rw [this, hrel]; module
  -- `± R` is a nonzero point with first component `r`
  have sign_pt : ∀ b : ZMod q, (b = 1 ∨ b = -1) → b • C.R ≠ 0 ∧ C.xc (b • C.R) = C.r := by
    rintro b (rfl | rfl)
    · rw [one_smul]; exact ⟨hR0, hxR⟩
    · rw [neg_one_smul]; exact ⟨hnR0, hxnR⟩
  have he' : (-e = 1 ∨ -e = -1) := by
    rcases he with rfl | rfl
    · right; rfl
    · left; exact neg_neg 1
  have ha' : (-a = 1 ∨ -a = -1) := by
    rcases ha with rfl | rfl
    · right; rfl
    · left; exact neg_neg 1
  exact ⟨ECV.of_point hA0 hr hs (sign_pt e he).1 (sign_pt e he).2 v1,
    ECV.of_point hB0 hr hs (sign_pt (-e) he').1 (sign_pt (-e) he').2 v2,
    ECV.of_point hA0 hr hu0 (sign_pt a ha).1 (sign_pt a ha).2 v3,
    ECV.of_point hB0 hr hu0 (sign_pt (-a) ha').1 (sign_pt (-a) ha').2 v4⟩

end PQSB
