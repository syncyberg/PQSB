/-
Practical Quantum Safe Bitcoin: Lean 4 formalization.

A toy model showing that the hypotheses on the curve group are consistent.

The results of this development are stated for any structure `CurveData q E`. This file exhibits
one for every odd prime `q`: the group `E = ZMod q` with generator `1` and "x-coordinate"
`U ↦ U²`, where opposite points share a first component and every first component has at most
two points. So the theorems are not vacuous. The model is not an elliptic curve; secp256k1
itself enters only through the hypotheses of `CurveData` and the numerical constants.
-/
module

public import PQSB.Lemma1

@[expose] public section

namespace PQSB

open Finset

variable (q : ℕ) [Fact q.Prime]

/-- The toy model: `E = ZMod q`, `G = 1`, first component `U ↦ U²`, threshold `c = 0`. -/
noncomputable def toyCurve : CurveData q (ZMod q) where
  G := 1
  G_ne_zero := one_ne_zero
  xc := fun U => U * U
  xc_neg := fun U => by ring
  c := 0
  fib := fun x => univ.filter fun U : ZMod q => U ≠ 0 ∧ U * U = x
  mem_fib := fun U hU => mem_filter.mpr ⟨mem_univ _, hU, rfl⟩
  card_fib := fun x => by
    rw [ite_eq_right (Nat.not_lt_zero _)]
    by_cases hne : (univ.filter fun U : ZMod q => U ≠ 0 ∧ U * U = x).Nonempty
    · obtain ⟨V, hV⟩ := hne
      rw [mem_filter] at hV
      have hsub : (univ.filter fun U : ZMod q => U ≠ 0 ∧ U * U = x) ⊆ {V, -V} := by
        intro U hU
        rw [mem_filter] at hU
        have h : U * U = V * V := by rw [hU.2.2, hV.2.2]
        rcases mul_self_eq_mul_self_iff.mp h with h1 | h1
        · rw [h1]; exact mem_insert_self _ _
        · rw [h1]; exact mem_insert_of_mem (mem_singleton_self _)
      exact (card_le_card hsub).trans card_le_two
    · rw [not_nonempty_iff_eq_empty] at hne
      rw [hne]; simp

/-- The hypotheses on the curve group are satisfiable for every prime `q`. -/
theorem curveData_nonempty : Nonempty (CurveData q (ZMod q)) := ⟨toyCurve q⟩

open scoped Classical in
/-- Lemma 1 instantiated in the toy model, for every odd prime `q`: all its hypotheses on the
group hold there, so the statement has content. -/
theorem lemma1_toy (hq : q ≠ 2) (D : ℕ) (s : ZMod q) (y0 y1 : Fin 256 → ZMod q) :
    ((univ.filter fun z : ZMod q × ZMod q =>
        RelaxedAccepts (toyCurve q) D s y0 y1 z.1 z.2).card : ℚ) / (q : ℚ) ^ 2
      ≤ pD (toyCurve q) D + DeltaD (toyCurve q) D :=
  lemma1' (toyCurve q) hq (Nat.zero_le _) (Nat.zero_le _) D s y0 y1

end PQSB
