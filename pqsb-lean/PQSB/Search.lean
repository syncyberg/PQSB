/-
Practical Quantum Safe Bitcoin: Lean 4 formalization.

The last term `(Q + 1) ∏ α_i` of Theorem 2 (One-time unforgeability in Script): the classical
random-oracle search argument, Step 3 of the proof in Appendix F.

"By assumption, such a label is satisfied by some variant with probability at most `∏ α_i`. At
most `Q` distinct message-nonce labels occur in the adversary's challenge queries. … The final
output contributes at most one further label. A union bound over these at most `Q + 1` labels
gives the last term."

This file proves that statement for an adaptive adversary. The model: `X` is the set of labels
`(M*, ρ*)` and `Y` is the set of challenges a label can receive. The oracle is a uniform function
`H : X → Y`. A query to a label returns that label's whole challenge, which only helps the
adversary compared with component-wise queries. A label `x` is accepting when `H x ∈ T x`, where
`|T x| ≤ a` for every `x`. A strategy makes adaptive queries and then outputs a label. The
probability that any queried label or the output label is accepting is at most
`(Q + 1) · a / |Y|`.

The signing phase and the other two terms of Theorem 2 are not modelled here: the nonce term
`ε_ρ` (Step 1, fresh labels) and the base-signature term `ε_H` (Step 2, a new base signature,
through the search simulator).
-/
module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace PQSB

/-- An adaptive query strategy: either output a label, or query a label and continue according
to the answer. -/
inductive Strategy (X Y : Type*) where
  | done (x : X) : Strategy X Y
  | query (x : X) (next : Y → Strategy X Y) : Strategy X Y

namespace Strategy

open Finset

variable {X Y : Type*}

/-- The largest number of queries the strategy can make. -/
def depth [Fintype Y] : Strategy X Y → ℕ
  | done _ => 0
  | query _ next => 1 + Finset.univ.sup fun y => (next y).depth

/-- The label the strategy outputs when run against the oracle `H`. -/
def output (H : X → Y) : Strategy X Y → X
  | done x => x
  | query x next => output H (next (H x))

/-- Run against `H`, some queried label or the output label is accepting. -/
def hits (T : X → Finset Y) (H : X → Y) : Strategy X Y → Prop
  | done x => H x ∈ T x
  | query x next => H x ∈ T x ∨ hits T H (next (H x))

/-- If the output label is accepting, then some queried-or-output label is accepting. -/
theorem hits_of_output (T : X → Finset Y) (H : X → Y) :
    ∀ s : Strategy X Y, H (output H s) ∈ T (output H s) → hits T H s
  | done _, h => h
  | query x next, h => Or.inr (hits_of_output T H (next (H x)) h)

variable [DecidableEq X]

/-- As `hits`, but counting only labels outside the set `K` of labels whose answers are already
known. -/
def hitsNew (T : X → Finset Y) (H : X → Y) : Strategy X Y → Finset X → Prop
  | done x, K => x ∉ K ∧ H x ∈ T x
  | query x next, K => (x ∉ K ∧ H x ∈ T x) ∨ hitsNew T H (next (H x)) (insert x K)

theorem hits_imp (T : X → Finset Y) (H : X → Y) (s : Strategy X Y) :
    ∀ K : Finset X, hits T H s → hitsNew T H s K ∨ ∃ x ∈ K, H x ∈ T x := by
  induction s with
  | done x =>
    intro K h
    by_cases hx : x ∈ K
    · exact Or.inr ⟨x, hx, h⟩
    · exact Or.inl ⟨hx, h⟩
  | query x next ih =>
    intro K h
    have hcase : H x ∈ T x → hitsNew T H (query x next) K ∨ ∃ x ∈ K, H x ∈ T x := by
      intro h1
      by_cases hx : x ∈ K
      · exact Or.inr ⟨x, hx, h1⟩
      · exact Or.inl (Or.inl ⟨hx, h1⟩)
    rcases h with h1 | h2
    · exact hcase h1
    · rcases ih (H x) (insert x K) h2 with h3 | ⟨x', hx', hT⟩
      · exact Or.inl (Or.inr h3)
      · rcases mem_insert.mp hx' with rfl | hx'K
        · exact hcase hT
        · exact Or.inr ⟨x', hx'K, hT⟩

variable [Fintype X] [Fintype Y] [DecidableEq Y]

/-- The oracles that agree with `g` on the known labels `K`. -/
def consistent (K : Finset X) (g : X → Y) : Finset (X → Y) :=
  univ.filter fun H => ∀ x ∈ K, H x = g x

theorem consistent_empty (g : X → Y) : consistent (∅ : Finset X) g = univ := by
  ext H; simp [consistent]

/-- Learning the answer at a new label `x` restricts the consistent oracles to one fiber. -/
theorem consistent_insert {K : Finset X} {x : X} (hx : x ∉ K) (g : X → Y) (y : Y) :
    consistent (insert x K) (Function.update g x y) = (consistent K g).filter fun H => H x = y := by
  ext H
  simp only [consistent, mem_filter, mem_univ, true_and, forall_mem_insert, Function.update_self]
  constructor
  · rintro ⟨hxy, hK⟩
    refine ⟨fun x' hx' => ?_, hxy⟩
    have hne : x' ≠ x := fun h => hx (h ▸ hx')
    rw [hK x' hx', Function.update_of_ne hne]
  · rintro ⟨hK, hxy⟩
    refine ⟨hxy, fun x' hx' => ?_⟩
    have hne : x' ≠ x := fun h => hx (h ▸ hx')
    rw [hK x' hx', Function.update_of_ne hne]

/-- The answer at an unknown label is uniform: all fibers have the same size. -/
theorem card_fiber_eq {K : Finset X} {x : X} (hx : x ∉ K) (g : X → Y) (y y' : Y) :
    ((consistent K g).filter fun H => H x = y).card
      = ((consistent K g).filter fun H => H x = y').card := by
  have key : ∀ (y y' : Y) (H : X → Y), H ∈ (consistent K g).filter (fun H => H x = y) →
      Function.update H x y' ∈ (consistent K g).filter (fun H => H x = y') := by
    intro y y' H hH
    simp only [consistent, mem_filter, mem_univ, true_and] at hH ⊢
    refine ⟨fun x' hx' => ?_, Function.update_self x y' H⟩
    have hne : x' ≠ x := fun h => hx (h ▸ hx')
    rw [Function.update_of_ne hne]
    exact hH.1 x' hx'
  have inv : ∀ (y y' : Y) (H : X → Y), H ∈ (consistent K g).filter (fun H => H x = y) →
      Function.update (Function.update H x y') x y = H := by
    intro y y' H hH
    rw [mem_filter] at hH
    rw [Function.update_idem, ← hH.2, Function.update_eq_self]
  exact card_nbij' (fun H => Function.update H x y') (fun H => Function.update H x y)
    (fun H hH => key y y' H hH) (fun H hH => key y' y H hH)
    (fun H hH => inv y y' H hH) (fun H hH => inv y' y H hH)

/-- Each fiber is a `1 / |Y|` fraction of the consistent oracles. -/
theorem card_consistent_insert {K : Finset X} {x : X} (hx : x ∉ K) (g : X → Y) (y : Y) :
    (consistent (insert x K) (Function.update g x y)).card * Fintype.card Y
      = (consistent K g).card := by
  rw [consistent_insert hx]
  have h := card_eq_sum_card_fiberwise (f := fun H : X → Y => H x) (s := consistent K g)
    (t := (univ : Finset Y)) (fun _ _ => mem_coe.mpr (mem_univ _))
  rw [h, sum_congr rfl (fun y' _ => card_fiber_eq hx g y' y), sum_const, card_univ, smul_eq_mul,
    mul_comm]

/-- The total over all answers at an unknown label. -/
theorem sum_card_consistent_insert {K : Finset X} {x : X} (hx : x ∉ K) (g : X → Y) :
    ∑ y : Y, (consistent (insert x K) (Function.update g x y)).card = (consistent K g).card := by
  have h := card_eq_sum_card_fiberwise (f := fun H : X → Y => H x) (s := consistent K g)
    (t := (univ : Finset Y)) (fun _ _ => mem_coe.mpr (mem_univ _))
  rw [h]
  exact sum_congr rfl fun y _ => by rw [consistent_insert hx]

open scoped Classical in
/-- The inductive bound: conditioned on any known answers, the probability that a new label is
accepting is at most `(depth + 1) · a / |Y|`. -/
theorem card_hitsNew_le (T : X → Finset Y) (a : ℕ) (hT : ∀ x, (T x).card ≤ a)
    (s : Strategy X Y) : ∀ (K : Finset X) (g : X → Y),
    ((consistent K g).filter fun H => hitsNew T H s K).card * Fintype.card Y
      ≤ (s.depth + 1) * a * (consistent K g).card := by
  induction s with
  | done x =>
    intro K g
    by_cases hx : x ∈ K
    · have hempty : ((consistent K g).filter fun H => hitsNew T H (done x) K) = ∅ :=
        filter_false_of_mem fun H _ h => h.1 hx
      rw [hempty]; simp
    · have hsub : ((consistent K g).filter fun H => hitsNew T H (done x) K)
          ⊆ (T x).biUnion fun y => (consistent K g).filter fun H => H x = y := by
        intro H hH
        rw [mem_filter] at hH
        rw [mem_biUnion]
        exact ⟨H x, hH.2.2, mem_filter.mpr ⟨hH.1, rfl⟩⟩
      calc ((consistent K g).filter fun H => hitsNew T H (done x) K).card * Fintype.card Y
          ≤ (∑ y ∈ T x, ((consistent K g).filter fun H => H x = y).card) * Fintype.card Y :=
            Nat.mul_le_mul_right _ ((card_le_card hsub).trans card_biUnion_le)
        _ = ∑ y ∈ T x, (consistent K g).card := by
            rw [sum_mul]
            exact sum_congr rfl fun y _ => by
              rw [← consistent_insert hx, card_consistent_insert hx]
        _ = (T x).card * (consistent K g).card := by rw [sum_const, smul_eq_mul]
        _ ≤ a * (consistent K g).card := Nat.mul_le_mul_right _ (hT x)
        _ = ((done x : Strategy X Y).depth + 1) * a * (consistent K g).card := by simp [depth]
  | query x next ih =>
    intro K g
    have hdepth : ∀ y, (next y).depth + 1 ≤ (query x next).depth := by
      intro y
      have : (next y).depth ≤ Finset.univ.sup fun y => (next y).depth :=
        Finset.le_sup (f := fun y => (next y).depth) (mem_univ y)
      simp only [depth]; omega
    by_cases hx : x ∈ K
    · -- the answer at `x` is already known: nothing new is learned
      have hfilter : ((consistent K g).filter fun H => hitsNew T H (query x next) K)
          = (consistent K g).filter fun H => hitsNew T H (next (g x)) K := by
        apply filter_congr
        intro H hH
        have hHx : H x = g x := by
          simp only [consistent, mem_filter, mem_univ, true_and] at hH
          exact hH x hx
        simp only [hitsNew, hx, not_true_eq_false, false_and, false_or, insert_eq_of_mem, hHx]
      rw [hfilter]
      calc _ ≤ ((next (g x)).depth + 1) * a * (consistent K g).card := ih (g x) K g
        _ ≤ ((query x next).depth + 1) * a * (consistent K g).card := by
            apply Nat.mul_le_mul_right
            apply Nat.mul_le_mul_right
            have := hdepth (g x); omega
    · -- a fresh label: split on its answer `y`
      have hsub : ((consistent K g).filter fun H => hitsNew T H (query x next) K)
          ⊆ (univ : Finset Y).biUnion fun y =>
              ((consistent (insert x K) (Function.update g x y)).filter fun _ => y ∈ T x)
              ∪ ((consistent (insert x K) (Function.update g x y)).filter
                  fun H => hitsNew T H (next y) (insert x K)) := by
        intro H hH
        rw [mem_filter] at hH
        rw [mem_biUnion]
        refine ⟨H x, mem_univ _, ?_⟩
        have hmem : H ∈ consistent (insert x K) (Function.update g x (H x)) := by
          rw [consistent_insert hx]; exact mem_filter.mpr ⟨hH.1, rfl⟩
        rw [mem_union, mem_filter, mem_filter]
        rcases hH.2 with h1 | h2
        · exact Or.inl ⟨hmem, h1.2⟩
        · exact Or.inr ⟨hmem, h2⟩
      have hterm : ∀ y : Y,
          (((consistent (insert x K) (Function.update g x y)).filter fun _ => y ∈ T x)
            ∪ ((consistent (insert x K) (Function.update g x y)).filter
                fun H => hitsNew T H (next y) (insert x K))).card * Fintype.card Y
          ≤ (if y ∈ T x then (consistent K g).card else 0)
            + (query x next).depth * a * (consistent (insert x K) (Function.update g x y)).card := by
        intro y
        have h1 : ((consistent (insert x K) (Function.update g x y)).filter fun _ => y ∈ T x).card
            * Fintype.card Y = if y ∈ T x then (consistent K g).card else 0 := by
          rw [filter_const]
          split_ifs
          · exact card_consistent_insert hx g y
          · simp
        have h2 : ((consistent (insert x K) (Function.update g x y)).filter
              fun H => hitsNew T H (next y) (insert x K)).card * Fintype.card Y
            ≤ (query x next).depth * a
              * (consistent (insert x K) (Function.update g x y)).card := by
          calc _ ≤ ((next y).depth + 1) * a
                * (consistent (insert x K) (Function.update g x y)).card :=
                ih y (insert x K) (Function.update g x y)
            _ ≤ _ := by
                apply Nat.mul_le_mul_right
                exact Nat.mul_le_mul_right _ (hdepth y)
        calc _ ≤ (((consistent (insert x K) (Function.update g x y)).filter fun _ => y ∈ T x).card
                + ((consistent (insert x K) (Function.update g x y)).filter
                    fun H => hitsNew T H (next y) (insert x K)).card) * Fintype.card Y :=
              Nat.mul_le_mul_right _ (card_union_le _ _)
          _ = _ + _ := by rw [add_mul]
          _ ≤ _ := by rw [h1]; exact Nat.add_le_add_left h2 _
      calc ((consistent K g).filter fun H => hitsNew T H (query x next) K).card * Fintype.card Y
          ≤ (∑ y : Y,
              (((consistent (insert x K) (Function.update g x y)).filter fun _ => y ∈ T x)
              ∪ ((consistent (insert x K) (Function.update g x y)).filter
                  fun H => hitsNew T H (next y) (insert x K))).card) * Fintype.card Y :=
            Nat.mul_le_mul_right _ ((card_le_card hsub).trans card_biUnion_le)
        _ = ∑ y : Y,
              (((consistent (insert x K) (Function.update g x y)).filter fun _ => y ∈ T x)
              ∪ ((consistent (insert x K) (Function.update g x y)).filter
                  fun H => hitsNew T H (next y) (insert x K))).card * Fintype.card Y := sum_mul _ _ _
        _ ≤ ∑ y : Y, ((if y ∈ T x then (consistent K g).card else 0)
              + (query x next).depth * a
                * (consistent (insert x K) (Function.update g x y)).card) :=
            sum_le_sum fun y _ => hterm y
        _ = (T x).card * (consistent K g).card
              + (query x next).depth * a * (consistent K g).card := by
            rw [sum_add_distrib, ← mul_sum, sum_card_consistent_insert hx, sum_ite_mem, univ_inter,
              sum_const, smul_eq_mul]
        _ ≤ a * (consistent K g).card + (query x next).depth * a * (consistent K g).card :=
            Nat.add_le_add_right (Nat.mul_le_mul_right _ (hT x)) _
        _ = ((query x next).depth + 1) * a * (consistent K g).card := by ring

open scoped Classical in
/-- **The random-oracle search bound, counting form.** Among all oracles `H : X → Y`, those for
which some queried label or the output label is accepting number at most
`(Q + 1) · a · |Y|^|X| / |Y|`, where `Q` bounds the number of queries. -/
theorem search_bound_card (T : X → Finset Y) (a : ℕ) (hT : ∀ x, (T x).card ≤ a)
    (s : Strategy X Y) :
    (univ.filter fun H : X → Y => hits T H s).card * Fintype.card Y
      ≤ (s.depth + 1) * a * Fintype.card (X → Y) := by
  by_cases hne : Nonempty (X → Y)
  · obtain ⟨g⟩ := hne
    have h := card_hitsNew_le T a hT s ∅ g
    rw [consistent_empty, card_univ] at h
    refine le_trans (Nat.mul_le_mul_right _ (card_le_card ?_)) h
    intro H hH
    rw [mem_filter] at hH ⊢
    refine ⟨hH.1, ?_⟩
    rcases hits_imp T H s ∅ hH.2 with h1 | ⟨x, hx, _⟩
    · exact h1
    · exact absurd hx (notMem_empty x)
  · have hempty : (univ.filter fun H : X → Y => hits T H s) = ∅ := by
      apply filter_false_of_mem
      intro H _
      exact absurd ⟨H⟩ hne
    rw [hempty]; simp

open scoped Classical in
/-- **The random-oracle search bound (Theorem 2, last term; Appendix F, Step 3).** For a uniform
oracle and an adaptive strategy making at most `Q` queries, the probability that some queried
label or the output label is accepting is at most `(Q + 1) · α`, where `α = a / |Y|` bounds the
acceptance probability of each single label. -/
theorem search_bound (T : X → Finset Y) (a : ℕ) (hT : ∀ x, (T x).card ≤ a)
    (s : Strategy X Y) (Q : ℕ) (hQ : s.depth ≤ Q) [Nonempty Y] :
    ((univ.filter fun H : X → Y => hits T H s).card : ℚ) / Fintype.card (X → Y)
      ≤ (Q + 1) * ((a : ℚ) / Fintype.card Y) := by
  have hY : (0 : ℚ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  have hXY : (0 : ℚ) < Fintype.card (X → Y) := by exact_mod_cast Fintype.card_pos
  have h := search_bound_card T a hT s
  have hcast : ((univ.filter fun H : X → Y => hits T H s).card : ℚ) * Fintype.card Y
      ≤ ((s.depth : ℚ) + 1) * a * Fintype.card (X → Y) := by exact_mod_cast h
  have hQ' : ((s.depth : ℚ) + 1) ≤ (Q : ℚ) + 1 := by exact_mod_cast Nat.succ_le_succ hQ
  rw [div_le_iff₀ hXY]
  have h3 : ((univ.filter fun H : X → Y => hits T H s).card : ℚ)
      ≤ ((s.depth : ℚ) + 1) * a * Fintype.card (X → Y) / Fintype.card Y := by
    rw [le_div_iff₀ hY]; exact hcast
  have h4 : ((s.depth : ℚ) + 1) * a * Fintype.card (X → Y) / Fintype.card Y
      ≤ ((Q : ℚ) + 1) * a * Fintype.card (X → Y) / Fintype.card Y := by
    have ha : (0 : ℚ) ≤ a := Nat.cast_nonneg a
    gcongr
  calc _ ≤ _ := h3
    _ ≤ _ := h4
    _ = _ := by field_simp

open scoped Classical in
/-- In particular the output label is accepting with probability at most `(Q + 1) · α`: "the
extra `1` allows the adversary to output a final candidate without having queried its
challenge" (Appendix F). -/
theorem search_bound_output (T : X → Finset Y) (a : ℕ) (hT : ∀ x, (T x).card ≤ a)
    (s : Strategy X Y) (Q : ℕ) (hQ : s.depth ≤ Q) [Nonempty Y] :
    ((univ.filter fun H : X → Y => H (output H s) ∈ T (output H s)).card : ℚ)
        / Fintype.card (X → Y)
      ≤ (Q + 1) * ((a : ℚ) / Fintype.card Y) := by
  have hXY : (0 : ℚ) < Fintype.card (X → Y) := by exact_mod_cast Fintype.card_pos
  refine le_trans ?_ (search_bound T a hT s Q hQ)
  apply div_le_div_of_nonneg_right _ hXY.le
  have hsub : (univ.filter fun H : X → Y => H (output H s) ∈ T (output H s))
      ⊆ univ.filter fun H : X → Y => hits T H s := by
    intro H hH
    rw [mem_filter] at hH ⊢
    exact ⟨hH.1, hits_of_output T H s hH.2⟩
  exact_mod_cast card_le_card hsub

end Strategy

end PQSB
