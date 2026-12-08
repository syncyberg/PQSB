/-
Practical Quantum Safe Bitcoin: Lean 4 formalization.

Proposition 3 (`prop:sim`), "Search simulators for the distance predicate", of Section
"Simulating the search" (`sec:distance-sim`), stated as facts about finite distributions.

A search simulator (Definition 5, `def:sim`) has to output the outcome of a signing round, the
selection together with the challenges, without running the search. The search is
`Γ`-simulatable when, for every set of outcomes, the probability that the outcome of a
successful real round lies in it is at most `Γ` times the probability that the simulator's
output does. This file proves the two cases of the proposition.

* `SimOne`: one challenge per position. The acceptance sets `A ℓ j` of the scalars at a position
  are pairwise disjoint and equally large. The simulator draws a released assignment uniformly
  and then each challenge uniformly from the acceptance set of its scalar. Its output has
  exactly the distribution of the outcome of a successful round (`SimOne.realProb_eq_simProb`),
  so the search is `1`-simulatable.
* `SimSubset`: one position, `N` scalars, `m` subsets with independent challenges. The real slot
  keeps the first subset whose challenge some scalar accepts. The simulator draws the scalar
  uniformly and the place `t` with probability proportional to `(1 - x)^t`, where `x = a / |C|`
  is the probability that a fixed scalar accepts (the paper writes `a` for this probability; here
  `a` is the size of an acceptance set). On every outcome the real slot can produce,
  the conditional real probability is `Γ` times the simulator's
  (`SimSubset.realProb_singleton`), with `Γ = N (1 - (1 - x)^m) / (1 - (1 - N x)^m)`, hence at
  most `Γ` times on every set (`SimSubset.realProb_le`), and `1 ≤ Γ ≤ N`
  (`SimSubset.gammaLoss_bounds`).

Probabilities are counts, as elsewhere in this development. A challenge tuple is uniform, so the
probability of an event is the number of tuples in it divided by the number of all tuples, and a
probability conditioned on success is a quotient of two counts. A simulator is given by the
explicit rational weight of each outcome, written as the product of the weights of its draws.

Not covered: the last sentence of the proposition ("the factors of the slots multiply"), and
the efficiency of the simulators.
-/
module

public import PQSB.Counting
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace PQSB

open Finset

/-! ### Uniform draws -/

section UniformWeight

variable {α : Type*} [DecidableEq α]

/-- The probability of the value `c` under the uniform distribution on the finite set `S`:
`1 / |S|` if `c ∈ S`, and `0` otherwise. -/
def uniformWeight (S : Finset α) (c : α) : ℚ := if c ∈ S then 1 / S.card else 0

theorem uniformWeight_nonneg (S : Finset α) (c : α) : 0 ≤ uniformWeight S c := by
  unfold uniformWeight
  split_ifs <;> positivity

theorem uniformWeight_of_mem {S : Finset α} {c : α} (hc : c ∈ S) :
    uniformWeight S c = 1 / S.card := ite_eq_left hc

theorem uniformWeight_of_notMem {S : Finset α} {c : α} (hc : c ∉ S) :
    uniformWeight S c = 0 := ite_eq_right hc

/-- The uniform distribution on a nonempty set has total weight `1`. -/
theorem sum_uniformWeight [Fintype α] {S : Finset α} (hS : S.Nonempty) :
    ∑ c, uniformWeight S c = 1 := by
  have hne : (S.card : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
  simp only [uniformWeight]
  rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one_div_cancel hne]

end UniformWeight

/-! ### Case 1: one challenge per position -/

namespace SimOne

variable {C : Type*} [DecidableEq C] {h N : ℕ}

/-- The outcome of a round with one challenge per position: the released assignment `j` of
scalars to the `h` positions, and the challenge tuple `c`. -/
abbrev Outcome (C : Type*) (h N : ℕ) : Type _ := (Fin h → Fin N) × (Fin h → C)

/-- The real round on the challenge tuple `c`. `A ℓ j` is the acceptance set of scalar `j` at
position `ℓ`, and `Rel` is the set of assignments the signer releases (a public rule). The round
succeeds iff some `j ∈ Rel` has `c ℓ ∈ A ℓ (j ℓ)` at every position `ℓ`, and its outcome is then
`(j, c)`; otherwise it fails (`none`). When the acceptance sets at each position are pairwise
disjoint there is at most one such `j`, so the outcome does not depend on how the signer
searches (`search_eq_some_iff`).

In the paper `Rel` consists of injective assignments. Injectivity is not used below. -/
noncomputable def search (A : Fin h → Fin N → Finset C) (Rel : Finset (Fin h → Fin N))
    (c : Fin h → C) : Option (Outcome C h N) :=
  if hc : ∃ j ∈ Rel, ∀ ℓ, c ℓ ∈ A ℓ (j ℓ) then some (hc.choose, c) else none

variable [Fintype C]

/-- The outcomes `(j, c)` a real round can produce: `j` is a released assignment and each
challenge lies in the acceptance set of the scalar assigned to its position. -/
def outcomes (A : Fin h → Fin N → Finset C) (Rel : Finset (Fin h → Fin N)) :
    Finset (Outcome C h N) :=
  univ.filter fun p => p.1 ∈ Rel ∧ ∀ ℓ, p.2 ℓ ∈ A ℓ (p.1 ℓ)

/-- The successful challenge tuples: those accepted under some released assignment. -/
def successful (A : Fin h → Fin N → Finset C) (Rel : Finset (Fin h → Fin N)) :
    Finset (Fin h → C) :=
  univ.filter fun c => ∃ j ∈ Rel, ∀ ℓ, c ℓ ∈ A ℓ (j ℓ)

/-- The simulator's distribution. It draws `j` uniformly from `Rel` and then each `c ℓ`
uniformly from `A ℓ (j ℓ)`; `simWeight A Rel (j, c)` is the probability that it outputs
`(j, c)`. -/
def simWeight (A : Fin h → Fin N → Finset C) (Rel : Finset (Fin h → Fin N))
    (p : Outcome C h N) : ℚ :=
  uniformWeight Rel p.1 * ∏ ℓ, uniformWeight (A ℓ (p.1 ℓ)) (p.2 ℓ)

/-- The probability that the simulator's output lies in the set `E` of outcomes. -/
def simProb (A : Fin h → Fin N → Finset C) (Rel : Finset (Fin h → Fin N))
    (E : Finset (Outcome C h N)) : ℚ :=
  ∑ p ∈ E, simWeight A Rel p

/-- The probability that the outcome of a successful real round lies in the set `E`: draw a
successful challenge tuple uniformly and run the search. This is the number of successful tuples
whose outcome is in `E`, divided by the number of successful tuples. Since the challenge tuple
of a round is uniform, it is the probability of "outcome in `E`" conditioned on success. -/
noncomputable def realProb (A : Fin h → Fin N → Finset C) (Rel : Finset (Fin h → Fin N))
    (E : Finset (Outcome C h N)) : ℚ :=
  (((successful A Rel).filter fun c => ∃ p ∈ E, search A Rel c = some p).card : ℚ)
    / (successful A Rel).card

variable {A : Fin h → Fin N → Finset C} {Rel : Finset (Fin h → Fin N)} {a : Fin h → ℕ}

theorem mem_outcomes {p : Outcome C h N} :
    p ∈ outcomes A Rel ↔ p.1 ∈ Rel ∧ ∀ ℓ, p.2 ℓ ∈ A ℓ (p.1 ℓ) := by
  simp [outcomes]

theorem mem_successful {c : Fin h → C} :
    c ∈ successful A Rel ↔ ∃ j ∈ Rel, ∀ ℓ, c ℓ ∈ A ℓ (j ℓ) := by
  simp [successful]

/-- The round succeeds exactly on the successful tuples. -/
theorem search_isSome_iff {c : Fin h → C} :
    (search A Rel c).isSome ↔ c ∈ successful A Rel := by
  rw [mem_successful]
  unfold search
  split_ifs with hc <;> simp [hc]

theorem search_eq_none_iff {c : Fin h → C} :
    search A Rel c = none ↔ c ∉ successful A Rel := by
  rw [← search_isSome_iff, Option.not_isSome_iff_eq_none]

/-- **The search is determined by the challenges.** With disjoint acceptance sets at each
position, the round on `c` has outcome `p` iff `p` is a possible outcome whose challenge tuple
is `c`. -/
theorem search_eq_some_iff (hdisj : ∀ ℓ j j', j ≠ j' → Disjoint (A ℓ j) (A ℓ j'))
    {c : Fin h → C} {p : Outcome C h N} :
    search A Rel c = some p ↔ p ∈ outcomes A Rel ∧ p.2 = c := by
  unfold search
  split_ifs with hc
  · have hspec := hc.choose_spec
    constructor
    · intro heq
      cases Option.some.inj heq
      exact ⟨mem_outcomes.mpr hspec, rfl⟩
    · rintro ⟨hp, rfl⟩
      rw [mem_outcomes] at hp
      have hj : hc.choose = p.1 := funext fun ℓ => by
        by_contra hne
        exact disjoint_left.mp (hdisj ℓ _ _ hne) (hspec.2 ℓ) (hp.2 ℓ)
      rw [hj]
  · constructor
    · intro heq
      cases heq
    · rintro ⟨hp, rfl⟩
      exact absurd ⟨p.1, mem_outcomes.mp hp⟩ hc

/-- **Proposition 3, case 1, (i).** The map `(j, c) ↦ c` is a bijection from the possible
outcomes to the successful challenge tuples. Its inverse is the search, by
`search_eq_some_iff`. -/
theorem snd_bijOn (hdisj : ∀ ℓ j j', j ≠ j' → Disjoint (A ℓ j) (A ℓ j')) :
    Set.BijOn Prod.snd (outcomes A Rel : Set (Outcome C h N))
      (successful A Rel : Set (Fin h → C)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    rw [mem_coe] at hp ⊢
    exact mem_successful.mpr ⟨p.1, mem_outcomes.mp hp⟩
  · intro p hp p' hp' heq
    rw [mem_coe] at hp hp'
    have h1 : search A Rel p.2 = some p := (search_eq_some_iff hdisj).mpr ⟨hp, rfl⟩
    have h2 : search A Rel p.2 = some p' := (search_eq_some_iff hdisj).mpr ⟨hp', heq.symm⟩
    exact Option.some.inj (h1.symm.trans h2)
  · intro c hc
    rw [mem_coe, mem_successful] at hc
    obtain ⟨j, hj, hjc⟩ := hc
    exact ⟨(j, c), mem_coe.mpr (mem_outcomes.mpr ⟨hj, hjc⟩), rfl⟩

/-- The search inverts `(j, c) ↦ c` on the possible outcomes. -/
theorem search_snd (hdisj : ∀ ℓ j j', j ≠ j' → Disjoint (A ℓ j) (A ℓ j'))
    {p : Outcome C h N} (hp : p ∈ outcomes A Rel) : search A Rel p.2 = some p :=
  (search_eq_some_iff hdisj).mpr ⟨hp, rfl⟩

/-- **Proposition 3, case 1, (ii), per assignment.** Each released assignment `j` accounts for
exactly `∏ ℓ, a ℓ` challenge tuples: this many tuples have a round that succeeds with `j`. -/
theorem card_search_eq (hcard : ∀ ℓ j, (A ℓ j).card = a ℓ)
    (hdisj : ∀ ℓ j j', j ≠ j' → Disjoint (A ℓ j) (A ℓ j'))
    {j : Fin h → Fin N} (hj : j ∈ Rel) :
    (univ.filter fun c : Fin h → C => search A Rel c = some (j, c)).card = ∏ ℓ, a ℓ := by
  have hset : (univ.filter fun c : Fin h → C => search A Rel c = some (j, c))
      = Fintype.piFinset fun ℓ => A ℓ (j ℓ) := by
    ext c
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, search_eq_some_iff hdisj,
      mem_outcomes, hj, and_true]
  rw [hset, Fintype.card_piFinset]
  exact prod_congr rfl fun ℓ _ => hcard ℓ (j ℓ)

/-- **Proposition 3, case 1, (ii).** There are `|Rel| · ∏ ℓ, a ℓ` successful challenge
tuples. -/
theorem card_successful (hcard : ∀ ℓ j, (A ℓ j).card = a ℓ)
    (hdisj : ∀ ℓ j j', j ≠ j' → Disjoint (A ℓ j) (A ℓ j')) :
    (successful A Rel).card = Rel.card * ∏ ℓ, a ℓ := by
  have hset : successful A Rel = Rel.biUnion fun j => Fintype.piFinset fun ℓ => A ℓ (j ℓ) := by
    ext c
    simp only [mem_successful, mem_biUnion, Fintype.mem_piFinset]
  rw [hset, card_biUnion]
  · simp only [Fintype.card_piFinset, hcard, sum_const, smul_eq_mul]
  · intro j _ j' _ hne
    change Disjoint (Fintype.piFinset fun ℓ => A ℓ (j ℓ)) (Fintype.piFinset fun ℓ => A ℓ (j' ℓ))
    rw [disjoint_left]
    intro c hc hc'
    rw [Fintype.mem_piFinset] at hc hc'
    apply hne
    funext ℓ
    by_contra hℓ
    exact disjoint_left.mp (hdisj ℓ _ _ hℓ) (hc ℓ) (hc' ℓ)

/-- The possible outcomes are as many as the successful tuples. -/
theorem card_outcomes (hcard : ∀ ℓ j, (A ℓ j).card = a ℓ)
    (hdisj : ∀ ℓ j j', j ≠ j' → Disjoint (A ℓ j) (A ℓ j')) :
    (outcomes A Rel).card = Rel.card * ∏ ℓ, a ℓ := by
  rw [← card_successful hcard hdisj]
  exact card_nbij Prod.snd (snd_bijOn hdisj).mapsTo (snd_bijOn hdisj).injOn
    (snd_bijOn hdisj).surjOn

/-- The round succeeds with positive probability when some assignment is released and the
acceptance sets are nonempty. -/
theorem card_successful_pos (hcard : ∀ ℓ j, (A ℓ j).card = a ℓ)
    (hdisj : ∀ ℓ j j', j ≠ j' → Disjoint (A ℓ j) (A ℓ j')) (ha : ∀ ℓ, 0 < a ℓ)
    (hRel : Rel.Nonempty) : 0 < (successful A Rel).card := by
  rw [card_successful hcard hdisj]
  exact Nat.mul_pos hRel.card_pos (prod_pos fun ℓ _ => ha ℓ)

/-- The simulator's weight is the constant `1 / (|Rel| · ∏ ℓ, a ℓ)` on the possible outcomes and
`0` elsewhere. -/
theorem simWeight_eq (hcard : ∀ ℓ j, (A ℓ j).card = a ℓ) (p : Outcome C h N) :
    simWeight A Rel p
      = if p ∈ outcomes A Rel then 1 / ((Rel.card : ℚ) * ∏ ℓ, (a ℓ : ℚ)) else 0 := by
  unfold simWeight
  split_ifs with hp
  · rw [mem_outcomes] at hp
    rw [uniformWeight_of_mem hp.1, prod_congr rfl fun ℓ _ => uniformWeight_of_mem (hp.2 ℓ)]
    simp only [hcard, one_div, prod_inv_distrib, mul_inv]
  · rw [mem_outcomes, not_and_or, not_forall] at hp
    rcases hp with h1 | ⟨ℓ, hℓ⟩
    · rw [uniformWeight_of_notMem h1, zero_mul]
    · rw [prod_eq_zero (f := fun ℓ => uniformWeight (A ℓ (p.1 ℓ)) (p.2 ℓ)) (mem_univ ℓ)
        (uniformWeight_of_notMem hℓ), mul_zero]

omit [Fintype C] in
theorem simWeight_nonneg (p : Outcome C h N) : 0 ≤ simWeight A Rel p :=
  mul_nonneg (uniformWeight_nonneg _ _) (prod_nonneg fun _ _ => uniformWeight_nonneg _ _)

/-- The simulator's weights form a probability distribution: they sum to `1`. -/
theorem sum_simWeight (hcard : ∀ ℓ j, (A ℓ j).card = a ℓ) (ha : ∀ ℓ, 0 < a ℓ)
    (hRel : Rel.Nonempty) : simProb A Rel univ = 1 := by
  unfold simProb
  rw [Fintype.sum_prod_type]
  have hinner : ∀ j : Fin h → Fin N,
      ∑ c : Fin h → C, simWeight A Rel (j, c) = uniformWeight Rel j := by
    intro j
    simp only [simWeight]
    rw [← mul_sum,
      ← Fintype.prod_sum (fun (ℓ : Fin h) (y : C) => uniformWeight (A ℓ (j ℓ)) y),
      prod_eq_one, mul_one]
    intro ℓ _
    exact sum_uniformWeight (card_pos.mp (by rw [hcard]; exact ha ℓ))
  rw [sum_congr rfl fun j _ => hinner j]
  exact sum_uniformWeight hRel

/-- **Proposition 3, case 1: the search is `1`-simulatable.** For every set `E` of outcomes, the
probability that the outcome of a successful real round lies in `E` equals the probability that
the simulator's output does. -/
theorem realProb_eq_simProb (hcard : ∀ ℓ j, (A ℓ j).card = a ℓ)
    (hdisj : ∀ ℓ j j', j ≠ j' → Disjoint (A ℓ j) (A ℓ j')) (E : Finset (Outcome C h N)) :
    realProb A Rel E = simProb A Rel E := by
  have hnum : ((successful A Rel).filter fun c => ∃ p ∈ E, search A Rel c = some p).card
      = (E.filter fun p => p ∈ outcomes A Rel).card := by
    symm
    refine card_nbij Prod.snd ?_ ?_ ?_
    · intro p hp
      rw [mem_coe, mem_filter] at hp
      rw [mem_coe, mem_filter]
      exact ⟨(snd_bijOn hdisj).mapsTo (mem_coe.mpr hp.2), p, hp.1, search_snd hdisj hp.2⟩
    · exact (snd_bijOn hdisj).injOn.mono fun p hp => mem_coe.mpr (mem_filter.mp (mem_coe.mp hp)).2
    · intro c hc
      rw [mem_coe, mem_filter] at hc
      obtain ⟨_, p, hpE, hp⟩ := hc
      obtain ⟨hpo, rfl⟩ := (search_eq_some_iff hdisj).mp hp
      exact ⟨p, mem_coe.mpr (mem_filter.mpr ⟨hpE, hpo⟩), rfl⟩
  unfold realProb simProb
  rw [hnum, card_successful hcard hdisj]
  simp only [simWeight_eq hcard, sum_ite, sum_const, nsmul_eq_mul, mul_zero, add_zero]
  push_cast
  rw [mul_one_div]

/-- Pointwise form: a successful real round has outcome `p` with the probability with which the
simulator outputs `p`. -/
theorem realProb_singleton (hcard : ∀ ℓ j, (A ℓ j).card = a ℓ)
    (hdisj : ∀ ℓ j j', j ≠ j' → Disjoint (A ℓ j) (A ℓ j')) (p : Outcome C h N) :
    realProb A Rel {p} = simWeight A Rel p := by
  rw [realProb_eq_simProb hcard hdisj, simProb, sum_singleton]

/-- The outcome of a successful round is some outcome: the conditional probabilities sum
to `1`. -/
theorem realProb_univ (hcard : ∀ ℓ j, (A ℓ j).card = a ℓ)
    (hdisj : ∀ ℓ j j', j ≠ j' → Disjoint (A ℓ j) (A ℓ j')) (ha : ∀ ℓ, 0 < a ℓ)
    (hRel : Rel.Nonempty) : realProb A Rel univ = 1 := by
  rw [realProb_eq_simProb hcard hdisj, sum_simWeight hcard ha hRel]

end SimOne

/-! ### Case 2: subset-dependent challenges, one position -/

namespace SimSubset

variable {C : Type*} [DecidableEq C] {N m : ℕ}

/-- The outcome of a slot with `m` subsets: the place `t` of the kept subset in the search
order, the scalar `j`, and the challenges `c` of all `m` subsets. -/
abbrev Outcome (C : Type*) (N m : ℕ) : Type _ := Fin m × Fin N × (Fin m → C)

/-- The real slot on the challenges `c` of its `m` subsets. `A j` is the acceptance set of
scalar `j`. The slot keeps the first place `t` whose challenge `c t` is accepted by some scalar,
together with a scalar `j` that accepts it (the only one when the sets are disjoint), and its
outcome is `(t, j, c)`. It fails (`none`) if no challenge is accepted. -/
def slotSearch (A : Fin N → Finset C) (c : Fin m → C) : Option (Outcome C N m) :=
  if hc : ∃ t, ∃ j, c t ∈ A j then
    some (Fin.find (fun t => ∃ j, c t ∈ A j) hc,
      Fin.find (fun j => c (Fin.find (fun t => ∃ j, c t ∈ A j) hc) ∈ A j) (Fin.find_spec hc), c)
  else none

/-- The simulator's distribution of the place: `t ∈ {0, …, m - 1}` has probability proportional
to `(1 - x)^t`, where `x` is the probability that a fixed scalar accepts a fresh challenge. -/
def placeWeight (m : ℕ) (x : ℚ) (t : ℕ) : ℚ := (1 - x) ^ t / ∑ u ∈ range m, (1 - x) ^ u

/-- The simulation loss of Proposition 3 for a slot with `N` scalars and `m` subsets in which a
fixed scalar accepts with probability `x`: `Γ = N (1 - (1 - x)^m) / (1 - (1 - N x)^m)`. -/
def gammaLoss (N m : ℕ) (x : ℚ) : ℚ := N * (1 - (1 - x) ^ m) / (1 - (1 - N * x) ^ m)

variable [Fintype C]

/-- The simulator's distribution. It draws the scalar `j` uniformly from the `N` scalars and the
place `t` with probability proportional to `(1 - a / |C|)^t`. It then draws `c t` uniformly from
`A j`, each earlier challenge `c s`, `s < t`, uniformly from the complement of `A j`, and each
later challenge `c s`, `s > t`, uniformly from `C`. `simWeight A a (t, j, c)` is the probability
that it outputs `(t, j, c)`. Here `a` is the common size of the acceptance sets. -/
def simWeight (A : Fin N → Finset C) (a : ℕ) (o : Outcome C N m) : ℚ :=
  uniformWeight (univ : Finset (Fin N)) o.2.1
    * placeWeight m ((a : ℚ) / Fintype.card C) o.1
    * ∏ s : Fin m,
        if s < o.1 then uniformWeight (A o.2.1)ᶜ (o.2.2 s)
        else if s = o.1 then uniformWeight (A o.2.1) (o.2.2 s)
        else uniformWeight univ (o.2.2 s)

/-- The probability that the simulator's output lies in the set `E` of outcomes. -/
def simProb (A : Fin N → Finset C) (a : ℕ) (E : Finset (Outcome C N m)) : ℚ :=
  ∑ o ∈ E, simWeight A a o

/-- The probability that the outcome of the real slot lies in the set `E`, given that the slot
succeeds. The challenges `c : Fin m → C` are uniform and independent, so this is the number of
challenge tuples on which the slot succeeds with an outcome in `E`, divided by the number of
tuples on which it succeeds. -/
def realProb (A : Fin N → Finset C) (E : Finset (Outcome C N m)) : ℚ :=
  ((univ.filter fun c : Fin m → C => ∃ o ∈ E, slotSearch A c = some o).card : ℚ)
    / (univ.filter fun c : Fin m → C => (slotSearch A c).isSome).card

variable {A : Fin N → Finset C} {a : ℕ}

/-! #### The real slot -/

omit [Fintype C] in
/-- The outcome of the slot records its challenges. -/
theorem slotSearch_challenges {c : Fin m → C} {o : Outcome C N m}
    (ho : slotSearch A c = some o) : o.2.2 = c := by
  unfold slotSearch at ho
  split_ifs at ho with hc
  cases Option.some.inj ho
  rfl

omit [Fintype C] in
/-- **The real slot, as a relation.** With disjoint acceptance sets, the slot on `c` has outcome
`(t, j, c')` iff `c' = c`, scalar `j` accepts `c t`, and no scalar accepts an earlier
challenge. -/
theorem slotSearch_eq_some_iff (hdisj : ∀ j j', j ≠ j' → Disjoint (A j) (A j'))
    {c : Fin m → C} {o : Outcome C N m} :
    slotSearch A c = some o ↔ o.2.2 = c ∧ c o.1 ∈ A o.2.1 ∧ ∀ s < o.1, ∀ j, c s ∉ A j := by
  obtain ⟨t, j, c'⟩ := o
  unfold slotSearch
  split_ifs with hc
  · have hj := Fin.find_spec
      (p := fun j => c (Fin.find (fun t => ∃ j, c t ∈ A j) hc) ∈ A j) (Fin.find_spec hc)
    simp only [Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl, rfl⟩
      exact ⟨rfl, hj, fun s hs j hsj => Fin.find_min hc hs ⟨j, hsj⟩⟩
    · rintro ⟨rfl, hct, hlt⟩
      have ht0 : Fin.find (fun t => ∃ j, c' t ∈ A j) hc = t :=
        (Fin.find_eq_iff hc).mpr ⟨⟨j, hct⟩, fun s hs ⟨j', hj'⟩ => hlt s hs j' hj'⟩
      refine ⟨ht0, ?_, rfl⟩
      by_contra hne
      refine disjoint_left.mp (hdisj _ _ hne) hj ?_
      rw [ht0]
      exact hct
  · constructor
    · intro heq
      cases heq
    · rintro ⟨rfl, hct, -⟩
      exact absurd ⟨t, j, hct⟩ hc

omit [Fintype C] in
/-- The slot succeeds iff some challenge lies in the union of the acceptance sets. -/
theorem slotSearch_isSome_iff {c : Fin m → C} :
    (slotSearch A c).isSome ↔ ∃ t, c t ∈ univ.biUnion A := by
  unfold slotSearch
  split_ifs with hc <;> simpa using hc

omit [Fintype C] in
/-- The union of the `N` disjoint acceptance sets has `N · a` elements. -/
theorem card_biUnion_acc (hcard : ∀ j, (A j).card = a)
    (hdisj : ∀ j j', j ≠ j' → Disjoint (A j) (A j')) : (univ.biUnion A).card = N * a := by
  rw [card_biUnion fun j _ j' _ hne => hdisj j j' hne]
  simp [hcard]

/-- The packing condition `N · a ≤ |C|` follows from disjointness. -/
theorem mul_le_card (hcard : ∀ j, (A j).card = a)
    (hdisj : ∀ j j', j ≠ j' → Disjoint (A j) (A j')) : N * a ≤ Fintype.card C := by
  rw [← card_biUnion_acc hcard hdisj]
  exact card_le_univ _

/-- The slot succeeds on `|C|^m - (|C| - N a)^m` of the `|C|^m` challenge tuples. -/
theorem card_success (hcard : ∀ j, (A j).card = a)
    (hdisj : ∀ j j', j ≠ j' → Disjoint (A j) (A j')) (m : ℕ) :
    (univ.filter fun c : Fin m → C => (slotSearch A c).isSome).card
      = Fintype.card C ^ m - (Fintype.card C - N * a) ^ m := by
  rw [← card_biUnion_acc hcard hdisj, ← card_exists_mem]
  exact congrArg card (filter_congr fun c _ => slotSearch_isSome_iff)

/-- The number of challenge tuples on which the slot succeeds with an outcome in `E` is the
number of outcomes in `E` that the slot can produce. -/
theorem card_real_eq (E : Finset (Outcome C N m)) :
    (univ.filter fun c : Fin m → C => ∃ o ∈ E, slotSearch A c = some o).card
      = (E.filter fun o => slotSearch A o.2.2 = some o).card := by
  symm
  refine card_nbij (fun o => o.2.2) ?_ ?_ ?_
  · intro o ho
    rw [mem_coe, mem_filter] at ho
    rw [mem_coe, mem_filter]
    exact ⟨mem_univ _, o, ho.1, ho.2⟩
  · intro o ho o' ho' heq
    rw [mem_coe, mem_filter] at ho ho'
    have heq' : o.2.2 = o'.2.2 := heq
    have h1 := ho.2
    rw [heq', ho'.2] at h1
    exact (Option.some.inj h1).symm
  · intro c hc
    rw [mem_coe, mem_filter] at hc
    obtain ⟨_, o, hoE, ho⟩ := hc
    have hoc := slotSearch_challenges ho
    refine ⟨o, mem_coe.mpr (mem_filter.mpr ⟨hoE, ?_⟩), hoc⟩
    rw [hoc]
    exact ho

/-! #### Algebra -/

/-- The parameter `x = a / |C|` satisfies `0 < x` and `N x ≤ 1`. -/
theorem density_bounds (hcard : ∀ j, (A j).card = a)
    (hdisj : ∀ j j', j ≠ j' → Disjoint (A j) (A j')) (ha : 0 < a) (hN : 0 < N) :
    0 < (a : ℚ) / Fintype.card C ∧ (N : ℚ) * ((a : ℚ) / Fintype.card C) ≤ 1 := by
  have hNa := mul_le_card hcard hdisj
  have hK : 0 < Fintype.card C := lt_of_lt_of_le (Nat.mul_pos hN ha) hNa
  have hK' : (0 : ℚ) < Fintype.card C := by exact_mod_cast hK
  refine ⟨div_pos (by exact_mod_cast ha) hK', ?_⟩
  rw [← mul_div_assoc, div_le_one hK']
  exact_mod_cast hNa

/-- **Proposition 3, case 2, (iii), lower bound:** `1 ≤ Γ`. Both `1 - (1 - N x)^m` and
`N (1 - (1 - x)^m)` are `N x` times a geometric sum, and `1 - N x ≤ 1 - x`. -/
theorem one_le_gammaLoss {N m : ℕ} {x : ℚ} (hN : 0 < N) (hm : 0 < m) (hx : 0 < x)
    (hNx : (N : ℚ) * x ≤ 1) : 1 ≤ gammaLoss N m x := by
  have hN1 : (1 : ℚ) ≤ N := by exact_mod_cast hN
  have hv0 : (0 : ℚ) ≤ 1 - N * x := by linarith
  have hvu : (1 : ℚ) - N * x ≤ 1 - x := by nlinarith
  have hv1 : (1 : ℚ) - N * x < 1 := by nlinarith
  have hD : (0 : ℚ) < 1 - (1 - N * x) ^ m := by
    have := pow_lt_one₀ hv0 hv1 hm.ne'
    linarith
  unfold gammaLoss
  rw [le_div_iff₀ hD, one_mul]
  have e1 := mul_neg_geom_sum ((1 : ℚ) - N * x) m
  have e2 := mul_neg_geom_sum ((1 : ℚ) - x) m
  have hsum : ∑ i ∈ range m, ((1 : ℚ) - N * x) ^ i ≤ ∑ i ∈ range m, ((1 : ℚ) - x) ^ i :=
    sum_le_sum fun i _ => pow_le_pow_left₀ hv0 hvu i
  have hNx0 : (0 : ℚ) ≤ N * x := by positivity
  calc (1 : ℚ) - (1 - N * x) ^ m
      = N * x * ∑ i ∈ range m, ((1 : ℚ) - N * x) ^ i := by rw [← e1]; ring
    _ ≤ N * x * ∑ i ∈ range m, ((1 : ℚ) - x) ^ i := mul_le_mul_of_nonneg_left hsum hNx0
    _ = N * (1 - (1 - x) ^ m) := by rw [← e2]; ring

/-- **Proposition 3, case 2, (iii), upper bound:** `Γ ≤ N`. -/
theorem gammaLoss_le {N m : ℕ} {x : ℚ} (hN : 0 < N) (hm : 0 < m) (hx : 0 < x)
    (hNx : (N : ℚ) * x ≤ 1) : gammaLoss N m x ≤ N := by
  have hN1 : (1 : ℚ) ≤ N := by exact_mod_cast hN
  have hv0 : (0 : ℚ) ≤ 1 - N * x := by linarith
  have hvu : (1 : ℚ) - N * x ≤ 1 - x := by nlinarith
  have hv1 : (1 : ℚ) - N * x < 1 := by nlinarith
  have hD : (0 : ℚ) < 1 - (1 - N * x) ^ m := by
    have := pow_lt_one₀ hv0 hv1 hm.ne'
    linarith
  unfold gammaLoss
  rw [div_le_iff₀ hD]
  have hpow : ((1 : ℚ) - N * x) ^ m ≤ (1 - x) ^ m := pow_le_pow_left₀ hv0 hvu m
  have hN0 : (0 : ℚ) ≤ N := by positivity
  exact mul_le_mul_of_nonneg_left (by linarith) hN0

/-- A product over `Fin m` whose factors are `α` before `t`, `β` at `t` and `γ` after `t`. -/
theorem prod_three_blocks (t : Fin m) (α β γ : ℚ) :
    ∏ s : Fin m, (if s < t then α else if s = t then β else γ)
      = α ^ (t : ℕ) * β * γ ^ (m - 1 - t) := by
  have h1 : ∏ s : Fin m, (if s < t then α else if s = t then β else γ)
      = ∏ s : Fin m, (fun i : ℕ => if i < (t : ℕ) then α else if i = t then β else γ) s := by
    refine prod_congr rfl fun s _ => ?_
    simp only [Fin.lt_def, Fin.ext_iff]
  rw [h1, Fin.prod_univ_eq_prod_range
      (fun i : ℕ => if i < (t : ℕ) then α else if i = t then β else γ) m,
    ← prod_range_mul_prod_Ico _ (Nat.succ_le_of_lt t.isLt), prod_range_succ]
  have e1 : ∏ i ∈ range t, (if i < (t : ℕ) then α else if i = t then β else γ) = α ^ (t : ℕ) := by
    rw [prod_congr rfl fun i hi => ite_eq_left (mem_range.mp hi), prod_const, card_range]
  have e2 : ∏ i ∈ Ico ((t : ℕ) + 1) m, (if i < (t : ℕ) then α else if i = t then β else γ)
      = γ ^ (m - 1 - t) := by
    have hterm : ∀ i ∈ Ico ((t : ℕ) + 1) m,
        (if i < (t : ℕ) then α else if i = t then β else γ) = γ := by
      intro i hi
      have := (mem_Ico.mp hi).1
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [prod_congr rfl hterm, prod_const, Nat.card_Ico]
    congr 1
    omega
  rw [e1, e2, ite_eq_right (lt_irrefl _), ite_eq_left rfl]

/-! #### The simulator -/

theorem placeWeight_nonneg {x : ℚ} (hx : x ≤ 1) (t : ℕ) : 0 ≤ placeWeight m x t := by
  have h0 : (0 : ℚ) ≤ 1 - x := by linarith
  exact div_nonneg (pow_nonneg h0 t) (sum_nonneg fun u _ => pow_nonneg h0 u)

theorem simWeight_nonneg (hcard : ∀ j, (A j).card = a) (hN : 0 < N) (o : Outcome C N m) :
    0 ≤ simWeight A a o := by
  have haK : a ≤ Fintype.card C := by
    rw [← hcard ⟨0, hN⟩]
    exact card_le_univ _
  have hx1 : (a : ℚ) / Fintype.card C ≤ 1 := by
    apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
    exact_mod_cast haK
  refine mul_nonneg (mul_nonneg (uniformWeight_nonneg _ _) (placeWeight_nonneg hx1 _))
    (prod_nonneg fun s _ => ?_)
  split_ifs <;> exact uniformWeight_nonneg _ _

/-- **Proposition 3, case 2, (i).** The simulator's weights form a probability distribution:
they sum to `1`. -/
theorem sum_simWeight (hcard : ∀ j, (A j).card = a) (ha : 0 < a) (hN : 0 < N) (hm : 0 < m) :
    simProb A a (univ : Finset (Outcome C N m)) = 1 := by
  have haK : a ≤ Fintype.card C := by
    rw [← hcard ⟨0, hN⟩]
    exact card_le_univ _
  have hK : 0 < Fintype.card C := lt_of_lt_of_le ha haK
  have hK' : (0 : ℚ) < Fintype.card C := by exact_mod_cast hK
  have hx1 : (a : ℚ) / Fintype.card C ≤ 1 := by
    rw [div_le_one hK']
    exact_mod_cast haK
  have h0 : (0 : ℚ) ≤ 1 - (a : ℚ) / Fintype.card C := by linarith
  have hS : 0 < ∑ u ∈ range m, (1 - (a : ℚ) / Fintype.card C) ^ u :=
    sum_pos' (fun u _ => pow_nonneg h0 u) ⟨0, mem_range.mpr hm, by simp⟩
  -- the challenges: each draw has total weight one
  have hinner : ∀ (t : Fin m) (j : Fin N),
      placeWeight m ((a : ℚ) / Fintype.card C) t
        * ∑ c : Fin m → C, ∏ s : Fin m,
            (if s < t then uniformWeight (A j)ᶜ (c s)
             else if s = t then uniformWeight (A j) (c s)
             else uniformWeight univ (c s))
      = placeWeight m ((a : ℚ) / Fintype.card C) t := by
    intro t j
    rw [← Fintype.prod_sum (fun (s : Fin m) (y : C) =>
      if s < t then uniformWeight (A j)ᶜ y
      else if s = t then uniformWeight (A j) y
      else uniformWeight univ y)]
    have hAj : (A j).Nonempty := card_pos.mp (by rw [hcard]; exact ha)
    have hC : (univ : Finset C).Nonempty := ⟨hAj.choose, mem_univ _⟩
    by_cases hlt : a < Fintype.card C
    · have hcompl : (A j)ᶜ.Nonempty := by
        rw [← card_pos, card_compl, hcard]
        omega
      rw [prod_eq_one, mul_one]
      intro s _
      split_ifs
      · exact sum_uniformWeight hcompl
      · exact sum_uniformWeight hAj
      · exact sum_uniformWeight hC
    · -- `A j` is all of `C`: then `x = 1`, and only the place `t = 0` has positive weight
      have hae : a = Fintype.card C := le_antisymm haK (not_lt.mp hlt)
      have hxe : (a : ℚ) / Fintype.card C = 1 := by
        rw [hae]
        exact div_self hK'.ne'
      by_cases ht : (t : ℕ) = 0
      · rw [prod_eq_one, mul_one]
        intro s _
        have hst : ¬ s < t := by
          rw [Fin.lt_def, ht]
          exact Nat.not_lt_zero _
        simp only [hst, ite_false]
        split_ifs
        · exact sum_uniformWeight hAj
        · exact sum_uniformWeight hC
      · have hw : placeWeight m ((a : ℚ) / Fintype.card C) t = 0 := by
          simp [placeWeight, hxe, ht]
        rw [hw, zero_mul]
  unfold simProb
  calc ∑ o : Outcome C N m, simWeight A a o
      = ∑ t : Fin m, ∑ j : Fin N,
          uniformWeight univ j * placeWeight m ((a : ℚ) / Fintype.card C) t := by
        rw [Fintype.sum_prod_type]
        refine sum_congr rfl fun t _ => ?_
        rw [Fintype.sum_prod_type]
        refine sum_congr rfl fun j _ => ?_
        simp only [simWeight]
        rw [← mul_sum, mul_assoc, hinner]
    _ = ∑ t : Fin m, placeWeight m ((a : ℚ) / Fintype.card C) t := by
        refine sum_congr rfl fun t _ => ?_
        rw [← sum_mul, sum_uniformWeight ⟨⟨0, hN⟩, mem_univ _⟩, one_mul]
    _ = 1 := by
        simp only [placeWeight]
        rw [← sum_div,
          Fin.sum_univ_eq_sum_range (fun u => (1 - (a : ℚ) / Fintype.card C) ^ u) m,
          div_self hS.ne']

/-! #### Comparison of the real slot with the simulator -/

/-- The number of challenge tuples on which the slot succeeds, as a rational number:
`(1 - (1 - N x)^m) · |C|^m` with `x = a / |C|`. -/
theorem card_success_cast (hcard : ∀ j, (A j).card = a)
    (hdisj : ∀ j j', j ≠ j' → Disjoint (A j) (A j')) (ha : 0 < a) (hN : 0 < N) (m : ℕ) :
    ((univ.filter fun c : Fin m → C => (slotSearch A c).isSome).card : ℚ)
      = (1 - (1 - N * ((a : ℚ) / Fintype.card C)) ^ m) * (Fintype.card C : ℚ) ^ m := by
  have hNa := mul_le_card hcard hdisj
  have hK : 0 < Fintype.card C := lt_of_lt_of_le (Nat.mul_pos hN ha) hNa
  have hK' : (Fintype.card C : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  rw [card_success hcard hdisj, Nat.cast_sub (Nat.pow_le_pow_left (Nat.sub_le _ _) m),
    Nat.cast_pow, Nat.cast_pow, Nat.cast_sub hNa, Nat.cast_mul, sub_mul, one_mul, ← mul_pow]
  congr 2
  field_simp

/-- The slot succeeds with probability `θ = 1 - (1 - N x)^m`, where `x = a / |C|`. -/
theorem success_prob (hcard : ∀ j, (A j).card = a)
    (hdisj : ∀ j j', j ≠ j' → Disjoint (A j) (A j')) (ha : 0 < a) (hN : 0 < N) (m : ℕ) :
    ((univ.filter fun c : Fin m → C => (slotSearch A c).isSome).card : ℚ)
        / (Fintype.card C : ℚ) ^ m
      = 1 - (1 - N * ((a : ℚ) / Fintype.card C)) ^ m := by
  have hNa := mul_le_card hcard hdisj
  have hK : 0 < Fintype.card C := lt_of_lt_of_le (Nat.mul_pos hN ha) hNa
  have hK' : (Fintype.card C : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  rw [card_success_cast hcard hdisj ha hN, mul_div_assoc, div_self (pow_ne_zero _ hK'), mul_one]

/-- The slot succeeds on at least one challenge tuple. -/
theorem card_success_pos (hcard : ∀ j, (A j).card = a)
    (hdisj : ∀ j j', j ≠ j' → Disjoint (A j) (A j')) (ha : 0 < a) (hN : 0 < N) (hm : 0 < m) :
    (0 : ℚ) < (univ.filter fun c : Fin m → C => (slotSearch A c).isSome).card := by
  obtain ⟨hx, hNx⟩ := density_bounds hcard hdisj ha hN
  have hNa := mul_le_card hcard hdisj
  have hK : 0 < Fintype.card C := lt_of_lt_of_le (Nat.mul_pos hN ha) hNa
  have hK' : (0 : ℚ) < Fintype.card C := by exact_mod_cast hK
  have hN1 : (1 : ℚ) ≤ N := by exact_mod_cast hN
  rw [card_success_cast hcard hdisj ha hN]
  have hlt : (1 - (N : ℚ) * ((a : ℚ) / Fintype.card C)) ^ m < 1 :=
    pow_lt_one₀ (by linarith) (by nlinarith) hm.ne'
  exact mul_pos (by linarith) (pow_pos hK' m)

/-- The conditional probability of one outcome that the real slot can produce: one challenge
tuple among the successful ones. -/
theorem realProb_of_possible' {o : Outcome C N m} (ho : slotSearch A o.2.2 = some o) :
    realProb A {o}
      = 1 / ((univ.filter fun c : Fin m → C => (slotSearch A c).isSome).card : ℚ) := by
  unfold realProb
  rw [card_real_eq, filter_singleton, ite_eq_left ho, card_singleton, Nat.cast_one]

/-- **Proposition 3, case 2, the real density.** Given success, the real slot produces each
outcome it can produce with probability `|C|^(-m) / (1 - (1 - N x)^m)`. -/
theorem realProb_of_possible (hcard : ∀ j, (A j).card = a)
    (hdisj : ∀ j j', j ≠ j' → Disjoint (A j) (A j')) (ha : 0 < a) {o : Outcome C N m}
    (ho : slotSearch A o.2.2 = some o) :
    realProb A {o}
      = 1 / ((1 - (1 - N * ((a : ℚ) / Fintype.card C)) ^ m) * (Fintype.card C : ℚ) ^ m) := by
  rw [realProb_of_possible' ho, card_success_cast hcard hdisj ha o.2.1.pos]

/-- **Proposition 3, case 2, the simulator's density.** The simulator produces each outcome that
the real slot can produce with the same probability `|C|^(-m) / (N (1 - (1 - x)^m))`. -/
theorem simWeight_of_possible (hcard : ∀ j, (A j).card = a)
    (hdisj : ∀ j j', j ≠ j' → Disjoint (A j) (A j')) (ha : 0 < a) {o : Outcome C N m}
    (ho : slotSearch A o.2.2 = some o) :
    simWeight A a o
      = 1 / (N * (1 - (1 - (a : ℚ) / Fintype.card C) ^ m) * (Fintype.card C : ℚ) ^ m) := by
  obtain ⟨t, j, c⟩ := o
  obtain ⟨-, hct, hlt⟩ := (slotSearch_eq_some_iff hdisj).mp ho
  simp only at hct hlt
  have hN : 0 < N := j.pos
  have hm : 0 < m := t.pos
  have haK : a ≤ Fintype.card C := by
    rw [← hcard j]
    exact card_le_univ _
  have hK : 0 < Fintype.card C := lt_of_lt_of_le ha haK
  have hK' : (0 : ℚ) < Fintype.card C := by exact_mod_cast hK
  have ha' : (0 : ℚ) < a := by exact_mod_cast ha
  have hN' : (0 : ℚ) < N := by exact_mod_cast hN
  -- the weights of the draws of the challenges
  have hprod : ∏ s : Fin m,
        (if s < t then uniformWeight (A j)ᶜ (c s)
         else if s = t then uniformWeight (A j) (c s)
         else uniformWeight univ (c s))
      = ∏ s : Fin m,
        (if s < t then 1 / ((Fintype.card C : ℚ) - a) else if s = t then 1 / (a : ℚ)
         else 1 / (Fintype.card C : ℚ)) := by
    refine prod_congr rfl fun s _ => ?_
    split_ifs with h1 h2
    · rw [uniformWeight_of_mem (mem_compl.mpr (hlt s h1 j)), card_compl, hcard,
        Nat.cast_sub haK]
    · rw [h2, uniformWeight_of_mem hct, hcard]
    · rw [uniformWeight_of_mem (mem_univ _), card_univ]
  -- the earlier challenges: `(1 - x)^t` cancels against the complement of `A j`
  have hearly : (1 - (a : ℚ) / Fintype.card C) ^ (t : ℕ)
        * (1 / ((Fintype.card C : ℚ) - a)) ^ (t : ℕ)
      = (1 / (Fintype.card C : ℚ)) ^ (t : ℕ) := by
    by_cases ht : (t : ℕ) = 0
    · rw [ht]
      simp
    · have h0t : (⟨0, hm⟩ : Fin m) < t := by
        rw [Fin.lt_def]
        exact Nat.pos_of_ne_zero ht
      have hne : (A j)ᶜ.Nonempty := ⟨c ⟨0, hm⟩, mem_compl.mpr (hlt _ h0t j)⟩
      have hcl : 0 < (A j)ᶜ.card := hne.card_pos
      rw [card_compl, hcard] at hcl
      have haltK : (a : ℚ) < Fintype.card C := by
        exact_mod_cast (by omega : a < Fintype.card C)
      have hKa : (Fintype.card C : ℚ) - a ≠ 0 := by linarith
      rw [← mul_pow]
      congr 1
      field_simp
  have hpow : (1 / (Fintype.card C : ℚ)) ^ (t : ℕ) * (1 / (Fintype.card C : ℚ))
        * (1 / (Fintype.card C : ℚ)) ^ (m - 1 - t)
      = (1 / (Fintype.card C : ℚ)) ^ m := by
    rw [← pow_succ, ← pow_add]
    congr 1
    have := t.isLt
    omega
  have hxa : (a : ℚ) / Fintype.card C * (1 / (a : ℚ)) = 1 / (Fintype.card C : ℚ) := by
    field_simp
  -- the place: a geometric sum
  have hx1 : (a : ℚ) / Fintype.card C ≤ 1 := by
    rw [div_le_one hK']
    exact_mod_cast haK
  have hx0 : 0 < (a : ℚ) / Fintype.card C := div_pos ha' hK'
  have hB : 0 < 1 - (1 - (a : ℚ) / Fintype.card C) ^ m := by
    have := pow_lt_one₀ (by linarith : (0 : ℚ) ≤ 1 - (a : ℚ) / Fintype.card C)
      (by linarith) hm.ne'
    linarith
  have hgeom : (a : ℚ) / Fintype.card C * ∑ u ∈ range m, (1 - (a : ℚ) / Fintype.card C) ^ u
      = 1 - (1 - (a : ℚ) / Fintype.card C) ^ m := by
    have := mul_neg_geom_sum (1 - (a : ℚ) / Fintype.card C) m
    rwa [sub_sub_cancel] at this
  have hS : ∑ u ∈ range m, (1 - (a : ℚ) / Fintype.card C) ^ u
      = (1 - (1 - (a : ℚ) / Fintype.card C) ^ m) / ((a : ℚ) / Fintype.card C) := by
    rw [eq_div_iff hx0.ne', mul_comm]
    exact hgeom
  simp only [simWeight]
  rw [hprod, prod_three_blocks, uniformWeight_of_mem (mem_univ _), card_univ, Fintype.card_fin,
    placeWeight, hS, div_div_eq_mul_div]
  generalize hxdef : (a : ℚ) / Fintype.card C = x at *
  calc 1 / (N : ℚ) * ((1 - x) ^ (t : ℕ) * x / (1 - (1 - x) ^ m))
        * ((1 / ((Fintype.card C : ℚ) - a)) ^ (t : ℕ) * (1 / (a : ℚ))
          * (1 / (Fintype.card C : ℚ)) ^ (m - 1 - t))
      = 1 / (N : ℚ) * (1 / (1 - (1 - x) ^ m))
        * ((1 - x) ^ (t : ℕ) * (1 / ((Fintype.card C : ℚ) - a)) ^ (t : ℕ) * (x * (1 / (a : ℚ)))
          * (1 / (Fintype.card C : ℚ)) ^ (m - 1 - t)) := by ring
    _ = 1 / (N : ℚ) * (1 / (1 - (1 - x) ^ m)) * (1 / (Fintype.card C : ℚ)) ^ m := by
        rw [hearly, hxa, hpow]
    _ = 1 / (N * (1 - (1 - x) ^ m) * (Fintype.card C : ℚ) ^ m) := by
        rw [one_div_pow]
        field_simp

/-- **Proposition 3, case 2, (ii), pointwise.** For every outcome `o = (t, j, c)` that the real
slot can produce, the probability that the real slot produces it, given success, is `Γ` times
the probability that the simulator produces it, where `Γ = gammaLoss N m (a / |C|)`. -/
theorem realProb_singleton (hcard : ∀ j, (A j).card = a)
    (hdisj : ∀ j j', j ≠ j' → Disjoint (A j) (A j')) (ha : 0 < a) {o : Outcome C N m}
    (ho : slotSearch A o.2.2 = some o) :
    realProb A {o} = gammaLoss N m ((a : ℚ) / Fintype.card C) * simWeight A a o := by
  have hN : 0 < N := o.2.1.pos
  have hm : 0 < m := o.1.pos
  obtain ⟨hx, hNx⟩ := density_bounds hcard hdisj ha hN
  have hNa := mul_le_card hcard hdisj
  have hK : 0 < Fintype.card C := lt_of_lt_of_le (Nat.mul_pos hN ha) hNa
  have hK' : (0 : ℚ) < Fintype.card C := by exact_mod_cast hK
  have hN' : (0 : ℚ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℚ) ≤ N := by exact_mod_cast hN
  have hD : 0 < 1 - (1 - (N : ℚ) * ((a : ℚ) / Fintype.card C)) ^ m := by
    have := pow_lt_one₀ (by linarith : (0 : ℚ) ≤ 1 - (N : ℚ) * ((a : ℚ) / Fintype.card C))
      (by nlinarith) hm.ne'
    linarith
  have hB : 0 < 1 - (1 - (a : ℚ) / Fintype.card C) ^ m := by
    have := pow_lt_one₀ (by nlinarith : (0 : ℚ) ≤ 1 - (a : ℚ) / Fintype.card C)
      (by linarith) hm.ne'
    linarith
  rw [realProb_of_possible hcard hdisj ha ho, simWeight_of_possible hcard hdisj ha ho, gammaLoss]
  generalize (a : ℚ) / Fintype.card C = x at *
  have hKm : (Fintype.card C : ℚ) ^ m ≠ 0 := pow_ne_zero _ hK'.ne'
  field_simp

/-- **Proposition 3, case 2, (ii), exact form.** The conditional real probability of a set `E`
of outcomes is `Γ` times the simulator's probability of the outcomes in `E` that the real slot
can produce. -/
theorem realProb_eq (hcard : ∀ j, (A j).card = a)
    (hdisj : ∀ j j', j ≠ j' → Disjoint (A j) (A j')) (ha : 0 < a) (E : Finset (Outcome C N m)) :
    realProb A E = gammaLoss N m ((a : ℚ) / Fintype.card C)
      * simProb A a (E.filter fun o => slotSearch A o.2.2 = some o) := by
  have hterm : ∀ o ∈ E.filter fun o => slotSearch A o.2.2 = some o,
      gammaLoss N m ((a : ℚ) / Fintype.card C) * simWeight A a o
        = 1 / ((univ.filter fun c : Fin m → C => (slotSearch A c).isSome).card : ℚ) := by
    intro o ho
    rw [← realProb_singleton hcard hdisj ha (mem_filter.mp ho).2,
      realProb_of_possible' (mem_filter.mp ho).2]
  unfold simProb
  rw [mul_sum, sum_congr rfl hterm, sum_const, nsmul_eq_mul, mul_one_div]
  unfold realProb
  rw [card_real_eq]

/-- **Proposition 3, case 2, (ii): the search is `Γ`-simulatable.** For every set `E` of
outcomes, the probability that the outcome of the real slot lies in `E`, given success, is at
most `Γ` times the probability that the simulator's output does. -/
theorem realProb_le (hcard : ∀ j, (A j).card = a)
    (hdisj : ∀ j j', j ≠ j' → Disjoint (A j) (A j')) (ha : 0 < a) (hN : 0 < N) (hm : 0 < m)
    (E : Finset (Outcome C N m)) :
    realProb A E ≤ gammaLoss N m ((a : ℚ) / Fintype.card C) * simProb A a E := by
  obtain ⟨hx, hNx⟩ := density_bounds hcard hdisj ha hN
  have hΓ : 0 ≤ gammaLoss N m ((a : ℚ) / Fintype.card C) :=
    le_trans zero_le_one (one_le_gammaLoss hN hm hx hNx)
  rw [realProb_eq hcard hdisj ha]
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun o _ _ => simWeight_nonneg hcard hN o) hΓ

/-- **Proposition 3, case 2, (iii).** `1 ≤ Γ ≤ N` for the slot's parameter `x = a / |C|`. -/
theorem gammaLoss_bounds (hcard : ∀ j, (A j).card = a)
    (hdisj : ∀ j j', j ≠ j' → Disjoint (A j) (A j')) (ha : 0 < a) (hN : 0 < N) (hm : 0 < m) :
    1 ≤ gammaLoss N m ((a : ℚ) / Fintype.card C)
      ∧ gammaLoss N m ((a : ℚ) / Fintype.card C) ≤ N := by
  obtain ⟨hx, hNx⟩ := density_bounds hcard hdisj ha hN
  exact ⟨one_le_gammaLoss hN hm hx hNx, gammaLoss_le hN hm hx hNx⟩

/-- The outcome of a successful slot is some outcome: the conditional probabilities sum
to `1`. -/
theorem realProb_univ (hcard : ∀ j, (A j).card = a)
    (hdisj : ∀ j j', j ≠ j' → Disjoint (A j) (A j')) (ha : 0 < a) (hN : 0 < N) (hm : 0 < m) :
    realProb A (univ : Finset (Outcome C N m)) = 1 := by
  have hpos := card_success_pos (m := m) hcard hdisj ha hN hm
  unfold realProb
  have hset : (univ.filter fun c : Fin m → C => ∃ o ∈ (univ : Finset (Outcome C N m)),
        slotSearch A c = some o)
      = univ.filter fun c : Fin m → C => (slotSearch A c).isSome := by
    refine filter_congr fun c _ => ?_
    simp only [mem_univ, true_and, Option.isSome_iff_exists]
  rw [hset, div_self hpos.ne']

/-- **The degenerate case `N · a = |C|`.** Then `1 - N x = 0`, every challenge is accepted by
some scalar, the slot always succeeds at the first place, and `Γ = N (1 - (1 - x)^m)`. The
theorems above cover this case; no hypothesis excludes it. -/
theorem gammaLoss_of_full {N m : ℕ} {x : ℚ} (hm : 0 < m) (hNx : (N : ℚ) * x = 1) :
    gammaLoss N m x = N * (1 - (1 - x) ^ m) := by
  rw [gammaLoss, hNx, sub_self, zero_pow hm.ne', sub_zero, div_one]

end SimSubset

/-! ### A concrete instance

The hypotheses of both cases are satisfiable, and the conclusions have content: on the instances
below the probabilities are strictly between `0` and `1`, and `Γ` is strictly between `1`
and `N`. -/

namespace SimExample

/-- Case 1 instance: challenges in `Fin 4`, two positions, two scalars. At both positions scalar
`0` accepts `{0, 1}` and scalar `1` accepts `{2, 3}`. -/
def A1 : Fin 2 → Fin 2 → Finset (Fin 4) := fun _ j => if j = 0 then {0, 1} else {2, 3}

/-- Case 1 instance: the signer releases the two injective assignments of the two scalars to the
two positions. -/
def Rel1 : Finset (Fin 2 → Fin 2) := {![0, 1], ![1, 0]}

theorem A1_card : ∀ ℓ j, (A1 ℓ j).card = 2 := by decide

theorem A1_disjoint : ∀ ℓ j j', j ≠ j' → Disjoint (A1 ℓ j) (A1 ℓ j') := by decide

theorem Rel1_injective : ∀ j ∈ Rel1, Function.Injective j := by decide

theorem Rel1_card : Rel1.card = 2 := by decide

/-- `8` of the `16` challenge tuples are successful. -/
theorem card_successful_example : (SimOne.successful A1 Rel1).card = 8 := by
  rw [SimOne.card_successful (a := fun _ => 2) A1_card A1_disjoint, Rel1_card]
  rfl

/-- A successful round has the outcome `((0, 1), (0, 2))` with probability `1 / 8`, and this is
the simulator's probability of that outcome. -/
theorem realProb_example :
    SimOne.realProb A1 Rel1 {(![0, 1], ![0, 2])} = 1 / 8
      ∧ SimOne.simWeight A1 Rel1 (![0, 1], ![0, 2]) = 1 / 8 := by
  have hmem : ((![0, 1], ![0, 2]) : SimOne.Outcome (Fin 4) 2 2) ∈ SimOne.outcomes A1 Rel1 :=
    SimOne.mem_outcomes.mpr (by decide)
  have hsim : SimOne.simWeight A1 Rel1 (![0, 1], ![0, 2]) = 1 / 8 := by
    rw [SimOne.simWeight_eq (a := fun _ => 2) A1_card, ite_eq_left hmem, Rel1_card]
    norm_num
  exact ⟨by rw [SimOne.realProb_singleton (a := fun _ => 2) A1_card A1_disjoint, hsim], hsim⟩

/-- Case 2 instance: challenges in `Fin 4`, two scalars, scalar `0` accepts `{0}` and scalar `1`
accepts `{1}`; so `a = 1` and `x = 1 / 4`. -/
def A2 : Fin 2 → Finset (Fin 4) := fun j => if j = 0 then {0} else {1}

theorem A2_card : ∀ j, (A2 j).card = 1 := by decide

theorem A2_disjoint : ∀ j j', j ≠ j' → Disjoint (A2 j) (A2 j') := by decide

/-- With `N = 2` scalars, `m = 2` subsets and `x = 1 / 4` the loss is `Γ = 7 / 6`, strictly
between `1` and `N = 2`. -/
theorem gammaLoss_example : SimSubset.gammaLoss 2 2 (1 / 4) = 7 / 6 := by
  norm_num [SimSubset.gammaLoss]

/-- The real slot with `m = 2` subsets produces the outcome `(0, 0, (0, 0))` with conditional
probability `1 / 12`, the simulator produces it with probability `1 / 14`, and the ratio is
`Γ = 7 / 6`. -/
theorem realProb_slot_example :
    SimSubset.realProb A2 {((0 : Fin 2), (0 : Fin 2), ![0, 0])} = 1 / 12
      ∧ SimSubset.simWeight A2 1 ((0 : Fin 2), (0 : Fin 2), ![0, 0]) = 1 / 14 := by
  have hposs : SimSubset.slotSearch A2 ![0, 0] = some ((0 : Fin 2), (0 : Fin 2), ![0, 0]) :=
    (SimSubset.slotSearch_eq_some_iff A2_disjoint).mpr (by decide)
  refine ⟨?_, ?_⟩
  · rw [SimSubset.realProb_of_possible A2_card A2_disjoint Nat.one_pos hposs]
    norm_num
  · rw [SimSubset.simWeight_of_possible A2_card A2_disjoint Nat.one_pos hposs]
    norm_num

/-- The simulator also produces outcomes that the real slot cannot produce: in `(1, 0, (1, 0))`
the first challenge is accepted by scalar `1`, so the real slot stops at the first place. The
real probability is `0` and the simulator's is `1 / 14`, so the inequality of
`SimSubset.realProb_le` is strict for this set. -/
theorem realProb_slot_example_zero :
    SimSubset.realProb A2 {((1 : Fin 2), (0 : Fin 2), ![1, 0])} = 0
      ∧ SimSubset.simWeight A2 1 ((1 : Fin 2), (0 : Fin 2), ![1, 0]) = 1 / 14 := by
  refine ⟨?_, ?_⟩
  · rw [SimSubset.realProb_eq A2_card A2_disjoint Nat.one_pos]
    have hnot : ¬ SimSubset.slotSearch A2 ![1, 0]
        = some ((1 : Fin 2), (0 : Fin 2), ![1, 0]) := by
      rw [SimSubset.slotSearch_eq_some_iff A2_disjoint]
      decide
    rw [filter_singleton, ite_eq_right hnot, SimSubset.simProb, sum_empty, mul_zero]
  · have h1 : (1 : Fin 4) ∉ A2 0 := by decide
    have h2 : (0 : Fin 4) ∈ A2 0 := by decide
    have c1 : (A2 0)ᶜ.card = 3 := by decide
    have c2 : (A2 0).card = 1 := by decide
    norm_num [SimSubset.simWeight, SimSubset.placeWeight, Fin.prod_univ_two, sum_range_succ,
      c1, c2, uniformWeight, h1, h2]

/-- Case 2 instance for the degenerate case `N · a = |C|`: challenges in `Fin 2`, two scalars,
scalar `j` accepts `{j}`; so `a = 1`, `x = 1 / 2` and `1 - N x = 0`. -/
def A3 : Fin 2 → Finset (Fin 2) := fun j => {j}

theorem A3_card : ∀ j, (A3 j).card = 1 := by decide

theorem A3_disjoint : ∀ j j', j ≠ j' → Disjoint (A3 j) (A3 j') := by decide

/-- In the degenerate instance with `m = 2` subsets the slot always succeeds at the first place.
The outcome `(0, 0, (0, 0))` has real probability `1 / 4` and simulator probability `1 / 6`, and
`Γ = 3 / 2`. -/
theorem realProb_full_example :
    SimSubset.realProb A3 {((0 : Fin 2), (0 : Fin 2), ![0, 0])} = 1 / 4
      ∧ SimSubset.simWeight A3 1 ((0 : Fin 2), (0 : Fin 2), ![0, 0]) = 1 / 6
      ∧ SimSubset.gammaLoss 2 2 (1 / 2) = 3 / 2 := by
  have hposs : SimSubset.slotSearch A3 ![0, 0] = some ((0 : Fin 2), (0 : Fin 2), ![0, 0]) :=
    (SimSubset.slotSearch_eq_some_iff A3_disjoint).mpr (by decide)
  refine ⟨?_, ?_, ?_⟩
  · rw [SimSubset.realProb_of_possible A3_card A3_disjoint Nat.one_pos hposs]
    norm_num
  · rw [SimSubset.simWeight_of_possible A3_card A3_disjoint Nat.one_pos hposs]
    norm_num
  · norm_num [SimSubset.gammaLoss]

end SimExample

end PQSB
