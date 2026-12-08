import Introspection.Script.Basic

/-! The number of queries to `H` that the two base adversaries make. `B₁` makes the
    queries of the adversary and those of the simulator, and `B₂` makes the queries of
    the adversary. This is the budget that a bound on the base advantage refers to. -/
namespace Introspection.Script
open OracleComp OracleSpec Malleable

variable {X V K P N S M R W G L α : Type} {t : Nat}

/-- At most `q` queries to `H` on every path, where a path that ends in `out` with the
    budget `q'` unused must satisfy `leaf out q'`. Queries to `chal` are free. -/
inductive Strategy.HashWithin (leaf : α → Nat → Prop) : Strategy X V L W α → Nat → Prop where
  | done (out : α) (q : Nat) : leaf out q → HashWithin leaf (.done out) q
  | chal (l : L) (next : W → Strategy X V L W α) (q : Nat) :
      (∀ w, HashWithin leaf (next w) q) → HashWithin leaf (.chal l next) q
  | hash (x : X) (next : V → Strategy X V L W α) (q : Nat) :
      (∀ v, HashWithin leaf (next v) q) → HashWithin leaf (.hash x next) (q+1)

/-- The budget of the second phase: at most `q` queries to `H`, for every reply. -/
def Move.HashWithin : Move X V M R W G → Nat → Prop
  | .output _ _ _, _ => True
  | .request _ next, q => ∀ r, (next r).HashWithin (fun _ _ => True) q

/-- At most `q` queries to `H` on every path of the adversary, counting the queries before
    and after the signing request together and counting repetitions. -/
def Tree.HashWithin (a : Tree X V M R W G) (q : Nat) : Prop :=
  Strategy.HashWithin Move.HashWithin a q

theorem Strategy.toBase_within (chal : L → W) (f : α → Malleable.Tree X V N S t)
    (leaf : α → Nat → Prop) (e : Nat)
    (hf : ∀ out q, leaf out q → (f out).Within (q + e))
    (s : Strategy X V L W α) (q : Nat) (h : s.HashWithin leaf q) :
    (s.toBase chal f).Within (q + e) := by
  induction h with
  | done out q hl => exact hf out q hl
  | chal l next q _ ih => exact ih (chal l)
  | hash x next q _ ih =>
    rw [Nat.add_right_comm]
    exact Malleable.Tree.Within.query x _ _ fun v => ih v

/-- A budget of queries to `H` in the base game can be enlarged. -/
theorem tree_within_add (b : Malleable.Tree X V N S t) (e : Nat) (hb : b.Within e) :
    ∀ d, b.Within (e + d) := by
  induction hb with
  | done n s q => exact fun d => Malleable.Tree.Within.done n s _
  | query x next q _ ih =>
    intro d
    rw [Nat.add_right_comm]
    exact Malleable.Tree.Within.query x next _ fun v => ih v d
  | request i n next q _ ih =>
    exact fun d => Malleable.Tree.Within.request i n next _ fun s => ih s d

theorem SimTree.toBase_within (f : α → Malleable.Tree X V N S t) (e : Nat)
    (hf : ∀ out, (f out).Within e) (s : SimTree X V N S t α) (q : Nat) (h : s.Within q) :
    (s.toBase f).Within (q + e) := by
  induction h with
  | done out q =>
    rw [Nat.add_comm]
    exact tree_within_add _ e (hf out) q
  | query x next q _ ih =>
    rw [Nat.add_right_comm]
    exact Malleable.Tree.Within.query x _ _ fun v => ih v
  | request i n next q _ ih =>
    exact Malleable.Tree.Within.request i n _ _ fun s => ih s

namespace Construction
variable (c : Construction X V K P N S t W G)

/-- The tree of `B₁` makes at most the queries to `H` of the adversary plus those of the
    simulator. -/
theorem simTree_within [DecidableEq M] [DecidableEq R] (chal : M × R → W) (ρ : R)
    (s : SimTree X V N S t (G × W)) (a : Tree X V M R W G) (Qh Qs : Nat)
    (ha : a.HashWithin Qh) (hs : s.Within Qs) : (c.simTree chal ρ s a).Within (Qh + Qs) := by
  refine Strategy.toBase_within chal _ Move.HashWithin Qs ?_ a Qh ha
  intro out q hout
  cases out with
  | output m ρ' g => exact Malleable.Tree.Within.done _ _ _
  | request m next =>
    rw [Nat.add_comm]
    refine SimTree.toBase_within _ q (fun o => ?_) s Qs hs
    exact Strategy.toBase_within _ _ (fun _ _ => True) 0
      (fun _ _ _ => Malleable.Tree.Within.done _ _ _) _ q (hout _)

/-- The tree of `B₂` makes at most the queries to `H` of the adversary. -/
theorem botTree_within (chal : M × R → W) (a : Tree X V M R W G) (Qh : Nat)
    (ha : a.HashWithin Qh) : (c.botTree chal a).Within Qh := by
  refine Strategy.toBase_within chal _ Move.HashWithin 0 ?_ a Qh ha
  intro out q hout
  cases out with
  | output m ρ' g => exact Malleable.Tree.Within.done _ _ _
  | request m next =>
    exact Strategy.toBase_within _ _ (fun _ _ => True) 0
      (fun _ _ _ => Malleable.Tree.Within.done _ _ _) _ q (hout _)

variable [Fintype M] [Fintype R] [DecidableEq M] [DecidableEq R] [SampleableType W]

/-- `B₁` makes at most `Qh + Qs` queries to `H` when the adversary makes at most `Qh` and
    the simulator at most `Qs`. -/
theorem simReduction_within [SampleableType R] (sim : Simulator X V P N S t G W)
    (adv : Adversary X V P M R W G) (Qh Qs : Nat)
    (hadv : ∀ p, ∀ a ∈ support (adv p), a.HashWithin Qh)
    (hsim : ∀ p, ∀ s ∈ support (sim p), s.Within Qs) :
    ∀ p, ∀ b ∈ support (c.simReduction sim adv p), b.Within (Qh + Qs) := by
  intro p b hb
  simp only [simReduction, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hb
  obtain ⟨a, ha, chal, -, ρ, -, s, hs, rfl⟩ := hb
  exact c.simTree_within chal ρ s a Qh Qs (hadv p a ha) (hsim p s hs)

/-- `B₂` makes at most `Qh` queries to `H` when the adversary makes at most `Qh`. -/
theorem botReduction_within (adv : Adversary X V P M R W G) (Qh : Nat)
    (hadv : ∀ p, ∀ a ∈ support (adv p), a.HashWithin Qh) :
    ∀ p, ∀ b ∈ support (c.botReduction adv p), b.Within Qh := by
  intro p b hb
  simp only [botReduction, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hb
  obtain ⟨a, ha, chal, -, rfl⟩ := hb
  exact c.botTree_within chal a Qh (hadv p a ha)

end Construction
end Introspection.Script
