import Introspection.Collision

namespace Introspection.Independent
open OracleComp OracleSpec Collision
open scoped ENNReal

/-- Independent samples written in an indexed vector. -/
def draws (sample : ProbComp A) : (n : Nat) → ProbComp (Fin n → A)
  | 0 => pure Fin.elim0
  | n+1 => do
    let a ← sample
    let tail ← draws sample n
    return Fin.cons a tail

theorem first_marginal (sample : ProbComp A) (i : Fin n) (observe : A → ProbComp Z) :
    (draws sample n >>= fun v => observe (v i)) =ᵈ sample >>= observe := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      simp only [draws,bind_assoc,pure_bind,Fin.cons_zero]
      apply EvalDistEq.bind_right
      intro a
      exact OracleComp.EvalDistEq.bind_const _ _
    | succ i =>
      simp only [draws,bind_assoc,pure_bind,Fin.cons_succ]
      exact (OracleComp.EvalDistEq.bind_const _ _).trans (ih i)

theorem pair_marginal (sample : ProbComp A) (i j : Fin n) (h : i ≠ j)
    (observe : A → A → ProbComp Z) :
    (draws sample n >>= fun v => observe (v i) (v j)) =ᵈ
      sample >>= fun x => sample >>= fun y => observe x y := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => contradiction
      | succ j =>
        simp only [draws,bind_assoc,pure_bind,Fin.cons_zero,Fin.cons_succ]
        exact EvalDistEq.bind_right sample (fun a => first_marginal sample j (observe a))
    | succ i =>
      cases j using Fin.cases with
      | zero =>
        simp only [draws,bind_assoc,pure_bind,Fin.cons_zero,Fin.cons_succ]
        exact (EvalDistEq.bind_right sample (fun b => first_marginal sample i (fun a => observe a b))).trans
          (OracleComp.EvalDistEq.bind_bind_swap _ _ _)
      | succ j =>
        simp only [draws,bind_assoc,pure_bind,Fin.cons_succ]
        exact (OracleComp.EvalDistEq.bind_const _ _).trans (ih i j (fun he => h (congrArg Fin.succ he)))

def one [SampleableType N] (scheme : Scheme K P N S) (key : K) : ProbComp (N × S) := do
  let n ← $ᵗ N
  let s ← scheme.sign key n
  return (n,s)

def slot [SampleableType N] (scheme : Scheme K P N S) (B : Nat) :
    ProbComp (K × (Fin B → N × S)) := do
  let key ← scheme.keygen
  let v ← draws (one scheme key) B
  return (key,v)

def bank [SampleableType N] (scheme : Scheme K P N S) (k B : Nat) :=
  draws (slot scheme B) k

theorem same_law [SampleableType N] [DecidableEq S] (scheme : Scheme K P N S)
    (i : Fin k) (t u : Fin B) (h : t ≠ u) :
    ((bank scheme k B) >>= fun v => pure (decide (((v i).2 u).2 = ((v i).2 t).2))) =ᵈ
      samePrefix scheme >>= ghost scheme := by
  refine (first_marginal (slot scheme B) i (fun z => pure (decide ((z.2 u).2 = (z.2 t).2)))).trans ?_
  simp only [slot,samePrefix,first,bind_assoc,pure_bind,bind_map_left]
  apply EvalDistEq.bind_right
  intro key
  refine (pair_marginal (one scheme key) t u h
    (fun a b => pure (decide (b.2 = a.2)))).trans ?_
  simp only [one,ghost,bind_assoc,pure_bind,map_eq_pure_bind]
  rfl

theorem cross_law [SampleableType N] [DecidableEq S] (scheme : Scheme K P N S)
    (i j : Fin k) (t u : Fin B) (h : i ≠ j) :
    ((bank scheme k B) >>= fun v => pure (decide (((v i).2 t).2 = ((v j).2 u).2))) =ᵈ
      crossPrefix scheme >>= ghost scheme := by
  refine (pair_marginal (slot scheme B) i j h (fun x y => pure (decide ((x.2 t).2 = (y.2 u).2)))).trans ?_
  simp only [slot,crossPrefix,first,bind_assoc,pure_bind,ghost,map_eq_pure_bind]
  apply EvalDistEq.bind_right
  intro key
  let obs (a : N × S) (otherKey : K) : ProbComp Bool := do
    let v ← draws (one scheme otherKey) B
    return decide (a.2 = (v u).2)
  refine (first_marginal (one scheme key) t (fun a => scheme.keygen >>= obs a)).trans ?_
  refine (OracleComp.EvalDistEq.bind_bind_swap (one scheme key) scheme.keygen obs).trans ?_
  apply EvalDistEq.bind_right
  intro otherKey
  refine (OracleComp.EvalDistEq.bind_bind_swap (one scheme key) (draws (one scheme otherKey) B)
    (fun a v => pure (decide (a.2 = (v u).2)))).trans ?_
  refine (first_marginal (one scheme otherKey) u
    (fun b => one scheme key >>= fun a => pure (decide (a.2 = b.2)))).trans ?_
  simp only [one,bind_assoc,pure_bind]
  rfl

end Introspection.Independent
