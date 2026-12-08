import Introspection.Independent
import Mathlib.Data.Fin.Tuple.Basic

namespace Introspection.Products
open OracleComp OracleSpec Independent

/-- Independent samples with possibly different laws in each coordinate. -/
def seq : (n : Nat) → (Fin n → ProbComp A) → ProbComp (Fin n → A)
  | 0,_ => pure Fin.elim0
  | n+1,g => do
    let x ← g 0
    let xs ← seq n (fun i => g i.succ)
    return Fin.cons x xs

theorem const_seq (u : ProbComp A) (n : Nat) : seq n (fun _ => u) = draws u n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [seq,draws,ih]

theorem seq_map (g : Fin n → ProbComp A) (h : Fin n → A → Z) (f : (Fin n → Z) → ProbComp X) :
    (seq n g >>= fun v => f (fun i => h i (v i))) =ᵈ
      seq n (fun i => h i <$> g i) >>= f := by
  induction n with
  | zero =>
    simp only [seq,pure_bind]
    have eq : (fun (i : Fin 0) => h i (Fin.elim0 i)) = Fin.elim0 := by funext i; exact Fin.elim0 i
    rw [eq]
  | succ n ih =>
    simp only [seq,bind_map_left,bind_assoc,pure_bind]
    apply EvalDistEq.bind_right
    intro a
    have he (v : Fin n → A) :
        (fun i => h i ((Fin.cons a v : Fin (n+1) → A) i)) = Fin.cons (h 0 a) (fun j => h j.succ (v j)) := by
      funext i; cases i using Fin.cases <;> rfl
    simp_rw [he]
    exact ih (fun i => g i.succ) (fun i => h i.succ) (fun v => f (Fin.cons (h 0 a) v))

theorem congr_seq (g g' : Fin n → ProbComp A) (eq : ∀ i, g i =ᵈ g' i) :
    seq n g =ᵈ seq n g' := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [seq]
    refine ((eq 0).bind_left _).trans ?_
    apply EvalDistEq.bind_right
    intro a
    exact (ih _ _ (fun i => eq i.succ)).bind_left _

/-- Every coordinate other than the distinguished one is freshly sampled.
    This computation uses no data from the missing coordinate. -/
def hole : (n : Nat) → Fin n → (Fin n → ProbComp A) → ProbComp (A → Fin n → A)
  | 0,i,_ => Fin.elim0 i
  | n+1,i,g => Fin.cases
    (do let xs ← seq n (fun j => g j.succ); pure (fun x => Fin.cons x xs))
    (fun j => do
      let a ← g 0
      let rest ← hole n j (fun l => g l.succ)
      pure (fun x => Fin.cons a (rest x))) i

theorem split (g : Fin n → ProbComp A) (i : Fin n) (f : (Fin n → A) → ProbComp X) :
    (seq n g >>= f) =ᵈ (g i >>= fun x => hole n i g >>= fun fill => f (fill x)) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => simp only [seq,hole,Fin.cases_zero,bind_assoc,pure_bind]; rfl
    | succ j =>
      simp only [seq,hole,Fin.cases_succ,bind_assoc,pure_bind]
      refine (EvalDistEq.bind_right (g 0) (fun a => ih (fun l => g l.succ) j (fun v => f (Fin.cons a v)))).trans ?_
      exact OracleComp.EvalDistEq.bind_bind_swap _ _ _

theorem hole_valid (g : Fin n → ProbComp A) (i : Fin n) (fill : A → Fin n → A)
    (h : fill ∈ support (hole n i g)) :
    (∀ a, fill a i = a) ∧ ∀ a b j, j ≠ i → fill a j = fill b j := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      simp only [hole,Fin.cases_zero,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at h
      obtain ⟨v,_,rfl⟩ := h
      refine ⟨fun _ => rfl,fun a b j hj => ?_⟩
      cases j using Fin.cases with
      | zero => contradiction
      | succ j => rfl
    | succ j =>
      simp only [hole,Fin.cases_succ,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at h
      obtain ⟨a,_,rest,hr,rfl⟩ := h
      obtain ⟨self,away⟩ := ih _ _ _ hr
      refine ⟨self,fun x y l hl => ?_⟩
      cases l using Fin.cases with
      | zero => rfl
      | succ l => exact away x y l (fun he => hl (congrArg Fin.succ he))

/-- Defer independent conditional draws until every first-stage input is known. -/
theorem defer_seq (g : Fin n → ProbComp A) (h : Fin n → A → ProbComp Z)
    (f : (Fin n → A × Z) → ProbComp X) :
    (seq n (fun i => do let a ← g i; let z ← h i a; return (a,z)) >>= f) =ᵈ
      (seq n g >>= fun as => seq n (fun i => h i (as i)) >>= fun zs =>
        f (fun i => (as i,zs i))) := by
  induction n with
  | zero =>
    simp only [seq,pure_bind]
    have eq : (Fin.elim0 : Fin 0 → A × Z) = (fun i => (i.elim0,i.elim0)) := by funext i; exact Fin.elim0 i
    rw [eq]
  | succ n ih =>
    simp only [seq,bind_assoc,pure_bind,Fin.cons_zero,Fin.cons_succ]
    apply EvalDistEq.bind_right
    intro a
    let tail := fun i : Fin n => g i.succ
    let rest := fun i : Fin n => h i.succ
    have eq (z : Z) (as : Fin n → A) (zs : Fin n → Z) :
        Fin.cons (a,z) (fun i => (as i,zs i)) =
          (fun i => ((Fin.cons a as : Fin (n+1) → A) i,(Fin.cons z zs : Fin (n+1) → Z) i)) := by
      funext i; cases i using Fin.cases <;> rfl
    refine (EvalDistEq.bind_right (h 0 a) (fun z => ih tail rest (fun vs => f (Fin.cons (a,z) vs)))).trans ?_
    simp_rw [eq]
    exact OracleComp.EvalDistEq.bind_bind_swap _ _ _

end Introspection.Products
