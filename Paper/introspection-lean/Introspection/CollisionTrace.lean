import Introspection.Sampled
import Mathlib.Data.List.OfFn

namespace Introspection.CollisionTrace
open Tapes CollisionBound OracleComp
open scoped ENNReal

def stop : List Bool → Stop
  | [] => ⟨false,0⟩
  | true :: _ => ⟨true,1⟩
  | false :: xs => advance (stop xs)

theorem stop_le (xs : List Bool) : (stop xs).length ≤ xs.length := by
  induction xs with
  | nil => simp [stop]
  | cons b bs ih => cases b <;> simp [stop,advance,ih]

abbrev traced (xs : List (Attempt N S)) := (scanSlot xs).virtualRun.2
abbrev profile (xs : List (Attempt N S)) := stop (xs.map Attempt.coin)

theorem scan_take (xs : List (Attempt N S)) : traced xs = xs.take (profile xs).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hb : x.coin <;> simp [traced,scanSlot,SignTree.virtualRun,profile,stop,advance,hb] at * <;>
      exact ih

theorem marked_only_last (xs : List (Attempt N S)) (j : Nat) (hj : j < (profile xs).length)
    (hcoin : (xs[j]'(lt_of_lt_of_le hj (by simpa using stop_le (xs.map Attempt.coin)))).coin = true) :
    (profile xs).marked = true ∧ j = (profile xs).length-1 := by
  induction xs generalizing j with
  | nil => simp [profile,stop] at hj
  | cons x xs ih =>
    cases hb : x.coin with
    | true =>
      simp [profile,stop,hb] at hj ⊢
      omega
    | false =>
      simp [profile,stop,advance,hb] at hj ⊢
      cases j with
      | zero => simp [hb] at hcoin
      | succ j =>
        have hjt : j < (profile xs).length := by exact hj
        obtain ⟨hm,hl⟩ := ih j hjt hcoin
        change (profile xs).marked = true ∧ j+1 = (profile xs).length
        exact ⟨hm,by omega⟩

theorem subtrace (slots : List (List (Attempt N S))) :
    (sign slots).virtualRun.2.Sublist (slots.flatMap traced) := by
  induction slots with
  | nil => simp [sign,SignTree.virtualRun]
  | cons x xs ih =>
    simp only [sign,virtual_bind,List.flatMap_cons]
    cases h : (scanSlot x).virtualRun.1 with
    | none => simp [h,SignTree.virtualRun,traced]
    | some p =>
      simp only [h,virtual_bind,SignTree.virtualRun,List.append_nil]
      exact ih.append_left _

/-- The schedule may still contain later slots after a public timeout. Every
    actual collision belongs to its within-slot or across-slot event. -/
theorem covered (hB : 0 < B) (b : Fin k → K × (Fin B → N × S))
    (coins : Fin k → Fin B → Bool) :
    let slot := fun i => List.ofFn fun t => Attempt.mk ((b i).2 t).1 ((b i).2 t).2 (coins i t)
    let st := fun i => stop (List.ofFn (coins i))
    ¬ NoColl (sign (List.ofFn slot)).virtualRun.2 → collision (sigAt hB) st b := by
  dsimp only
  let slot (i : Fin k) := List.ofFn fun t => Attempt.mk ((b i).2 t).1 ((b i).2 t).2 (coins i t)
  let st (i : Fin k) := stop (List.ofFn (coins i))
  have prof (i : Fin k) : profile (slot i) = st i := by simp [profile,slot,st,List.map_ofFn,Function.comp_def]
  have len (i : Fin k) : (st i).length ≤ B := by simpa [st] using stop_le (List.ofFn (coins i))
  have lens (i : Fin k) : (traced (slot i)).length = (st i).length := by
    simp [scan_take,prof,slot,Nat.min_eq_left (len i)]
  have lookup (i : Fin k) (j : Nat) (hj : j < (traced (slot i)).length) :
      (traced (slot i))[j] =
        Attempt.mk ((b i).2 ⟨j,lt_of_lt_of_le (lens i ▸ hj) (len i)⟩).1
          (sigAt hB b i j) (coins i ⟨j,lt_of_lt_of_le (lens i ▸ hj) (len i)⟩) := by
    have hB' : j < B := lt_of_lt_of_le (lens i ▸ hj) (len i)
    simp [scan_take,slot,sigAt,hB']
  have last (i : Fin k) (j : Nat) (hj : j < (traced (slot i)).length)
      (hc : ((traced (slot i))[j]).coin = true) :
      (st i).marked = true ∧ j = (st i).length-1 := by
    have hj' : j < (profile (slot i)).length := by simpa [prof,lens] using hj
    rw [← prof i]
    apply marked_only_last (slot i) j hj'
    simpa only [scan_take,List.getElem_take] using hc
  intro hbad
  by_contra hn
  apply hbad
  apply List.Pairwise.sublist (subtrace _)
  apply List.pairwise_flatMap.mpr
  constructor
  · intro xs hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    apply List.pairwise_iff_getElem.mpr
    intro t u ht hu htu he
    change (traced (slot i))[t].sig = (traced (slot i))[u].sig at he
    have eq := he
    rw [lookup i t ht,lookup i u hu] at eq
    have ht' := lens i ▸ ht
    have hu' := lens i ▸ hu
    have tf : ((traced (slot i))[t]).coin = false := by
      cases hv : ((traced (slot i))[t]).coin with
      | false => rfl
      | true => obtain ⟨_,hp⟩ := last i t ht hv; omega
    refine ⟨tf,?_⟩
    cases hv : ((traced (slot i))[u]).coin with
    | false => rfl
    | true =>
      obtain ⟨hm,hl⟩ := last i u hu hv
      exact False.elim (hn (Or.inl ⟨i,Finset.mem_univ _,hm,t,Finset.mem_range.mpr (hl ▸ htu),hl ▸ eq.symm⟩))
  · apply List.pairwise_ofFn.mpr
    intro i j hij x hx y hy he
    obtain ⟨t,ht,rfl⟩ := List.mem_iff_getElem.mp hx
    obtain ⟨u,hu,rfl⟩ := List.mem_iff_getElem.mp hy
    change (traced (slot i))[t].sig = (traced (slot j))[u].sig at he
    have eq := he
    rw [lookup i t ht,lookup j u hu] at eq
    have left (a b' : Fin k) (x y : Nat) (ha : x < (traced (slot a)).length)
        (hb : y < (traced (slot b')).length) (hne : a ≠ b')
        (heq : sigAt hB b a x = sigAt hB b b' y) : ((traced (slot a))[x]).coin = false := by
      cases hc : ((traced (slot a))[x]).coin with
      | false => rfl
      | true =>
        obtain ⟨hm,hl⟩ := last a x ha hc
        exact False.elim (hn (Or.inr ⟨b',Finset.mem_univ _,a,Finset.mem_erase_of_ne_of_mem hne
          (Finset.mem_univ _),hm,y,Finset.mem_range.mpr (lens b' ▸ hb),hl ▸ heq⟩))
    exact ⟨left _ _ _ _ ht hu (ne_of_lt hij) eq,left _ _ _ _ hu ht (ne_of_gt hij) eq.symm⟩

end Introspection.CollisionTrace
