import Introspection.Products
import Introspection.Embedding
import Introspection.Sampled

namespace Introspection.SlotSummary
open OracleComp OracleSpec Protocol Transcript Collision Independent Products BaseGame
open scoped ENNReal

structure Info (P N S : Type) where
  pk : P
  nonces : List N
  marked : Option (N × S)

def first : (B : Nat) → (Fin B → Bool) → Option (Fin B)
  | 0,_ => none
  | B+1,marks => if marks 0 then some 0 else (first B (fun j => marks j.succ)).map Fin.succ

def retained : (B : Nat) → (Fin B → Bool) → (Fin B → N) → List N
  | 0,_,_ => []
  | B+1,m,n => n 0 :: (if m 0 then [] else retained B (fun j => m j.succ) (fun j => n j.succ))

def attempts (marks : Fin B → Bool) (v : Fin B → N × S) :=
  List.ofFn fun t => Attempt.mk (v t).1 (v t).2 (marks t)

theorem scan (marks : Fin B → Bool) (v : Fin B → N × S) :
    (scanSlot (attempts marks v)).virtualRun.1 = (first B marks).map v ∧
    ((scanSlot (attempts marks v)).virtualRun.2.map Attempt.nonce) =
      retained B marks (fun t => (v t).1) := by
  induction B with
  | zero => simp [attempts,scanSlot,SignTree.virtualRun,first,retained]
  | succ B ih =>
    have h := ih (fun j => marks j.succ) (fun j => v j.succ)
    unfold attempts at h ⊢
    rw [List.ofFn_succ]
    cases hm : marks 0 <;>
      simp [scanSlot,SignTree.virtualRun,first,retained,hm,h.1,h.2,Function.comp_def]

def combine : List (Option X) → Option (List X)
  | [] => some []
  | r :: rs => r.bind fun x => (combine rs).map (x :: ·)

theorem signing (xs : List (List (Attempt N S))) :
    (sign xs).virtualRun.1 = combine (xs.map (fun slot => (scanSlot slot).virtualRun.1)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : (scanSlot x).virtualRun.1 <;> simp [sign,virtual_bind,combine,h,SignTree.virtualRun,ih]

theorem combine_eq {f : Fin k → Option X} (a : Fin k → X) :
    combine (List.ofFn f) = some (List.ofFn a) ↔ ∀ i, f i = some (a i) := by
  induction k with
  | zero => simp [combine]
  | succ k ih =>
    simp only [List.ofFn_succ,combine,Fin.forall_fin_succ]
    cases h : f 0 with
    | none => simp
    | some x =>
      specialize ih (f := fun j => f j.succ) (fun j => a j.succ)
      cases hr : combine (List.ofFn (fun j => f j.succ)) with
      | none => simp [hr] at ih ⊢; tauto
      | some xs => simp [hr] at ih ⊢; tauto

theorem combine_none {f : Fin k → Option X} (i : Fin k) (h : f i = none) :
    combine (List.ofFn f) = none := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    rw [List.ofFn_succ,combine]
    cases i using Fin.cases with
    | zero => simp [h]
    | succ i => cases f 0 <;> simp [ih (f := fun j => f j.succ) i h]

def project (scheme : Scheme K P N S) (m : Fin B → Bool) (z : K × (Fin B → N × S)) : Info P N S :=
  ⟨scheme.pk z.1,retained B m (fun t => (z.2 t).1),(first B m).map z.2⟩

def event [DecidableEq M] [DecidableEq S] (v : P → N → S → Bool) (i : Fin k)
    (parts : Fin k → Info P N S) (a : Adversary M N S) (base : M × S → Bool) :=
  HitOrFresh (v (parts i).pk) (parts i).nonces (atSlot
    (Embedding.logWith base a (combine (List.ofFn fun j => (parts j).marked))) i.val)

theorem event_correct [DecidableEq M] [DecidableEq S] [NeZero D] (scheme : Scheme K P N S)
    (b : Fin k → K × (Fin B → N × S)) (m : Fin k → Fin B → Fin D) (g : M → S → Fin D)
    (a : Adversary M N S) (i : Fin k) :
    let w := Sampled.prepare scheme b m g a
    HitOrFresh (scheme.verify (w.keys i)) ((scanSlot (w.attempts i)).virtualRun.2.map Attempt.nonce)
      (atSlot w.trace i.val) ↔ event scheme.verify i (fun j => project scheme (fun t => decide (m j t = 0)) (b j)) a w.background := by
  let coins (j : Fin k) (t : Fin B) := decide (m j t = 0)
  let slots (j : Fin k) := attempts (coins j) (b j).2
  have eq : (sign (List.ofFn slots)).virtualRun.1 =
      combine (List.ofFn fun j => (first B (coins j)).map (b j).2) := by
    rw [signing,List.map_ofFn]
    congr 2
    funext j; exact (scan _ _).1
  dsimp only
  unfold event
  unfold Security.Execution.trace
  rw [← Embedding.logWith_sim]
  change HitOrFresh _ ((scanSlot (attempts (coins i) (b i).2)).virtualRun.2.map Attempt.nonce)
    (atSlot (Embedding.logWith _ a (sign (List.ofFn slots)).virtualRun.1) i.val) ↔ _
  rw [(scan _ _).2,eq]
  rfl

end Introspection.SlotSummary
