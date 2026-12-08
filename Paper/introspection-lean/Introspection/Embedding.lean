import Introspection.Transcript
import Introspection.BaseGame

namespace Introspection.Embedding
open Protocol Transcript BaseGame

/-- The simulator knows the completed signatures in the other slots. The hole
    in the vector is filled exclusively with the challenger's reply. -/
def fill [DecidableEq (Fin k)] (i : Fin k) (other : Fin k → N × S) (p : N × S) :
    List (N × S) := List.ofFn (Function.update other i p)

theorem fill_self (i : Fin k) (vec : Fin k → N × S) :
    fill i vec (vec i) = List.ofFn vec := by simp [fill]

/-- The caller can build the plan with just the keys for the other slots,
    their signatures, the challenge nonce, and the simulated puzzle table. -/
def plan [DecidableEq M] [DecidableEq S] (base : M × S → Bool) (adv : Adversary M N S)
    (i : Fin k) (wanted : Option N) (other : Fin k → N × S) : SlotPlan N S :=
  let pre := observe adv base
  match pre.1 with
  | .finish c => ⟨pre.2.map Prod.snd,none,fun _ => ([],c.2[i.val]?)⟩
  | .request m next =>
    ⟨pre.2.map Prod.snd,wanted,fun issued =>
      let reply := issued.map (fill i other)
      let post := observe (next reply) (overlay base m reply)
      (post.2.map Prod.snd,post.1.2[i.val]?)⟩

/-- Replacing the dummy value at the challenge index has no effect on a plan.
    In particular construction of the plan never requires a challenge signature. -/
theorem hole_irrelevant [DecidableEq M] [DecidableEq S] (base : M × S → Bool)
    (adv : Adversary M N S) (i : Fin k) (wanted : Option N) (other other' : Fin k → N × S)
    (ho : ∀ j, j ≠ i → other j = other' j) : plan base adv i wanted other = plan base adv i wanted other' := by
  have hf : fill i other = fill i other' := by
    funext p; unfold fill
    congr 1; funext j
    by_cases h : j = i <;> simp_all
  simp [plan,hf]

/-- Exact equality between the extracted slot view and the full adversary
    transcript, expressed for an arbitrary fixed global reply. -/
def logWith [DecidableEq M] [DecidableEq S] (base : M × S → Bool)
    (adv : Adversary M N S) (r : Reply N S) : Log M N S :=
  let pre := observe adv base
  match pre.1 with
  | .finish c => ⟨pre.2,none,none,[],c⟩
  | .request m next =>
    let post := observe (next r) (overlay base m r)
    ⟨pre.2,some m,r,post.2,post.1⟩

theorem logWith_sim [DecidableEq M] [DecidableEq S] (base : M × S → Bool)
    (adv : Adversary M N S) (slots : List (List (Attempt N S))) :
    logWith base adv (sign slots).virtualRun.1 = run base slots adv := by
  rfl

theorem plan_correct [DecidableEq M] [DecidableEq S] (base : M × S → Bool)
    (adv : Adversary M N S) (i : Fin k) (wanted : Option N) (other : Fin k → N × S)
    (oracle : N → S) :
    let r := (wanted.map (fun n => (n,oracle n))).map (fill i other)
    ((plan base adv i wanted other).view oracle) = atSlot (logWith base adv r) i.val := by
  cases hp : (observe adv base).1 with
  | finish c => simp [plan,hp,logWith,atSlot,SlotPlan.view]
  | request m next =>
    cases wanted <;> simp [plan,hp,logWith,atSlot,SlotPlan.view,fill]

end Introspection.Embedding
