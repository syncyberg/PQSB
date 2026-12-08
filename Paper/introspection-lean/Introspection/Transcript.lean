import Introspection.Protocol
import Introspection.Online

namespace Introspection.Transcript
open Protocol

structure Log (M N S : Type) where
  before : List (M × S)
  request : Option M
  released : Reply N S
  after : List (M × S)
  output : Candidate M N S

def run [DecidableEq M] [DecidableEq S] (base : M × S → Bool)
    (slots : List (List (Attempt N S))) (adv : Adversary M N S) : Log M N S :=
  let pre := observe adv base
  match pre.1 with
  | .finish c => ⟨pre.2,none,none,[],c⟩
  | .request m next =>
    let r := (sign slots).virtualRun.1
    let post := observe (next r) (overlay base m r)
    ⟨pre.2,some m,r,post.2,post.1⟩

def atSlot (log : Log M N S) (i : Nat) : View N S :=
  ⟨log.before.map Prod.snd,log.released.bind (fun ps => ps[i]?),
    log.after.map Prod.snd, log.output.2[i]?⟩

theorem trace_origin (slots : List (List (Attempt N S))) (a : Attempt N S)
    (ha : a ∈ (sign slots).virtualRun.2) :
    ∃ slot ∈ slots, a ∈ (scanSlot slot).virtualRun.2 := by
  induction slots with
  | nil => simp [sign,SignTree.virtualRun] at ha
  | cons slot slots ih =>
    simp only [sign, virtual_bind] at ha
    rcases List.mem_append.mp ha with hs | hs
    · exact ⟨slot,List.mem_cons_self,hs⟩
    · cases h : (scanSlot slot).virtualRun.1 with
      | none => simp [h,SignTree.virtualRun] at hs
      | some v =>
        simp only [h, virtual_bind,SignTree.virtualRun,List.append_nil] at hs
        obtain ⟨s,hin,h'⟩ := ih hs
        exact ⟨s,List.mem_cons_of_mem _ hin,h'⟩

theorem unreleased_of_undisclosed [DecidableEq S] (r : Reply N S) (i : Nat) (p : N × S)
    (h : disclosed r p.2 ≠ true) : r.bind (fun ps => ps[i]?) ≠ some p := by
  intro he
  cases r with
  | none => simp at he
  | some v =>
    apply h
    have hm := List.mem_of_getElem? (show v[i]? = some p from he)
    simpa [disclosed] using (show ∃ a, (a,p.2) ∈ v from ⟨p.1,hm⟩)

/-- Every problematic public query witnesses the extractor's actual predicate
    for some challenge slot. Only retained nonce lists are needed. -/
theorem good_of_no_slot_hit [DecidableEq M] [DecidableEq S]
    (base : M × S → Bool) (slots : Fin k → List (Attempt N S))
    (verify : Fin k → N → S → Bool) (adv : Adversary M N S)
    (correct : ∀ i (a : Attempt N S), a ∈ (scanSlot (slots i)).virtualRun.2 →
      verify i a.nonce a.sig = true)
    (hc : NoColl (sign (List.ofFn slots)).virtualRun.2)
    (nohit : ∀ i : Fin k, ¬ HitOrFresh (verify i)
      ((scanSlot (slots i)).virtualRun.2.map Attempt.nonce)
      (atSlot (run base (List.ofFn slots) adv) i.val)) :
    goodTranscript base (List.ofFn slots) adv := by
  unfold goodTranscript
  cases hp : (observe adv base).1 with
  | finish c => simp only [hp]
  | request m next =>
    simp only [hp]
    refine ⟨hc,?_,?_⟩
    · intro a ha hin
      obtain ⟨s,hs,hsa⟩ := trace_origin _ a ha
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hs
      apply nohit i
      left
      refine ⟨a.nonce,List.mem_map.mpr ⟨a,hsa,rfl⟩,a.sig,?_,correct _ _ hsa⟩
      simp only [atSlot,run,hp]
      exact List.mem_map.mpr ⟨(m,a.sig),hin,rfl⟩
    · intro x hx hm a ha he
      by_contra hd
      obtain ⟨s,hs,hsa⟩ := trace_origin _ a ha
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hs
      apply nohit i
      right; left
      refine ⟨a.nonce,List.mem_map.mpr ⟨a,hsa,rfl⟩,a.sig,?_,correct _ _ hsa,?_⟩
      · simp only [atSlot,run,hp]
        exact List.mem_map.mpr ⟨x,hx,he.symm⟩
      · simp only [atSlot,run,hp]
        apply unreleased_of_undisclosed
        simpa only [he] using hd

end Introspection.Transcript
