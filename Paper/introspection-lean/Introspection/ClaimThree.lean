import Introspection.Challenge

namespace Introspection.ClaimThree
open OracleComp OracleSpec Protocol Collision Independent Products SlotSummary PublicSampling BaseGame
open Challenge Sampled Security
open scoped ENNReal

variable {K P M N S : Type} {k B D : Nat} [NeZero D] [SampleableType N]
variable [Fintype M] [Fintype S] [Nonempty M] [Nonempty S] [DecidableEq M] [DecidableEq S] [DecidableEq N]
abbrev Marks (k B D : Nat) := Fin k → Fin B → Fin D

def coins (m : Marks k B D) (i : Fin k) (t : Fin B) := decide (m i t = 0)
def bg (g : M → S → Fin D) (x : M × S) := decide (g x.1 x.2 = 0)

noncomputable def observation (scheme : Scheme K P N S) (i : Fin k)
    (parts : Fin k → Info P N S) (a : Adversary M N S) (g : M → S → Fin D) : Bool := by
  classical exact decide (event scheme.verify i parts a (bg g))

noncomputable def watch (scheme : Scheme K P N S) (client : AdversaryGen P M N S k) (i : Fin k)
    (parts : Fin k → Info P N S) : ProbComp Bool := do
  let a ← client (fun j => (parts j).pk)
  let g ← $ᵗ (M → S → Fin D)
  return observation scheme i parts a g

noncomputable def tailSetup (scheme : Scheme K P N S) (client : AdversaryGen P M N S k)
    (ms : Marks k B D) (i : Fin k) (pk : P) (ns : Fin B → N) (fallback : N × S) :
    ProbComp (List N × SlotPlan N S) := do
  let gen := fun j => generate scheme (coins ms j)
  let fill ← hole k i gen
  let kept := retained B (coins ms i) ns
  let parts := makeParts fill pk kept
  let a ← client (fun j => (parts none j).pk)
  let g ← $ᵗ (M → S → Fin D)
  let n := (first B (coins ms i)).map ns
  return (kept,makePlan i parts n fallback a (bg g))

noncomputable def fixedSetup (scheme : Scheme K P N S) (client : AdversaryGen P M N S k)
    (ms : Marks k B D) (i : Fin k) (fallback : N × S) (pk : P) :=
  draws ($ᵗ N) B >>= fun ns => tailSetup scheme client ms i pk ns fallback

theorem at_nonce (scheme : Scheme K P N S) (client : AdversaryGen P M N S k)
    (ms : Marks k B D) (i : Fin k) (fallback : N × S) (key : K) (ns : Fin B → N) :
    let m := coins ms
    let gen := fun j => generate scheme (m j)
    let kept := retained B (m i) ns
    (selected scheme key ns (first B (m i)) >>= fun r =>
      hole k i gen >>= fun fill => watch (D := D) scheme client i (fill ⟨scheme.pk key,kept,r⟩)) =ᵈ
    (tailSetup scheme client ms i (scheme.pk key) ns fallback >>= fun z => reference scheme key z.1 z.2) := by
  classical
  dsimp only
  let m := coins ms
  let gen := fun j => generate scheme (m j)
  let kept := retained B (m i) ns
  let n := (first B (m i)).map ns
  let draw := drawReply scheme key fallback.2 n
  rw [selected_draw scheme key ns _ fallback.2]
  refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
  simp only [tailSetup,bind_assoc,pure_bind]
  apply OracleComp.EvalDistEq.bind_congr_of_support
  intro fill hfill
  let parts := makeParts fill (scheme.pk key) kept
  have good : Sound i parts (scheme.pk key) kept := sound_of_hole gen i fill hfill _ _
  have watch_eq (s : S) :
      watch (D := D) scheme client i (parts (n.map fun x => (x,s))) =
        (client (fun j => (parts none j).pk) >>= fun a =>
          ($ᵗ (M → S → Fin D)) >>= fun g =>
            pure (observation scheme i (parts (n.map fun x => (x,s))) a g)) := by
    unfold watch; rw [public_eq good]
  change (draw >>= fun s => watch (D := D) scheme client i (parts (n.map fun x => (x,s)))) =ᵈ _
  simp_rw [watch_eq]
  refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
  apply EvalDistEq.bind_right
  intro a
  refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
  apply EvalDistEq.bind_right
  intro g
  let p := makePlan i parts n fallback a (bg g)
  refine EvalDistEq.trans ?_ (reference_draw scheme key kept p n fallback.2 (nonce _ _ _ _ _ _)).symm
  rw [map_eq_pure_bind]
  apply EvalDistEq.bind_right
  intro s
  have he := test good n fallback a (bg g) scheme.verify s
  have eq : (extract (scheme.verify (scheme.pk key)) kept (p.view fun _ => s)).isSome =
      observation scheme i (parts (n.map fun x => (x,s))) a g := by
    apply Bool.eq_iff_iff.mpr
    simpa only [observation,decide_eq_true_eq] using he
  rw [← eq]

theorem fixed_law (scheme : Scheme K P N S) (client : AdversaryGen P M N S k)
    (ms : Marks k B D) (i : Fin k) (fallback : N × S) :
    (bank scheme k B >>= fun b => watch (D := D) scheme client i
        (fun j => project scheme (coins ms j) (b j))) =ᵈ
      (scheme.keygen >>= fun key => fixedSetup scheme client ms i fallback (scheme.pk key) >>= fun p =>
        reference scheme key p.1 p.2) := by
  refine (bank_law scheme _ _).trans ((Products.split _ i _).trans ?_)
  simp only [generate,givenKey,fixedSetup,bind_assoc,pure_bind]
  apply EvalDistEq.bind_right
  intro key
  apply EvalDistEq.bind_right
  intro ns
  exact at_nonce scheme client ms i fallback key ns

noncomputable def setup (scheme : Scheme K P N S) (client : AdversaryGen P M N S k) (B D : Nat)
    [NeZero D] [NeZero k] (fallback : N × S) (pk : P) : ProbComp (List N × SlotPlan N S) := do
  let i ← $ᵗ Fin k
  let m ← draws (draws ($ᵗ Fin D) B) k
  fixedSetup scheme client m i fallback pk

def slotEvent (scheme : Scheme K P N S) (i : Fin k) (w : Execution P M N S k) :=
  HitOrFresh (scheme.verify (w.keys i)) ((scanSlot (w.attempts i)).virtualRun.2.map Attempt.nonce)
    (Transcript.atSlot w.trace i.val)

theorem per_slot (scheme : Scheme K P N S) (client : AdversaryGen P M N S k)
    (i : Fin k) (fallback : N × S) :
    Pr{let w ← Sampled.experiment scheme client B D}[slotEvent scheme i w] =
    Pr{let ok ← draws (draws ($ᵗ Fin D) B) k >>= fun ms => scheme.keygen >>= fun key =>
      fixedSetup scheme client ms i fallback (scheme.pk key) >>= fun p =>
        reference scheme key p.1 p.2}[ok = true] := by
  classical
  let decision (w : Execution P M N S k) := decide (slotEvent scheme i w)
  have eq : (decision <$> Sampled.experiment scheme client B D) =ᵈ
      draws (draws ($ᵗ Fin D) B) k >>= fun ms => scheme.keygen >>= fun key =>
        fixedSetup scheme client ms i fallback (scheme.pk key) >>= fun p => reference scheme key p.1 p.2 := by
    unfold Sampled.experiment
    simp only [map_bind,map_pure]
    apply EvalDistEq.bind_right
    intro ms
    refine EvalDistEq.trans ?_ (fixed_law scheme client ms i fallback)
    apply EvalDistEq.bind_right
    intro b
    unfold watch
    apply EvalDistEq.bind_right
    intro a
    apply EvalDistEq.bind_right
    intro g
    have he := event_correct scheme b ms g a i
    have e : decision (prepare scheme b ms g a) =
        observation scheme i (fun j => project scheme (coins ms j) (b j)) a g := decide_eq_decide.mpr he
    rw [e]
  simpa only [prEvent_map,decision,decide_eq_true_eq] using eq.prEvent_eq (· = true)

theorem sampled_bound [NeZero k] (scheme : Scheme K P N S) (client : AdversaryGen P M N S k)
    (fallback : N × S) :
    Pr{let w ← Sampled.experiment scheme client B D}[w.exposed scheme.verify] ≤
      k*advantage scheme (embedded scheme.verify (setup scheme client B D fallback)) := by
  classical
  let raw := draws (draws ($ᵗ Fin D) B) k
  let sim (i : Fin k) (ms : Marks k B D) (key : K) :=
    fixedSetup scheme client ms i fallback (scheme.pk key) >>= fun p => reference scheme key p.1 p.2
  have swap : (scheme.keygen >>= fun key => (setup scheme client B D fallback (scheme.pk key)) >>= fun p =>
      reference scheme key p.1 p.2) =ᵈ
      ($ᵗ Fin k) >>= fun i => raw >>= fun ms => scheme.keygen >>= fun key => sim i ms key := by
    simp only [setup,bind_assoc]
    refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
    apply EvalDistEq.bind_right
    intro i
    exact OracleComp.EvalDistEq.bind_bind_swap _ _ _
  rw [embedded_adv,swap.prEvent_eq (· = true)]
  calc
    _ ≤ ∑ i, Pr{let w ← Sampled.experiment scheme client B D}[slotEvent scheme i w] := by
      simpa only [Execution.exposed,slotEvent,Finset.mem_univ,true_and] using
        prEvent_exists_finset_le Finset.univ (Sampled.experiment scheme client B D) (fun i => slotEvent scheme i)
    _ = _ := by
      have hsum := SampleableType.natCast_card_mul_prEvent_uniformSample_bind
        (fun i : Fin k => raw >>= fun ms => scheme.keygen >>= fun key => sim i ms key) (· = true)
      rw [Fintype.card_fin] at hsum
      exact (Finset.sum_congr rfl fun i _ => per_slot scheme client i fallback).trans hsum.symm

end Introspection.ClaimThree
