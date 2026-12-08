import Introspection.Coupling

namespace Introspection.Protocol
open Introspection

abbrev Candidate (M N S : Type) := M × List (N × S)
abbrev Reply (N S : Type) := Option (List (N × S))

/-- Arbitrary deterministic one-time client. The private coins and public keys
    of a randomized adversary may be fixed before choosing this tree. -/
inductive Choice (M N S : Type) where
  | finish (c : Candidate M N S)
  | request (m : M) (thenDo : Reply N S → ClientTree (M × S) (Candidate M N S))

abbrev Adversary (M N S : Type) := ClientTree (M × S) (Choice M N S)

def verifies (verify : K → N → S → Bool) : List K → List (N × S) → Bool
  | [], [] => true
  | pk :: ks, (n,s) :: ps => verify pk n s && verifies verify ks ps
  | _,_ => false

def wins [DecidableEq M] (verify : K → N → S → Bool) (keys : List K)
    (signed : Option M) (o : M × S → Bool) (out : Candidate M N S) : Bool :=
  decide (signed ≠ some out.1) && verifies verify keys out.2 &&
    out.2.all (fun p => o (out.1,p.2))

theorem wins_congr [DecidableEq M] (verify : K → N → S → Bool) (keys : List K)
    (m : M) (o v : M × S → Bool) (out : Candidate M N S)
    (h : ∀ x, x.1 ≠ m → o x = v x) :
    wins verify keys (some m) o out = wins verify keys (some m) v out := by
  by_cases hm : out.1 = m
  · simp [wins,hm]
  · have hall : out.2.all (fun p => o (out.1,p.2)) =
        out.2.all (fun p => v (out.1,p.2)) := by
      congr 1
      funext p
      exact h (out.1,p.2) hm
    simp [wins,hall]

section
variable [DecidableEq M] [DecidableEq S]
variable (verify : K → N → S → Bool) (keys : List K) (base : M × S → Bool)
variable (slots : List (List (Attempt N S))) (adv : Adversary M N S)

def realGame : Bool :=
  let pre := observe adv base
  match pre.1 with
  | .finish c => wins verify keys none base c
  | .request m next =>
    let run := (sign slots).real (preCache base m pre.2)
    let o := cached base m run.2
    wins verify keys (some m) o (observe (next run.1) o).1

def simulatedGame : Bool :=
  match (observe adv base).1 with
  | .finish c => wins verify keys none base c
  | .request m next =>
    let reply := (sign slots).virtualRun.1
    let o := overlay base m reply
    wins verify keys (some m) o (observe (next reply) o).1

/-- Conditions on the uninterrupted simulated transcript. Private writes in a
    failed signing request are all hidden, including successful earlier slots. -/
def goodTranscript : Prop :=
  let pre := observe adv base
  match pre.1 with
  | .finish _ => True
  | .request m next =>
    let r := (sign slots).virtualRun
    NoColl r.2 ∧ (∀ a ∈ r.2, (m,a.sig) ∉ pre.2) ∧
      ∀ x ∈ (observe (next r.1) (overlay base m r.1)).2,
        x.1 = m → ∀ a ∈ r.2, a.sig = x.2 → disclosed r.1 x.2 = true

/-- Whole-client coupling, including the final verifier and the zero-query case. -/
theorem real_eq_sim_on_good (h : goodTranscript base slots adv) :
    realGame verify keys base slots adv = simulatedGame verify keys base slots adv := by
  unfold realGame simulatedGame goodTranscript at *
  cases hp : (observe adv base).1 with
  | finish c => simp only [hp]
  | request m next =>
    simp only [hp] at h
    obtain ⟨hr,ho⟩ := after_signing base m (observe adv base).2 slots
      (next (sign slots).virtualRun.1) h.1 h.2.1 h.2.2
    simp only [hp,hr,ho]
    apply wins_congr
    intro x hx
    simp [cached,overlay,hx]

end
end Introspection.Protocol
