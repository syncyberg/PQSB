import Std

/-! Deterministic part of the bounded signing game. All randomness is explicit.
    A request reads one puzzle point for the fixed signing message. -/
namespace Introspection

structure Attempt (N S : Type) where
  nonce : N
  sig : S
  coin : Bool
deriving DecidableEq

abbrev Cache (S : Type) := S → Option Bool

def write [DecidableEq S] (c : Cache S) (s : S) (b : Bool) : Cache S :=
  fun x => if x = s then some b else c x

/-- A finite decision tree for one signing request. -/
inductive SignTree (N S A : Type) where
  | done (result : A)
  | ask (a : Attempt N S) (next : Bool → SignTree N S A)

namespace SignTree

def bind (t : SignTree N S A) (f : A → SignTree N S C) : SignTree N S C :=
  match t with
  | .done z => f z
  | .ask a next => .ask a (fun b => (next b).bind f)

def real [DecidableEq S] (t : SignTree N S A) (c : Cache S) : A × Cache S :=
  match t with
  | .done z => (z, c)
  | .ask a next =>
    let b := (c a.sig).getD a.coin
    (next b).real (write c a.sig b)

def virtualRun (t : SignTree N S A) : A × List (Attempt N S) :=
  match t with
  | .done z => (z, [])
  | .ask a next =>
    let r := (next a.coin).virtualRun
    (r.1, a :: r.2)

end SignTree

/-- Control flow for the actual signer. Failure is a public reply. -/
def scanSlot : List (Attempt N S) → SignTree N S (Option (N × S))
  | [] => .done none
  | a :: tail => .ask a (fun b => if b then .done (some (a.nonce, a.sig)) else scanSlot tail)

def sign : List (List (Attempt N S)) → SignTree N S (Option (List (N × S)))
  | [] => .done (some [])
  | slot :: slots =>
    (scanSlot slot).bind fun x => match x with
      | none => .done none
      | some z => (sign slots).bind (fun zs => .done (zs.map (z :: ·)))

def install [DecidableEq S] (c : Cache S) : List (Attempt N S) → Cache S
  | [] => c
  | a :: as => install (write c a.sig a.coin) as

/-- Every repeated point is a pair of failures. A repeated marked point
    violates this predicate, even when both coins are successes. -/
def NoColl (xs : List (Attempt N S)) : Prop :=
  xs.Pairwise (fun a b => a.sig = b.sig → a.coin = false ∧ b.coin = false)

def Compatible (c : Cache S) (xs : List (Attempt N S)) : Prop :=
  ∀ a ∈ xs, ∀ b, c a.sig = some b → b = a.coin

theorem compatible_of_unqueried (c : Cache S) (xs : List (Attempt N S))
    (h : ∀ a ∈ xs, c a.sig = none) : Compatible c xs := by
  intro a ha b hb
  rw [h a ha] at hb
  contradiction

/-- Claim 1 at signing time: the two replies agree, including timeout.
    The real cache contains precisely the writes of the simulated trace. -/
theorem signing_coupling [DecidableEq S] (t : SignTree N S A) (c : Cache S)
    (hcol : NoColl t.virtualRun.2) (hpre : Compatible c t.virtualRun.2) :
    t.real c = (t.virtualRun.1, install c t.virtualRun.2) := by
  induction t generalizing c with
  | done z => rfl
  | ask a next ih =>
    change NoColl (a :: (next a.coin).virtualRun.2) at hcol
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp hcol
    have hb : (c a.sig).getD a.coin = a.coin := by
      cases hx : c a.sig with
      | none => rfl
      | some b => exact hpre a (by simp [SignTree.virtualRun]) b hx
    simp only [SignTree.real, hb, SignTree.virtualRun, install]
    apply ih a.coin _ tail
    intro x hx v hv
    by_cases heq : x.sig = a.sig
    · simp [write, heq] at hv
      obtain ⟨ha, hxb⟩ := head x hx heq.symm
      simp_all
    · simp [write, heq] at hv
      exact hpre x (by simp [SignTree.virtualRun, hx]) v hv

theorem install_untouched [DecidableEq S] (c : Cache S) (xs : List (Attempt N S))
    (s : S) (h : ∀ a ∈ xs, s ≠ a.sig) : install c xs s = c s := by
  induction xs generalizing c with
  | nil => rfl
  | cons a xs ih =>
    rw [install, ih (write c a.sig a.coin) (fun x hx => h x (by simp [hx]))]
    simp [write, h a (by simp)]

theorem install_agrees [DecidableEq S] (c : Cache S) (xs : List (Attempt N S))
    (hc : NoColl xs) (a : Attempt N S) (ha : a ∈ xs) :
    install c xs a.sig = some a.coin := by
  induction xs generalizing c a with
  | nil => simp at ha
  | cons b xs ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp hc
    rw [install]
    rcases List.mem_cons.mp ha with h | h
    · subst a
      by_cases h' : ∃ x ∈ xs, x.sig = b.sig
      · obtain ⟨x, hx, he⟩ := h'
        rw [← he, ih _ tail x hx]
        obtain ⟨h₁, h₂⟩ := head x hx he.symm
        simp [h₁,h₂]
      · rw [install_untouched _ _ _ (by
              intro x hx he; exact h' ⟨x, hx, he.symm⟩)]
        simp [write]
    · exact ih _ tail a h

end Introspection
