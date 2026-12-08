import Introspection.Script.Basic

/-! The ideal game of the proof of Theorem 2, and facts about runs of strategies.

    In the ideal game every signing round uses a fresh uniform challenge in place of
    `chal (m, ρ)`, and the table is patched at the label of the successful round
    afterwards. The outcome `r : Option (R × G × W)` of the rounds, the nonce, the payload
    and the challenge of the first successful round, does not depend on the message or on
    the table. -/
namespace Introspection.Script
open Malleable

variable {X V K P N S M R W G L α β : Type} {t T : Nat}

namespace Strategy

/-- A run depends on the table only at the labels that it queries. -/
theorem run_congr (H : X → V) (chal chal' : L → W) (s : Strategy X V L W α)
    (h : ∀ l ∈ s.labels H chal, chal' l = chal l) :
    s.run H chal' = s.run H chal ∧ s.labels H chal' = s.labels H chal := by
  induction s with
  | done out => exact ⟨rfl, rfl⟩
  | chal l next ih =>
    have hl : chal' l = chal l := h l (by simp [labels])
    have := ih (chal l) (fun l' hl' => h l' (by simp [labels, hl']))
    simp only [run, labels, hl]
    exact ⟨this.1, by rw [this.2]⟩
  | hash x next ih =>
    exact ih (H x) (fun l' hl' => h l' (by simpa [labels] using hl'))

/-- A run within the budget `q` ends with the budget that its queries left. -/
theorem within_run (leaf : α → Nat → Prop) (H : X → V) (chal : L → W)
    (s : Strategy X V L W α) (q : Nat) (h : s.Within leaf q) :
    ∃ q', (s.labels H chal).length + q' = q ∧ leaf (s.run H chal) q' := by
  induction h with
  | done out q hl => exact ⟨q, by simp [labels], hl⟩
  | chal l next q _ ih =>
    obtain ⟨q', e, hl⟩ := ih (chal l)
    exact ⟨q', by simp only [labels, List.length_cons]; omega, hl⟩
  | hash x next q _ ih => exact ih (H x)

end Strategy

/-- The part of the outcome of the signing rounds that the adversary receives. -/
def pub (r : Option (R × G × W)) : Option (R × G) := r.map fun x => (x.1, x.2.1)

/-- The table of the ideal game after the signing request for `m`: it is patched at the
    label of the successful round with the challenge of that round. -/
def patch [DecidableEq M] [DecidableEq R] (chal : M × R → W) (m : M) :
    Option (R × G × W) → M × R → W
  | none => chal
  | some (ρ, _, w) => Function.update chal (m, ρ) w

/-- The patched table agrees with the table at every label of another message. -/
theorem patch_of_ne [DecidableEq M] [DecidableEq R] (chal : M × R → W) (m : M)
    (r : Option (R × G × W)) (l : M × R) (h : l.1 ≠ m) : patch chal m r l = chal l := by
  rcases r with _ | ⟨ρ, g, w⟩
  · rfl
  · exact Function.update_of_ne (fun e => h (by rw [e])) _ _

namespace Construction
variable (c : Construction X V K P N S t W G)

/-- A payload returned by the rounds was found by the search at the returned challenge. -/
theorem rounds_search (H : X → V) (k : K) (l : List (R × W)) (ρ : R) (g : G) (w : W)
    (h : c.rounds H k l = some (ρ, g, w)) : c.search H k w = some g := by
  induction l with
  | nil => simp [rounds] at h
  | cons x xs ih =>
    obtain ⟨ρ', w'⟩ := x
    cases hs : c.search H k w' with
    | none => simp only [rounds, hs] at h; exact ih h
    | some g' =>
      simp only [rounds, hs, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl, rfl⟩ := h
      exact hs

/-- The answered requests after the signing rounds: the components of the released base
    signature, or nothing when no round succeeded. -/
def released : Option (R × G × W) → Requests N S t
  | none => Requests.empty
  | some (_, g, _) => c.full g

variable [DecidableEq M] [DecidableEq R]

/-- The adversary wins the ideal game in which the signing rounds had the outcome `r`. -/
def idealWin (H : X → V) (chal : M × R → W) (k : K) (a : Tree X V M R W G)
    (r : Option (R × G × W)) : Prop :=
  match a.run H chal with
  | .output m ρ g => c.verify H chal (c.base.pk k) m ρ g = true
  | .request m next =>
    let out := (next (pub r)).run H (patch chal m r)
    out.1 ≠ m ∧ c.verify H (patch chal m r) (c.base.pk k) out.1 out.2.1 out.2.2 = true

/-- `Bad_H` of Step 2: the output of the ideal game contains a valid base signature that
    is not a variant of the released requests. With no release, every valid base signature
    counts. -/
def badH (H : X → V) (chal : M × R → W) (k : K) (a : Tree X V M R W G)
    (r : Option (R × G × W)) : Prop :=
  match a.run H chal with
  | .output _ _ g => c.base.verify H (c.base.pk k) (c.baseOf g).1 (c.baseOf g).2 = true
  | .request m next =>
    let out := (next (pub r)).run H (patch chal m r)
    c.base.verify H (c.base.pk k) (c.baseOf out.2.2).1 (c.baseOf out.2.2).2 = true ∧
      c.baseOf out.2.2 ∉ c.base.mall H (c.base.pk k) (c.released r)

/-- The event of Step 3: the output of the ideal game is on a new message, its base
    signature is valid and a variant of the released one, and it passes the puzzle checks
    at its label. -/
def varWin (H : X → V) (chal : M × R → W) (k : K) (a : Tree X V M R W G)
    (r : Option (R × G × W)) : Prop :=
  match a.run H chal with
  | .output _ _ _ => False
  | .request m next =>
    let out := (next (pub r)).run H (patch chal m r)
    out.1 ≠ m ∧ c.check (c.base.pk k) (chal (out.1, out.2.1)) out.2.2 = true ∧
      c.base.verify H (c.base.pk k) (c.baseOf out.2.2).1 (c.baseOf out.2.2).2 = true ∧
      c.baseOf out.2.2 ∈ c.base.mall H (c.base.pk k) (c.released r)

/-- A win in the ideal game is `Bad_H` or the event of Step 3. -/
theorem idealWin_cover (H : X → V) (chal : M × R → W) (k : K) (a : Tree X V M R W G)
    (r : Option (R × G × W)) (h : c.idealWin H chal k a r) :
    c.badH H chal k a r ∨ c.varWin H chal k a r := by
  unfold idealWin at h
  unfold badH varWin
  cases hp : a.run H chal with
  | output m ρ g =>
    simp only [hp, verify, Bool.and_eq_true] at h
    exact Or.inl h.1
  | request m next =>
    simp only [hp, verify, Bool.and_eq_true] at h
    obtain ⟨hne, hv, hc⟩ := h
    rw [patch_of_ne chal m r (_, _) hne] at hc
    by_cases hm : c.baseOf ((next (pub r)).run H (patch chal m r)).2.2 ∈
        c.base.mall H (c.base.pk k) (c.released r)
    · exact Or.inr ⟨hne, hc, hv, hm⟩
    · exact Or.inl ⟨hv, hm⟩

end Construction
end Introspection.Script
