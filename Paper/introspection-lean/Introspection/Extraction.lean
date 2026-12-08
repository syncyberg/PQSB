import Std

namespace Introspection

abbrev Pair (N S : Type) := N × S

/-- The two lists contain the second components of adversarial puzzle queries.
    The split is at the signing request. On timeout the public register stays empty. -/
structure View (N S : Type) where
  before : List S
  released : Option (Pair N S)
  after : List S
  output : Option (Pair N S)

def hidden (ns : List N) (queries : List S) : List (Pair N S) :=
  queries.flatMap fun s => ns.map fun n => (n, s)

theorem mem_hidden {p : Pair N S} :
    p ∈ hidden ns queries ↔ p.1 ∈ ns ∧ p.2 ∈ queries := by
  cases p
  simp [hidden, List.mem_flatMap, List.mem_map]
  grind

def admissible [DecidableEq N] [DecidableEq S] (verify : N → S → Bool)
    (issued : Option (Pair N S)) (p : Pair N S) : Bool :=
  verify p.1 p.2 && decide (issued ≠ some p)

structure Extraction (N S : Type) where
  issued : Option (Pair N S)
  forgery : Pair N S

/-- Search pre-signing queries first. A pre-signing witness exits with an empty
    register even if it equals the pair in a later signing reply. -/
def extract [DecidableEq N] [DecidableEq S] (verify : N → S → Bool) (ns : List N)
    (v : View N S) : Option (Extraction N S) := Id.run do
  if let some p := (hidden ns v.before).find? (admissible verify none) then
    return some ⟨none, p⟩
  let candidates := hidden ns v.after ++ v.output.toList
  return (candidates.find? (admissible verify v.released)).map (⟨v.released, ·⟩)

def HitOrFresh (verify : N → S → Bool) (ns : List N) (v : View N S) : Prop :=
  (∃ n ∈ ns, ∃ s ∈ v.before, verify n s = true) ∨
  (∃ n ∈ ns, ∃ s ∈ v.after, verify n s = true ∧ v.released ≠ some (n,s)) ∨
  (∃ p, v.output = some p ∧ verify p.1 p.2 = true ∧ v.released ≠ some p)

theorem extract_wins [DecidableEq N] [DecidableEq S]
    (verify : N → S → Bool) (ns : List N) (v : View N S) (e : Extraction N S)
    (h : extract verify ns v = some e) :
    verify e.forgery.1 e.forgery.2 = true ∧ e.issued ≠ some e.forgery := by
  unfold extract at h
  dsimp at h
  split at h
  next p hp =>
    cases h
    have good := List.find?_some hp
    simpa [admissible] using good
  next =>
    cases hx : (hidden ns v.after ++ v.output.toList).find? (admissible verify v.released) with
    | none => simp [hx] at h
    | some x =>
      simp [hx] at h
      subst e
      simpa [admissible] using List.find?_some hx

theorem extract_iff [DecidableEq N] [DecidableEq S]
    (verify : N → S → Bool) (ns : List N) (v : View N S) :
    (extract verify ns v).isSome = true ↔ HitOrFresh verify ns v := by
  have pre : ((hidden ns v.before).find? (admissible verify none)).isSome = true ↔
      ∃ n ∈ ns, ∃ s ∈ v.before, verify n s = true := by
    rw [List.isSome_find?]
    simp only [List.any_eq_true, mem_hidden, admissible, ne_eq, reduceCtorEq, not_false_eq_true, decide_true, Bool.and_true]
    constructor
    · rintro ⟨⟨n,s⟩, ⟨hn,hs⟩, hv⟩; exact ⟨n,hn,s,hs,hv⟩
    · rintro ⟨n,hn,s,hs,hv⟩; exact ⟨(n,s),⟨hn,hs⟩,hv⟩
  have post : ((hidden ns v.after ++ v.output.toList).find? (admissible verify v.released)).isSome = true ↔
      (∃ n ∈ ns, ∃ s ∈ v.after, verify n s = true ∧ v.released ≠ some (n,s)) ∨
      (∃ p, v.output = some p ∧ verify p.1 p.2 = true ∧ v.released ≠ some p) := by
    rw [List.isSome_find?]
    simp only [List.any_eq_true, List.mem_append, mem_hidden, Option.mem_toList,
      admissible, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨p, h | h, hv, hf⟩
      · exact Or.inl ⟨p.1,h.1,p.2,h.2,hv,hf⟩
      · exact Or.inr ⟨p,h,hv,hf⟩
    · rintro (⟨n,hn,s,hs,hv,hf⟩ | ⟨p,h,hv,hf⟩)
      · exact ⟨(n,s), Or.inl ⟨hn,hs⟩,hv,hf⟩
      · exact ⟨p,Or.inr h,hv,hf⟩
  unfold extract HitOrFresh
  dsimp
  cases hp : (hidden ns v.before).find? (admissible verify none) with
  | none =>
    have no : ¬ (∃ n ∈ ns, ∃ s ∈ v.before, verify n s = true) := by
      intro w
      have := pre.mpr w
      simp [hp] at this
    simpa only [Id.run_pure, Option.isSome_map, no, false_or] using post
  | some p =>
    have witness := pre.mp (by simp [hp])
    simp [witness]

end Introspection
