/- The deterministic depth-first assignment step of TagLock.assign. Candidate
lists and the final public plan/cap check are explicit inputs. This module
does not assume a signing distribution or identify that callback with the
Python solve_tags implementation. The latter requires its own refinement. -/
module
public import PQSBImprove.Generator.ArrangementSearch
public import PQSBImprove.Generator.UniqueSigning
public import Mathlib.Data.List.Forall2

@[expose] public section
namespace PQSBImprove.Generator.SigningSearch

variable {Candidate Entry : Type} [DecidableEq Entry]

/-- Source `out.append` and `out.pop` are represented by passing the current
prefix to a child and retaining the original prefix for the next sibling. -/
def assignAux (entry : Candidate → Entry) (check : List Candidate → Bool) :
    List (List Candidate) → List Candidate → Option (List Candidate)
  | [], picked => if check picked then some picked else none
  | choices :: rest, picked => choices.findSome? fun choice =>
      if entry choice ∈ picked.map entry then none
      else assignAux entry check rest (picked ++ [choice])

def assign (entry : Candidate → Entry) (check : List Candidate → Bool)
    (choices : List (List Candidate)) : Option (List Candidate) :=
  assignAux entry check choices []

omit [DecidableEq Entry] in
private theorem append_fresh (entry : Candidate → Entry) (picked : List Candidate)
    (choice : Candidate) (distinct : (picked.map entry).Nodup)
    (fresh : entry choice ∉ picked.map entry) : ((picked ++ [choice]).map entry).Nodup := by
  rw [List.map_append, List.map_singleton, List.nodup_append]
  refine ⟨distinct, by simp, ?_⟩
  intro left member right equal same
  simp only [List.mem_singleton] at equal
  exact fresh (same.trans equal ▸ member)

/-- Successful assignment uses one candidate from each original position,
keeps all entries distinct, and passes the same final plan/cap callback. -/
theorem assignAux_sound (entry : Candidate → Entry) (check : List Candidate → Bool)
    (choices : List (List Candidate)) (picked output : List Candidate)
    (distinct : (picked.map entry).Nodup)
    (accepted : assignAux entry check choices picked = some output) :
    ∃ suffix, output = picked ++ suffix ∧
      List.Forall₂ (fun value candidates => value ∈ candidates) suffix choices ∧
      (output.map entry).Nodup ∧ check output = true := by
  induction choices generalizing picked output with
  | nil =>
    simp only [assignAux] at accepted
    split at accepted
    next checked =>
      cases Option.some.inj accepted
      exact ⟨[], (List.append_nil _).symm, .nil, distinct, checked⟩
    next => contradiction
  | cons choices rest ih =>
    obtain ⟨choice, member, child⟩ := List.exists_of_findSome?_eq_some accepted
    split at child
    next => contradiction
    next fresh =>
      obtain ⟨suffix, outputEq, positions, outputDistinct, checked⟩ :=
        ih (picked ++ [choice]) output (append_fresh entry picked choice distinct fresh) child
      refine ⟨choice :: suffix, ?_, .cons member positions, outputDistinct, checked⟩
      simpa only [List.append_assoc, List.singleton_append] using outputEq

theorem assign_sound (entry : Candidate → Entry) (check : List Candidate → Bool)
    (choices : List (List Candidate)) (output : List Candidate)
    (accepted : assign entry check choices = some output) :
    List.Forall₂ (fun value candidates => value ∈ candidates) output choices ∧
      output.length = choices.length ∧ (output.map entry).Nodup ∧ check output = true := by
  obtain ⟨suffix, same, positions, distinct, checked⟩ :=
    assignAux_sound entry check choices [] output (by simp) accepted
  simp only [List.nil_append] at same
  subst suffix
  exact ⟨positions, positions.length_eq, distinct, checked⟩

/-- Exhausting earlier candidates cannot discard a later valid assignment.
This proves completeness of the source-shaped DFS, independently of the
choice of final public plan/cap predicate. -/
theorem assignAux_complete (entry : Candidate → Entry) (check : List Candidate → Bool)
    (choices : List (List Candidate)) (picked suffix : List Candidate)
    (positions : List.Forall₂ (fun value candidates => value ∈ candidates) suffix choices)
    (distinct : ((picked ++ suffix).map entry).Nodup)
    (checked : check (picked ++ suffix) = true) :
    (assignAux entry check choices picked).isSome := by
  induction positions generalizing picked with
  | nil =>
    simp only [List.append_nil] at checked
    simp only [assignAux, checked, ↓reduceIte, Option.isSome_some]
  | @cons value candidates suffix choices member positions ih =>
    have fresh : entry value ∉ picked.map entry := by
      intro present
      rw [List.map_append] at distinct
      have separate := (List.nodup_append.mp distinct).2.2
      exact separate (entry value) present (entry value) (by simp) rfl
    have continued : (assignAux entry check choices (picked ++ [value])).isSome := by
      apply ih
      · simpa only [List.append_assoc, List.singleton_append] using distinct
      · simpa only [List.append_assoc, List.singleton_append] using checked
    change (candidates.findSome? _).isSome
    apply List.findSome?_isSome_iff.mpr
    refine ⟨value, member, ?_⟩
    simpa only [fresh, ↓reduceIte] using continued

theorem assign_isSome_iff (entry : Candidate → Entry) (check : List Candidate → Bool)
    (choices : List (List Candidate)) :
    (assign entry check choices).isSome ↔
      ∃ output, List.Forall₂ (fun value candidates => value ∈ candidates) output choices ∧
        (output.map entry).Nodup ∧ check output = true := by
  constructor
  · intro accepted
    obtain ⟨output, produced⟩ := Option.isSome_iff_exists.mp accepted
    have facts := assign_sound entry check choices output produced
    exact ⟨output, facts.1, facts.2.2⟩
  · rintro ⟨output, positions, distinct, checked⟩
    exact assignAux_complete entry check choices [] output positions distinct checked

/-- A successful first branch is preceded only by rejected branches. This
records the source's traversal order, not merely existence of a solution. -/
theorem first_success (entry : Candidate → Entry) (check : List Candidate → Bool)
    (choices : List Candidate) (rest : List (List Candidate)) (picked output : List Candidate)
    (accepted : assignAux entry check (choices :: rest) picked = some output) :
    ∃ before choice after, choices = before ++ choice :: after ∧
      entry choice ∉ picked.map entry ∧
      assignAux entry check rest (picked ++ [choice]) = some output ∧
      ∀ earlier ∈ before, entry earlier ∉ picked.map entry →
        assignAux entry check rest (picked ++ [earlier]) = none := by
  obtain ⟨before, choice, after, layout, found, earlier⟩ :=
    List.findSome?_eq_some_iff.mp accepted
  split at found
  next => contradiction
  next fresh =>
    refine ⟨before, choice, after, layout, fresh, found, ?_⟩
    intro prior present allowed
    simpa only [allowed, ↓reduceIte] using earlier prior present

/-- Per-position uniqueness is a property to be proved from generated scalar
separation. Once supplied, a DFS cannot choose a different successful vector
by changing its order or its plan callback. -/
theorem positionwise_unique (choices : List (List Candidate))
    (unique : ∀ candidates ∈ choices, ∀ left ∈ candidates, ∀ right ∈ candidates, left = right)
    (left right : List Candidate)
    (leftPositions : List.Forall₂ (fun value candidates => value ∈ candidates) left choices)
    (rightPositions : List.Forall₂ (fun value candidates => value ∈ candidates) right choices) :
    left = right := by
  induction leftPositions generalizing right with
  | nil => cases rightPositions; rfl
  | @cons leftHead candidates leftTail rest leftMember leftRest ih =>
    cases rightPositions with
    | cons rightMember rightRest =>
      congr 1
      · exact unique candidates (by simp) _ leftMember _ rightMember
      · apply ih (fun row present => unique row (by simp [present])) _ rightRest

theorem assign_unique (entry : Candidate → Entry) (leftCheck rightCheck : List Candidate → Bool)
    (choices : List (List Candidate))
    (unique : ∀ candidates ∈ choices, ∀ left ∈ candidates, ∀ right ∈ candidates, left = right)
    (left right : List Candidate)
    (leftAccepted : assign entry leftCheck choices = some left)
    (rightAccepted : assign entry rightCheck choices = some right) : left = right :=
  positionwise_unique choices unique left right
    (assign_sound entry leftCheck choices left leftAccepted).1
    (assign_sound entry rightCheck choices right rightAccepted).1

/-- Generated scalar separation discharges the per-position uniqueness
premise for all eight actual signOf-tested candidate lists. Changing the
public plan/cap callback can reject the vector, but cannot select another
successful vector for these same digest pairs. This is not a distributional
statement about which digest pairs the search releases. -/
theorem generated_assignment_unique
    (cells : Equiv.Perm KeyMaterial.Cell) (offsets : KeyMaterial.Cell → KeyMaterial.Offset)
    (lengths before after : Fin 8 → Nat)
    (bounded : ∀ position, lengths position ≤ 59)
    (candidates : Fin 8 → List UniqueSigning.Candidate)
    (tested : ∀ position, ∀ candidate ∈ candidates position,
      UniqueSigning.signOf (lengths position) (after position) (before position)
        (KeyMaterial.generated cells offsets candidate.2) = .ok (some candidate.1))
    (leftCheck rightCheck : List UniqueSigning.Candidate → Bool)
    (left right : List UniqueSigning.Candidate)
    (leftAccepted : assign Prod.snd leftCheck (List.ofFn candidates) = some left)
    (rightAccepted : assign Prod.snd rightCheck (List.ofFn candidates) = some right) :
    left = right := by
  apply assign_unique Prod.snd leftCheck rightCheck (List.ofFn candidates) ?_ left right
    leftAccepted rightAccepted
  intro row present left leftMember right rightMember
  obtain ⟨position, rfl⟩ := List.mem_ofFn.mp present
  exact UniqueSigning.signOf_returned_unique cells offsets (bounded position)
    (tested position left leftMember) (tested position right rightMember)

end PQSBImprove.Generator.SigningSearch
