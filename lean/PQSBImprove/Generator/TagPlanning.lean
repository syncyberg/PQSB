/- Source-shaped tag planning for the fixed AllBlCllllf/422 schedule.
The fixed-path execution is connected in both directions to the pinned pool
predicate. Optimized tag candidates and first-success traversal are modeled
separately; Python extraction and runtime equivalence are not assumed. -/
import PQSBImprove.Generator.ArrangementSearch
import PQSBImprove.Generator.SigningSearch

namespace PQSBImprove.Generator.TagPlanning
open Selection ArrangementSearch

theorem step_tag_inv {state next : State} {entry : Fin 113} (group : Fin 3) (above : Nat)
    (accepted : step (.tag group above) entry state = some next) :
    ∃ rank pool, PQSB.takeEntry state.pool entry = some (rank, pool) ∧
      next = afterTag state group above entry rank pool ∧ entry ∉ state.usedTags := by
  dsimp only [step] at accepted
  split at accepted
  · contradiction
  next allowed =>
    have fresh := (not_or.mp allowed).1
    have member : entry ∈ state.pool := Classical.not_not.mp (not_or.mp allowed).2
    exact ⟨state.pool.idxOf entry, state.pool.erase entry,
      by simp [PQSB.takeEntry, member], (Option.some.inj accepted).symm, fresh⟩

theorem step_opening_inv {state next : State} {entry : Fin 113}
    (position : Fin 8) (above : Nat) (check : Option (Fin 3))
    (accepted : step (.opening position above check) entry state = some next) :
    ∃ rank pool, PQSB.takeEntry state.pool entry = some (rank, pool) ∧
      next = afterOpening state position above entry rank pool ∧
      entry ∉ state.usedOpenings ∧ check.all (fun group => checkGroup group next) = true := by
  dsimp only [step] at accepted
  split at accepted
  · contradiction
  next allowed =>
    have fresh := (not_or.mp allowed).1
    have member : entry ∈ state.pool := Classical.not_not.mp (not_or.mp allowed).2
    split at accepted
    next checked =>
      have same := (Option.some.inj accepted).symm
      refine ⟨state.pool.idxOf entry, state.pool.erase entry,
        by simp [PQSB.takeEntry, member], same, fresh, ?_⟩
      simpa only [same] using checked
    · contradiction

/-- A successful source-model path recovers the exact witness numbers and
surviving pool of the pinned checker, including its delayed C/B/A equations. -/
theorem follow_to_tagPoolRun {openings : Fin 8 → Fin 113} {tags : Fin 3 → Fin 113}
    {finalState : State}
    (accepted : follow (supplied openings tags) events initial = some finalState) :
    PQSB.tagPoolRun (List.finRange 113) openings tags = some (finalState.numbers, finalState.pool) ∧
      outcome finalState = pairLists (openings, tags) := by
  simp only [events, follow, supplied] at accepted
  obtain ⟨s1, a1, accepted⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨s2, a2, accepted⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨s3, a3, accepted⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨s4, a4, accepted⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨s5, a5, accepted⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨s6, a6, accepted⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨s7, a7, accepted⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨s8, a8, accepted⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨s9, a9, accepted⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨s10, a10, accepted⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨s11, a11, accepted⟩ := Option.bind_eq_some_iff.mp accepted
  have same := Option.some.inj accepted
  subst finalState
  obtain ⟨rt1, p1, h1, rfl, _⟩ := step_tag_inv 0 3 a1
  obtain ⟨j0, p2, h2, rfl, _, _⟩ := step_opening_inv 0 2 none a2
  obtain ⟨j1, p3, h3, rfl, _, _⟩ := step_opening_inv 1 1 none a3
  obtain ⟨rt2, p4, h4, rfl, _⟩ := step_tag_inv 1 3 a4
  obtain ⟨j2, p5, h5, rfl, _, _⟩ := step_opening_inv 2 2 none a5
  obtain ⟨rt3, p6, h6, rfl, _⟩ := step_tag_inv 2 4 a6
  obtain ⟨j3, p7, h7, rfl, _, _⟩ := step_opening_inv 3 3 none a7
  obtain ⟨j4, p8, h8, rfl, _, checkC⟩ := step_opening_inv 4 2 (some 2) a8
  obtain ⟨j5, p9, h9, rfl, _, checkB⟩ := step_opening_inv 5 1 (some 1) a9
  obtain ⟨j6, p10, h10, rfl, _, checkA⟩ := step_opening_inv 6 0 (some 0) a10
  obtain ⟨j7, rest, h11, rfl, _, _⟩ := step_opening_inv 7 0 none a11
  constructor
  · apply PQSB.tagPoolRun_eq_some_iff.mpr
    refine ⟨p1, rt1, j0, p2, j1, p3, p4, rt2, j2, p5, p6, rt3, j3, p7,
      j4, p8, j5, p9, j6, p10, j7, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, ?_, ?_, ?_, ?_⟩
    · funext position
      fin_cases position <;> simp [afterOpening, afterTag, initial, PQSB.tagNumbers, PQSB.tagAbove]
    · simpa [checkGroup, joinValue, afterOpening, afterTag, initial,
        PQSB.tagJoin1] using (of_decide_eq_true checkA).symm
    · simpa [checkGroup, joinValue, afterOpening, afterTag, initial,
        PQSB.tagJoin2] using (of_decide_eq_true checkB).symm
    · simpa [checkGroup, joinValue, afterOpening, afterTag, initial,
        PQSB.tagJoin3] using (of_decide_eq_true checkC).symm
  · simp [outcome, pairLists, afterOpening, afterTag, initial, List.ofFn_succ]

theorem accepted_of_follow {openings : Fin 8 → Fin 113} {tags : Fin 3 → Fin 113}
    {finalState : State}
    (accepted : follow (supplied openings tags) events initial = some finalState) :
    PQSB.TagAccepts 113 openings tags :=
  PQSB.tagAccepts_iff.mpr ⟨finalState.numbers, finalState.pool, (follow_to_tagPoolRun accepted).1⟩

theorem follow_isSome_iff (openings : Fin 8 → Fin 113) (tags : Fin 3 → Fin 113) :
    (follow (supplied openings tags) events initial).isSome ↔ PQSB.TagAccepts 113 openings tags := by
  constructor
  · intro accepted
    obtain ⟨finalState, produced⟩ := Option.isSome_iff_exists.mp accepted
    exact accepted_of_follow produced
  · intro accepted
    obtain ⟨finalState, produced, _⟩ := follow_of_accepted accepted
    exact Option.isSome_iff_exists.mpr ⟨finalState, produced⟩

def prefixA : List Event := [.tag 0 3, .opening 0 2 none, .opening 1 1 none]
def prefixB : List Event := [.tag 1 3, .opening 2 2 none]
def suffixC : List Event :=
  [.tag 2 4, .opening 3 3 none, .opening 4 2 (some 2),
    .opening 5 1 (some 1), .opening 6 0 (some 0), .opening 7 0 none]

def runA (openings : Fin 8 → Fin 113) (tag : Fin 113) : Option State :=
  follow (supplied openings ![tag, 0, 0]) prefixA initial

def runB (openings : Fin 8 → Fin 113) (tag : Fin 113) (state : State) : Option State :=
  follow (supplied openings ![0, tag, 0]) prefixB state

theorem follow_append (supply : Event → Fin 113) (left right : List Event) (state : State) :
    follow supply (left ++ right) state = (follow supply left state).bind (follow supply right) := by
  induction left generalizing state with
  | nil => rfl
  | cons event rest ih => simp only [List.cons_append, follow, ih, Option.bind_assoc]

theorem follow_prefixA (openings : Fin 8 → Fin 113) (a b c : Fin 113) :
    follow (supplied openings ![a, b, c]) prefixA initial = runA openings a := rfl

theorem follow_prefixB (openings : Fin 8 → Fin 113) (a b c : Fin 113) (state : State) :
    follow (supplied openings ![a, b, c]) prefixB state = runB openings b state := rfl

theorem follow_eq_suffix (openings : Fin 8 → Fin 113) (a b c : Fin 113) (afterA afterB : State)
    (first : runA openings a = some afterA) (second : runB openings b afterA = some afterB) :
    follow (supplied openings ![a, b, c]) events initial =
      follow (supplied openings ![a, b, c]) suffixC afterB := by
  change follow (supplied openings ![a, b, c]) (prefixA ++ (prefixB ++ suffixC)) initial = _
  rw [follow_append, follow_prefixA, first, Option.bind_some,
    follow_append, follow_prefixB, second, Option.bind_some]

def outsideOpenings (openings : Fin 8 → Fin 113) (pool : List (Fin 113)) : List (Fin 113) :=
  pool.filter (fun entry => decide (entry ∉ List.ofFn openings))

/-- Source `(mask >> copy) & 1`, only for the two-copy inner C group. -/
def maskBit (mask copy : Nat) : Nat := mask / 2 ^ copy % 2

theorem mask_order : (List.range 4).map (fun mask => (maskBit mask 0, maskBit mask 1)) =
    [(0, 0), (1, 0), (0, 1), (1, 1)] := by decide +kernel

/-- The source first simulates positions 3 and 4 without removing the C tag.
Copy zero is position 4, copy one is position 3; their above offsets are 2,3. -/
def innerRank (pool : List (Fin 113)) (openings : Fin 8 → Fin 113) (mask : Nat) : Int :=
  let copyZero : Int := ((pool.erase (openings 3)).idxOf (openings 4) : Int) - maskBit mask 0 + 2
  let copyOne : Int := (pool.idxOf (openings 3) : Int) - maskBit mask 1 + 3
  ((copyZero - copyOne).natAbs : Int) - 4

/-- This is the actual four-mask optimization, in source mask order. It is
not replaced by an exhaustive list of outside-opening tags. -/
def innerCandidates (openings : Fin 8 → Fin 113) (pool : List (Fin 113)) : List (Fin 113) :=
  if openings 3 ∈ pool ∧ openings 4 ∈ pool.erase (openings 3) then
    (List.range 4).filterMap fun mask =>
      let rank := innerRank pool openings mask
      if 0 ≤ rank ∧ rank < pool.length then
        (pool[rank.toNat]?).filter fun tag =>
          decide (tag ∉ List.ofFn openings ∧
            (tag < openings 4 ↔ maskBit mask 0 = 1) ∧
            (tag < openings 3 ↔ maskBit mask 1 = 1))
      else none
  else []

structure Solution where
  tags : Fin 3 → Fin 113
  numbers : Fin 8 → Nat
  rest : List (Fin 113)

/-- DFS fixes openings by position, enumerates A/B tags from the current
outside-opening pool, and enumerates C by the optimized masks. findSome?
returns the first successful child, before any arrangement-cap check. -/
def solveTags (openings : Fin 8 → Fin 113) : Option Solution :=
  (outsideOpenings openings initial.pool).findSome? fun a => do
    let afterA ← runA openings a
    (outsideOpenings openings afterA.pool).findSome? fun b => do
      let afterB ← runB openings b afterA
      (innerCandidates openings afterB.pool).findSome? fun c => do
        let finalState ← follow (supplied openings ![a, b, c]) suffixC afterB
        pure ⟨![a, b, c], finalState.numbers, finalState.pool⟩

/-- The optimized enumeration can only return an actual accepted path. No
completeness claim about masks is needed for this direction. -/
theorem solveTags_sound (openings : Fin 8 → Fin 113) (solution : Solution)
    (accepted : solveTags openings = some solution) :
    PQSB.tagPoolRun (List.finRange 113) openings solution.tags = some (solution.numbers, solution.rest) ∧
      PQSB.TagAccepts 113 openings solution.tags := by
  obtain ⟨a, _, first⟩ := List.exists_of_findSome?_eq_some accepted
  obtain ⟨afterA, ranA, second⟩ := Option.bind_eq_some_iff.mp first
  obtain ⟨b, _, second⟩ := List.exists_of_findSome?_eq_some second
  obtain ⟨afterB, ranB, third⟩ := Option.bind_eq_some_iff.mp second
  obtain ⟨c, _, third⟩ := List.exists_of_findSome?_eq_some third
  obtain ⟨finalState, tail, returned⟩ := Option.bind_eq_some_iff.mp third
  cases Option.some.inj returned
  have full : follow (supplied openings ![a, b, c]) events initial = some finalState := by
    rw [follow_eq_suffix openings a b c afterA afterB ranA ranB]
    exact tail
  exact ⟨(follow_to_tagPoolRun full).1, accepted_of_follow full⟩

/-- Completeness of the actual DFS for a branch present in the optimized
candidate list. Exhaustiveness of the four masks is a separate rank lemma. -/
theorem solveTags_complete_branch (openings : Fin 8 → Fin 113) (a b c : Fin 113)
    (afterA afterB finalState : State)
    (candidateA : a ∈ outsideOpenings openings initial.pool)
    (ranA : runA openings a = some afterA)
    (candidateB : b ∈ outsideOpenings openings afterA.pool)
    (ranB : runB openings b afterA = some afterB)
    (candidateC : c ∈ innerCandidates openings afterB.pool)
    (tail : follow (supplied openings ![a, b, c]) suffixC afterB = some finalState) :
    (solveTags openings).isSome := by
  apply List.findSome?_isSome_iff.mpr
  refine ⟨a, candidateA, ?_⟩
  simp only [ranA]
  apply List.findSome?_isSome_iff.mpr
  refine ⟨b, candidateB, ?_⟩
  simp only [ranB]
  apply List.findSome?_isSome_iff.mpr
  exact ⟨c, candidateC, by rw [tail]; rfl⟩

structure Plan where
  solution : Solution
  count : Nat

/-- TagLock.plan computes the cap only after solve_tags returns its first
success. A later tag tuple is never substituted when that first tuple fails. -/
def plan (openings : Fin 8 → Fin 113) (cap : Nat) : Option Plan :=
  (solveTags openings).map fun solution =>
    ⟨solution, arrangements (List.ofFn openings) (List.ofFn solution.tags) cap⟩

theorem plan_sound (openings : Fin 8 → Fin 113) (cap : Nat) (result : Plan)
    (accepted : plan openings cap = some result) :
    PQSB.tagPoolRun (List.finRange 113) openings result.solution.tags =
        some (result.solution.numbers, result.solution.rest) ∧
      PQSB.TagAccepts 113 openings result.solution.tags ∧
      result.count = arrangements (List.ofFn openings) (List.ofFn result.solution.tags) cap := by
  obtain ⟨solution, solved, returned⟩ := Option.map_eq_some_iff.mp accepted
  subst result
  exact ⟨(solveTags_sound openings solution solved).1,
    (solveTags_sound openings solution solved).2, rfl⟩

theorem plan_cap_one (openings : Fin 8 → Fin 113) (result : Plan)
    (accepted : plan openings 1 = some result) (capped : result.count ≤ 1) :
    PQSB.tagArrangementCount 113 (Finset.univ.image openings)
      (Finset.univ.image result.solution.tags) = 1 := by
  have facts := plan_sound openings 1 result accepted
  rw [facts.2.2] at capped
  exact released_count_eq_one openings result.solution.tags facts.2.1 capped

def decodeEntries (entries : List (Fin 113)) : Option (Fin 8 → Fin 113) :=
  if size : entries.length = 8 then
    some (fun position => entries[position.val]'(by omega))
  else none

theorem decodeEntries_sound (entries : List (Fin 113)) (openings : Fin 8 → Fin 113)
    (decoded : decodeEntries entries = some openings) : entries = List.ofFn openings := by
  unfold decodeEntries at decoded
  split at decoded
  next size =>
    cases Option.some.inj decoded
    apply List.ext_getElem
    · simpa using size
    · intro index left right
      rw [List.getElem_ofFn]
  · contradiction

@[simp] theorem decodeEntries_ofFn (openings : Fin 8 → Fin 113) :
    decodeEntries (List.ofFn openings) = some openings := by
  simp only [decodeEntries, List.length_ofFn, ↓reduceDIte, List.getElem_ofFn]

/-- The actual final callback for TagLock.assign: exact length, first plan,
then the level's cap. Failure does not resume tag search. -/
def checkEntries (entries : List (Fin 113)) (cap : Nat) : Bool :=
  match decodeEntries entries with
  | none => false
  | some openings => (plan openings cap).any (fun result => decide (result.count ≤ cap))

theorem checkEntries_iff (entries : List (Fin 113)) (cap : Nat) :
    checkEntries entries cap = true ↔
      ∃ openings result, decodeEntries entries = some openings ∧
        plan openings cap = some result ∧ result.count ≤ cap := by
  unfold checkEntries
  cases decoded : decodeEntries entries with
  | none => simp
  | some openings =>
    cases planned : plan openings cap with
    | none => simp [planned]
    | some result => simp [planned]

theorem checkEntries_cap_one (entries : List (Fin 113)) (checked : checkEntries entries 1 = true) :
    ∃ openings result, entries = List.ofFn openings ∧ plan openings 1 = some result ∧
      PQSB.tagPoolRun (List.finRange 113) openings result.solution.tags =
        some (result.solution.numbers, result.solution.rest) ∧
      PQSB.tagArrangementCount 113 (Finset.univ.image openings)
        (Finset.univ.image result.solution.tags) = 1 := by
  obtain ⟨openings, result, decoded, planned, capped⟩ := (checkEntries_iff entries 1).mp checked
  exact ⟨openings, result, decodeEntries_sound entries openings decoded, planned,
    (plan_sound openings 1 result planned).1, plan_cap_one openings result planned capped⟩

/-- SigningSearch now receives the executable source-shaped planner callback.
This statement retains its actual selected candidates and first-plan cap. -/
theorem assigned_plan_sound {Candidate : Type} (entry : Candidate → Fin 113)
    (choices : List (List Candidate)) (output : List Candidate)
    (accepted : SigningSearch.assign entry (fun picked => checkEntries (picked.map entry) 1)
      choices = some output) :
    List.Forall₂ (fun value candidates => value ∈ candidates) output choices ∧
      (output.map entry).Nodup ∧
      ∃ openings result, output.map entry = List.ofFn openings ∧ plan openings 1 = some result ∧
        PQSB.tagPoolRun (List.finRange 113) openings result.solution.tags =
          some (result.solution.numbers, result.solution.rest) ∧
        PQSB.tagArrangementCount 113 (Finset.univ.image openings)
          (Finset.univ.image result.solution.tags) = 1 := by
  have facts := SigningSearch.assign_sound entry (fun picked => checkEntries (picked.map entry) 1)
    choices output accepted
  exact ⟨facts.1, facts.2.2.1, checkEntries_cap_one _ facts.2.2.2⟩

end PQSBImprove.Generator.TagPlanning
