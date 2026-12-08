/- Completeness of the pinned four-mask optimization for the inner C tag.
This proves coverage of the actual candidate enumeration, without changing
its first-success order or moving the later arrangement-cap check. -/
import PQSBImprove.Generator.TagPlanning

namespace PQSBImprove.Generator.TagPlanningCompleteness
open Selection ArrangementSearch TagPlanning

/-- Removing an entry from an increasing pool shifts exactly the later ranks. -/
theorem idxOf_erase_sorted (pool : List (Fin 113))
    (sorted : pool.Pairwise (· < ·)) (removed target : Fin 113)
    (removedMem : removed ∈ pool) (targetMem : target ∈ pool) (different : removed ≠ target) :
    ((pool.erase removed).idxOf target : Int) =
      (pool.idxOf target : Int) - (if removed < target then 1 else 0) := by
  induction pool with
  | nil => simp at removedMem
  | cons head tail ih =>
    obtain ⟨headLess, tailSorted⟩ := List.pairwise_cons.mp sorted
    by_cases removedHead : removed = head
    · subst removed
      have targetTail : target ∈ tail := (List.mem_cons.mp targetMem).resolve_left (Ne.symm different)
      have less := headLess target targetTail
      simp [different, less]
    · have removedTail : removed ∈ tail := (List.mem_cons.mp removedMem).resolve_left removedHead
      by_cases targetHead : target = head
      · subst target
        have less := headLess removed removedTail
        rw [List.erase_cons_tail (by simpa using Ne.symm removedHead)]
        simp [not_lt_of_gt less]
      · have targetTail : target ∈ tail := (List.mem_cons.mp targetMem).resolve_left targetHead
        have shifted := ih tailSorted removedTail targetTail
        rw [List.erase_cons_tail (by simpa using Ne.symm removedHead)]
        simp only [List.idxOf_cons, beq_iff_eq, Ne.symm targetHead, ↓reduceIte,
          Nat.cast_add, Nat.cast_one]
        omega

theorem step_pool_sorted {state next : State} {entry : Fin 113} {event : Event}
    (sorted : state.pool.Pairwise (· < ·)) (accepted : step event entry state = some next) :
    next.pool.Pairwise (· < ·) := by
  cases event with
  | tag group above =>
    obtain ⟨rank, rest, taken, rfl, _⟩ := step_tag_inv group above accepted
    rw [(takeEntry_data taken).2.2]
    exact sorted.erase entry
  | opening position above check =>
    obtain ⟨rank, rest, taken, rfl, _, _⟩ := step_opening_inv position above check accepted
    rw [(takeEntry_data taken).2.2]
    exact sorted.erase entry

theorem follow_pool_sorted (supply : Event → Fin 113) (schedule : List Event)
    {state next : State} (sorted : state.pool.Pairwise (· < ·))
    (accepted : follow supply schedule state = some next) : next.pool.Pairwise (· < ·) := by
  induction schedule generalizing state with
  | nil => cases Option.some.inj accepted; exact sorted
  | cons event rest ih =>
    obtain ⟨middle, stepped, continued⟩ := Option.bind_eq_some_iff.mp accepted
    exact ih (step_pool_sorted sorted stepped) continued

/-- A tag satisfying C's actual post-removal join occurs in one of the four
source masks. Both shifts are derived from pool order, not guessed. -/
theorem innerCandidates_complete (openings : Fin 8 → Fin 113) (pool : List (Fin 113))
    (tag : Fin 113) (sorted : pool.Pairwise (· < ·)) (member : tag ∈ pool)
    (outside : tag ∉ List.ofFn openings)
    (first : openings 3 ∈ pool.erase tag)
    (second : openings 4 ∈ (pool.erase tag).erase (openings 3))
    (checked :
      (((((pool.erase tag).erase (openings 3)).idxOf (openings 4) : Int) + 2 -
        (((pool.erase tag).idxOf (openings 3) : Int) + 3)).natAbs : Int) - 4 =
        (pool.idxOf tag : Int)) :
    tag ∈ innerCandidates openings pool := by
  have different3 : tag ≠ openings 3 := by
    intro same; exact outside (List.mem_ofFn.mpr ⟨3, same.symm⟩)
  have different4 : tag ≠ openings 4 := by
    intro same; exact outside (List.mem_ofFn.mpr ⟨4, same.symm⟩)
  have baseFirst : openings 3 ∈ pool := List.mem_of_mem_erase first
  have baseSecond : openings 4 ∈ pool.erase (openings 3) := by
    rw [List.erase_comm] at second
    exact List.mem_of_mem_erase second
  have tagAfter : tag ∈ pool.erase (openings 3) := by
    exact (List.mem_erase_of_ne different3).mpr member
  have shiftFirst := idxOf_erase_sorted pool sorted tag (openings 3) member baseFirst different3
  have shiftSecond := idxOf_erase_sorted (pool.erase (openings 3)) (sorted.erase (openings 3))
    tag (openings 4) tagAfter baseSecond different4
  rw [List.erase_comm] at shiftSecond
  let mask := (if tag < openings 4 then 1 else 0) + (if tag < openings 3 then 2 else 0)
  have maskBound : mask < 4 := by dsimp [mask]; split <;> split <;> decide
  have bitZero : maskBit mask 0 = if tag < openings 4 then 1 else 0 := by
    dsimp [mask]; split <;> split <;> decide +kernel
  have bitOne : maskBit mask 1 = if tag < openings 3 then 1 else 0 := by
    dsimp [mask]; split <;> split <;> decide +kernel
  have rankEq : innerRank pool openings mask = (pool.idxOf tag : Int) := by
    rw [innerRank, bitZero, bitOne]
    push_cast at checked ⊢
    simpa only [shiftFirst, shiftSecond] using checked
  have indexBound : pool.idxOf tag < pool.length := List.idxOf_lt_length_iff.mpr member
  have entryAt : pool[(pool.idxOf tag)]? = some tag := List.getElem?_idxOf member
  unfold innerCandidates
  simp only [baseFirst, baseSecond, and_self, ↓reduceIte]
  apply List.mem_filterMap.mpr
  refine ⟨mask, List.mem_range.mpr maskBound, ?_⟩
  have rankBounds : 0 ≤ (pool.idxOf tag : Int) ∧ (pool.idxOf tag : Int) < pool.length :=
    ⟨by omega, by exact_mod_cast indexBound⟩
  simp only [rankEq, rankBounds, and_self, ↓reduceIte]
  simp only [Int.toNat_natCast, entryAt, Option.filter_some, decide_eq_true_eq]
  have guards : tag ∉ List.ofFn openings ∧
      (tag < openings 4 ↔ maskBit mask 0 = 1) ∧ (tag < openings 3 ↔ maskBit mask 1 = 1) :=
    ⟨outside, by rw [bitZero]; split <;> simp_all,
      by rw [bitOne]; split <;> simp_all⟩
  simp only [guards, not_false_eq_true, and_self, ↓reduceIte]

/-- Successful execution of the C suffix supplies the exact join equation
used by the optimized candidate calculation. -/
theorem suffix_candidate {openings : Fin 8 → Fin 113} {a b c : Fin 113}
    {state finalState : State} (sorted : state.pool.Pairwise (· < ·))
    (outside : c ∉ List.ofFn openings)
    (accepted : follow (supplied openings ![a, b, c]) suffixC state = some finalState) :
    c ∈ innerCandidates openings state.pool := by
  simp only [suffixC, follow, supplied, Matrix.cons_val_two] at accepted
  obtain ⟨s1, a1, accepted⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨s2, a2, accepted⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨s3, a3, _⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨rt, p1, h1, rfl, _⟩ := step_tag_inv 2 4 a1
  obtain ⟨j3, p2, h2, rfl, _, _⟩ := step_opening_inv 3 3 none a2
  obtain ⟨j4, p3, h3, rfl, _, checked⟩ := step_opening_inv 4 2 (some 2) a3
  obtain ⟨present, rfl, rfl⟩ := takeEntry_data h1
  obtain ⟨first, rfl, rfl⟩ := takeEntry_data h2
  obtain ⟨second, rfl, rfl⟩ := takeEntry_data h3
  apply innerCandidates_complete openings state.pool c sorted present outside first second
  simpa [checkGroup, joinValue, afterOpening, afterTag] using of_decide_eq_true checked

theorem follow_head_member {supply : Event → Fin 113} {event : Event} {rest : List Event}
    {state finalState : State} (accepted : follow supply (event :: rest) state = some finalState) :
    supply event ∈ state.pool := by
  obtain ⟨next, stepped, _⟩ := Option.bind_eq_some_iff.mp accepted
  cases event with
  | tag group above =>
    obtain ⟨rank, pool, taken, _, _⟩ := step_tag_inv group above stepped
    exact (takeEntry_data taken).1
  | opening position above check =>
    obtain ⟨rank, pool, taken, _, _, _⟩ := step_opening_inv position above check stepped
    exact (takeEntry_data taken).1

/-- The actual four-mask DFS finds a plan whenever the pinned predicate has
one. This is existence of a tag plan, not existence of a later cap-valid plan. -/
theorem solveTags_complete {openings : Fin 8 → Fin 113} {tags : Fin 3 → Fin 113}
    (accepted : PQSB.TagAccepts 113 openings tags) : (solveTags openings).isSome := by
  have outside (index : Fin 3) : tags index ∉ List.ofFn openings := by
    intro present
    have disjoint := (List.nodup_append.mp (PQSB.nodup_of_tagAccepts accepted)).2.2
    exact disjoint (tags index) present (tags index) (List.mem_ofFn.mpr ⟨index, rfl⟩) rfl
  obtain ⟨finalState, full, _⟩ := follow_of_accepted accepted
  have tagsEq : tags = ![tags 0, tags 1, tags 2] := by
    funext index; fin_cases index <;> rfl
  rw [tagsEq] at full
  change follow (supplied openings ![tags 0, tags 1, tags 2])
    (prefixA ++ (prefixB ++ suffixC)) initial = some finalState at full
  rw [follow_append, follow_prefixA] at full
  obtain ⟨afterA, ranA, full⟩ := Option.bind_eq_some_iff.mp full
  rw [follow_append, follow_prefixB] at full
  obtain ⟨afterB, ranB, tail⟩ := Option.bind_eq_some_iff.mp full
  have sortedA := follow_pool_sorted _ _ (List.pairwise_lt_finRange 113) ranA
  have sortedB := follow_pool_sorted _ _ sortedA ranB
  apply solveTags_complete_branch openings (tags 0) (tags 1) (tags 2) afterA afterB finalState
  · simp only [outsideOpenings, List.mem_filter, decide_eq_true_eq]
    exact ⟨by simp [initial], outside 0⟩
  · exact ranA
  · have member : tags 1 ∈ afterA.pool := follow_head_member ranB
    simp only [outsideOpenings, List.mem_filter, decide_eq_true_eq]
    exact ⟨member, outside 1⟩
  · exact ranB
  · exact suffix_candidate sortedB (outside 2) tail
  · exact tail

theorem solveTags_isSome_iff (openings : Fin 8 → Fin 113) :
    (solveTags openings).isSome ↔ ∃ tags, PQSB.TagAccepts 113 openings tags := by
  constructor
  · intro found
    obtain ⟨solution, produced⟩ := Option.isSome_iff_exists.mp found
    exact ⟨solution.tags, (solveTags_sound openings solution produced).2⟩
  · rintro ⟨tags, accepted⟩
    exact solveTags_complete accepted

end PQSBImprove.Generator.TagPlanningCompleteness
