/- Exact finite counting of the source-shaped arrangement search.
Distinct candidate lists prevent repeated branches; eight opening candidates
are required because the upstream arrangement predicate uses their entire
set. This is a proof about the independent source model, not Python runtime
extraction or a new numeric enumeration certificate. -/
import PQSBImprove.Generator.TagPlanning

namespace PQSBImprove.Generator.ArrangementExact
open Selection ArrangementSearch TagPlanning Finset

def openingCount : List Event → Nat
  | [] => 0
  | .tag _ _ :: rest => openingCount rest
  | .opening _ _ _ :: rest => openingCount rest + 1

def tagCount : List Event → Nat
  | [] => 0
  | .tag _ _ :: rest => tagCount rest + 1
  | .opening _ _ _ :: rest => tagCount rest

theorem step_history {event : Event} {entry : Fin 113} {state next : State}
    (taken : step event entry state = some next) :
    (match event with
      | .tag _ _ => next.usedOpenings = state.usedOpenings ∧ next.usedTags = entry :: state.usedTags
      | .opening _ _ _ => next.usedOpenings = entry :: state.usedOpenings ∧ next.usedTags = state.usedTags) := by
  cases event with
  | tag group above =>
    obtain ⟨_, _, _, rfl, _⟩ := step_tag_inv group above taken
    exact ⟨rfl, rfl⟩
  | opening position above check =>
    obtain ⟨_, _, _, rfl, _, _⟩ := step_opening_inv position above check taken
    exact ⟨rfl, rfl⟩

/-- Every successful branch records its selected entry in its history. -/
theorem step_entry_injective {event : Event} {left right : Fin 113} {state a b : State}
    (first : step event left state = some a) (second : step event right state = some b)
    (openings : a.usedOpenings = b.usedOpenings) (tags : a.usedTags = b.usedTags) : left = right := by
  have leftHistory := step_history first
  have rightHistory := step_history second
  cases event with
  | tag group above =>
    rw [leftHistory.2, rightHistory.2] at tags
    exact (List.cons.inj tags).1
  | opening position above check =>
    rw [leftHistory.1, rightHistory.1] at openings
    exact (List.cons.inj openings).1

theorem choices_nodup (openings tags : List (Fin 113)) (openDistinct : openings.Nodup)
    (tagDistinct : tags.Nodup) (event : Event) : (choices openings tags event).Nodup := by
  cases event <;> assumption

theorem children_nodup (openings tags : List (Fin 113)) (openDistinct : openings.Nodup)
    (tagDistinct : tags.Nodup) (event : Event) (state : State) :
    (children openings tags event state).Nodup := by
  apply List.Nodup.filterMap ?_ (choices_nodup openings tags openDistinct tagDistinct event)
  intro left right next first second
  exact step_entry_injective first second rfl rfl

/-- Removing exactly the later recorded choices recovers the starting
history. This is enough to distinguish sibling leaves without comparing
all implementation-state fields. -/
theorem leaf_history (openings tags : List (Fin 113)) (schedule : List Event)
    (state finalState : State) (member : finalState ∈ leaves (children openings tags) schedule state) :
    finalState.usedOpenings.drop (openingCount schedule) = state.usedOpenings ∧
      finalState.usedTags.drop (tagCount schedule) = state.usedTags := by
  induction schedule generalizing state with
  | nil =>
    have same : finalState = state := by simpa only [leaves, List.mem_singleton] using member
    subst finalState
    exact ⟨rfl, rfl⟩
  | cons event rest ih =>
    obtain ⟨next, child, tail⟩ := List.mem_flatMap.mp member
    obtain ⟨entry, _, taken⟩ := List.mem_filterMap.mp child
    have history := step_history taken
    have restHistory := ih next tail
    cases event with
    | tag group above =>
      refine ⟨restHistory.1.trans history.1, ?_⟩
      change finalState.usedTags.drop (tagCount rest + 1) = state.usedTags
      rw [← List.drop_drop, restHistory.2, history.2]
      rfl
    | opening position above check =>
      refine ⟨?_, restHistory.2.trans history.2⟩
      change finalState.usedOpenings.drop (openingCount rest + 1) = state.usedOpenings
      rw [← List.drop_drop, restHistory.1, history.1]
      rfl

theorem children_eq_of_leaf_outcome (openings tags : List (Fin 113)) (event : Event)
    (schedule : List Event) (state left right a b : State)
    (leftChild : left ∈ children openings tags event state)
    (rightChild : right ∈ children openings tags event state)
    (leftLeaf : a ∈ leaves (children openings tags) schedule left)
    (rightLeaf : b ∈ leaves (children openings tags) schedule right)
    (same : outcome a = outcome b) : left = right := by
  obtain ⟨leftEntry, _, leftStep⟩ := List.mem_filterMap.mp leftChild
  obtain ⟨rightEntry, _, rightStep⟩ := List.mem_filterMap.mp rightChild
  have leftHistory := leaf_history openings tags schedule left a leftLeaf
  have rightHistory := leaf_history openings tags schedule right b rightLeaf
  have opens : a.usedOpenings = b.usedOpenings :=
    List.reverse_injective (congrArg Prod.fst same)
  have tags : a.usedTags = b.usedTags :=
    List.reverse_injective (congrArg Prod.snd same)
  have openChildren : left.usedOpenings = right.usedOpenings :=
    leftHistory.1.symm.trans ((congrArg (List.drop (openingCount schedule)) opens).trans rightHistory.1)
  have tagChildren : left.usedTags = right.usedTags :=
    leftHistory.2.symm.trans ((congrArg (List.drop (tagCount schedule)) tags).trans rightHistory.2)
  have entries := step_entry_injective leftStep rightStep openChildren tagChildren
  subst rightEntry
  exact Option.some.inj (leftStep.symm.trans rightStep)

/-- Distinct source candidate lists enumerate each final history at most
once. This remains true for arbitrary schedules and initial states. -/
theorem outcomes_nodup (openings tags : List (Fin 113)) (openDistinct : openings.Nodup)
    (tagDistinct : tags.Nodup) (schedule : List Event) (state : State) :
    ((leaves (children openings tags) schedule state).map outcome).Nodup := by
  induction schedule generalizing state with
  | nil => simp [leaves]
  | cons event rest ih =>
    rw [leaves, List.map_flatMap, List.nodup_flatMap]
    refine ⟨fun child _ => ih child, ?_⟩
    apply (children_nodup openings tags openDistinct tagDistinct event state).imp_of_mem
    intro left right leftMember rightMember different label first second
    obtain ⟨a, leftLeaf, aLabel⟩ := List.mem_map.mp first
    obtain ⟨b, rightLeaf, bLabel⟩ := List.mem_map.mp second
    exact different (children_eq_of_leaf_outcome openings tags event rest state left right a b
      leftMember rightMember leftLeaf rightLeaf (aLabel.trans bLabel.symm))

/-- Recover the actual eleven selected candidates from a successful leaf.
The reconstructed position vectors follow precisely that path, with no
replacement by a different accepted arrangement. -/
theorem leaf_follow (openings tags : List (Fin 113)) (finalState : State)
    (member : finalState ∈ leaves (children openings tags) events initial) :
    ∃ selected : Fin 8 → Fin 113, ∃ aims : Fin 3 → Fin 113,
      (∀ index, selected index ∈ openings) ∧ (∀ index, aims index ∈ tags) ∧
        follow (supplied selected aims) events initial = some finalState := by
  simp only [events, leaves, children, choices, List.mem_flatMap, List.mem_filterMap,
    List.mem_singleton] at member
  obtain ⟨s1, ⟨t0, mt0, a1⟩, s2, ⟨o0, mo0, a2⟩, s3, ⟨o1, mo1, a3⟩,
    s4, ⟨t1, mt1, a4⟩, s5, ⟨o2, mo2, a5⟩, s6, ⟨t2, mt2, a6⟩,
    s7, ⟨o3, mo3, a7⟩, s8, ⟨o4, mo4, a8⟩, s9, ⟨o5, mo5, a9⟩,
    s10, ⟨o6, mo6, a10⟩, s11, ⟨o7, mo7, a11⟩, rfl⟩ := member
  let selected : Fin 8 → Fin 113 := ![o0, o1, o2, o3, o4, o5, o6, o7]
  let aims : Fin 3 → Fin 113 := ![t0, t1, t2]
  refine ⟨selected, aims, ?_, ?_, ?_⟩
  · intro index
    fin_cases index <;> assumption
  · intro index
    fin_cases index <;> assumption
  · simp only [events, follow, supplied]
    dsimp [selected, aims]
    rw [a1, Option.bind_some, a2, Option.bind_some, a3, Option.bind_some,
      a4, Option.bind_some, a5, Option.bind_some, a6, Option.bind_some,
      a7, Option.bind_some, a8, Option.bind_some, a9, Option.bind_some,
      a10, Option.bind_some, a11, Option.bind_some]

/-- With exactly eight distinct source opening candidates, every successful
leaf uses their entire set and is an upstream arrangement. Tags may be drawn
from a larger candidate list; their membership and injectivity are retained. -/
theorem leaf_arrangement (openings tags : List (Fin 113))
    (openDistinct : openings.Nodup) (eight : openings.length = 8) (finalState : State)
    (member : finalState ∈ leaves (children openings tags) events initial) :
    ∃ pair : (Fin 8 → Fin 113) × (Fin 3 → Fin 113),
      PQSB.IsTagArrangement 113 openings.toFinset tags.toFinset pair.1 pair.2 ∧
        outcome finalState = pairLists pair := by
  obtain ⟨selected, aims, openMembers, tagMembers, followed⟩ := leaf_follow openings tags finalState member
  have accepted := accepted_of_follow followed
  have openInjective := PQSB.injective_of_tagAccepts accepted
  have tagInjective := PQSB.injective_tags_of_tagAccepts accepted
  have included : univ.image selected ⊆ openings.toFinset := by
    intro entry present
    obtain ⟨index, _, rfl⟩ := mem_image.mp present
    exact List.mem_toFinset.mpr (openMembers index)
  have equal : univ.image selected = openings.toFinset := by
    apply eq_of_subset_of_card_le included
    rw [List.toFinset_card_of_nodup openDistinct, eight,
      card_image_of_injective univ openInjective]
    simp
  refine ⟨(selected, aims), ⟨openInjective, equal, tagInjective, ?_, accepted⟩,
    (follow_to_tagPoolRun followed).2⟩
  intro index
  exact List.mem_toFinset.mpr (tagMembers index)

private theorem reverse_count_bound {A S B : Type*} [DecidableEq A] [DecidableEq B]
    (accepted : Finset A) (states : List S) (label : S → B) (encode : A → B)
    (distinct : (states.map label).Nodup)
    (present : ∀ state ∈ states, ∃ value ∈ accepted, label state = encode value) :
    states.length ≤ accepted.card := by
  have included : (states.map label).toFinset ⊆ accepted.image encode := by
    intro value member
    obtain ⟨state, member, same⟩ := List.mem_map.mp (List.mem_toFinset.mp member)
    obtain ⟨acceptedValue, acceptedMember, encoded⟩ := present state member
    exact mem_image.mpr ⟨acceptedValue, acceptedMember, encoded.symm.trans same⟩
  calc
    _ = (states.map label).length := (List.length_map label).symm
    _ = (states.map label).toFinset.card := (List.toFinset_card_of_nodup distinct).symm
    _ ≤ (accepted.image encode).card := card_le_card included
    _ ≤ accepted.card := card_image_le

private theorem filtered_reverse_count_bound {A S B : Type*} [Fintype A]
    [DecidableEq A] [DecidableEq B] (predicate : A → Prop) [DecidablePred predicate]
    (states : List S) (label : S → B) (encode : A → B) (distinct : (states.map label).Nodup)
    (present : ∀ state ∈ states, ∃ value, predicate value ∧ label state = encode value) :
    states.length ≤ (univ.filter predicate).card := by
  apply reverse_count_bound (univ.filter predicate) states label encode distinct
  intro state member
  obtain ⟨value, accepted, same⟩ := present state member
  exact ⟨value, mem_filter.mpr ⟨mem_univ _, accepted⟩, same⟩

attribute [local irreducible] leaves children step initial events PQSB.IsTagArrangement

/-- Reverse counting direction: no successful source leaf is extraneous
and no accepted outcome is counted twice. -/
theorem leaves_le_count (openings tags : List (Fin 113))
    (openDistinct : openings.Nodup) (tagDistinct : tags.Nodup) (eight : openings.length = 8) :
    (leaves (children openings tags) events initial).length ≤
      PQSB.tagArrangementCount 113 openings.toFinset tags.toFinset := by
  classical
  exact filtered_reverse_count_bound
    (fun pair : (Fin 8 → Fin 113) × (Fin 3 → Fin 113) =>
      PQSB.IsTagArrangement 113 openings.toFinset tags.toFinset pair.1 pair.2)
    (leaves (children openings tags) events initial) outcome pairLists
    (outcomes_nodup openings tags openDistinct tagDistinct events initial)
    (leaf_arrangement openings tags openDistinct eight)

theorem leaves_count_eq (openings tags : List (Fin 113))
    (openDistinct : openings.Nodup) (tagDistinct : tags.Nodup) (eight : openings.length = 8) :
    (leaves (children openings tags) events initial).length =
      PQSB.tagArrangementCount 113 openings.toFinset tags.toFinset :=
  Nat.le_antisymm (leaves_le_count openings tags openDistinct tagDistinct eight)
    (count_le_leaves openings tags)

/-- Exact source cutoff, with the mathematical arrangement count rather
than the implementation search-tree leaf count. -/
theorem arrangements_exact (openings tags : List (Fin 113)) (cap : Nat)
    (openDistinct : openings.Nodup) (tagDistinct : tags.Nodup) (eight : openings.length = 8) :
    arrangements openings tags cap =
      min (cap + 1) (PQSB.tagArrangementCount 113 openings.toFinset tags.toFinset) := by
  rw [arrangements_eq, leaves_count_eq openings tags openDistinct tagDistinct eight]

theorem cap_accepts_iff (openings tags : List (Fin 113)) (cap : Nat)
    (openDistinct : openings.Nodup) (tagDistinct : tags.Nodup) (eight : openings.length = 8) :
    arrangements openings tags cap ≤ cap ↔
      PQSB.tagArrangementCount 113 openings.toFinset tags.toFinset ≤ cap := by
  rw [arrangements_exact openings tags cap openDistinct tagDistinct eight]
  omega

theorem arrangements_ofFn_exact (openings : Fin 8 → Fin 113) (tags : Fin 3 → Fin 113)
    (cap : Nat) (openInjective : Function.Injective openings) (tagInjective : Function.Injective tags) :
    arrangements (List.ofFn openings) (List.ofFn tags) cap =
      min (cap + 1) (PQSB.tagArrangementCount 113 (univ.image openings) (univ.image tags)) := by
  have exactCount := arrangements_exact (List.ofFn openings) (List.ofFn tags) cap
    (List.nodup_ofFn.mpr openInjective) (List.nodup_ofFn.mpr tagInjective) (by simp)
  simpa only [← Fin.univ_image_def] using exactCount

/-- The pinned example's already-proved mathematical count now determines
the source-shaped counter without re-enumerating its search tree. -/
theorem example_exact (cap : Nat) :
    arrangements (List.ofFn PQSB.tagExample) (List.ofFn PQSB.tagExampleTags) cap = 1 := by
  rw [arrangements_ofFn_exact PQSB.tagExample PQSB.tagExampleTags cap
    (PQSB.injective_of_tagAccepts PQSB.tagAccepts_example)
    (PQSB.injective_tags_of_tagAccepts PQSB.tagAccepts_example), PQSB.tagArrangementCount_example]
  omega

theorem example_count :
    arrangements (List.ofFn PQSB.tagExample) (List.ofFn PQSB.tagExampleTags) 1 ≤ 1 :=
  (example_exact 1).le

end PQSBImprove.Generator.ArrangementExact
