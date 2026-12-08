/- A source-shaped capped arrangement search for the pinned
qsb2/p2wsh_tags.py `arrangements` routine, specialized to AllBlCllllf / 422.
The independent model follows the mutable found counter, pool removal,
used-entry guards, witness numbers and delayed group checks. Python source
extraction and runtime correspondence remain external obligations. -/
module
public import PQSBImprove.Generator.Source
public import PQSBImprove.Segwit.ArrangementBridge

@[expose] public section
namespace PQSBImprove.Generator.ArrangementSearch
open Selection Finset

/-- The source's early exit is applied on entry to every recursive call. -/
def cappedSearch {E S : Type*} (cap : Nat) (children : E → S → List S) : List E → S → Nat → Nat
  | [], _, found => if cap < found then found else found + 1
  | event :: rest, state, found =>
      if cap < found then found else
        (children event state).foldl (fun total child => cappedSearch cap children rest child total) found

def leaves {E S : Type*} (children : E → S → List S) : List E → S → List S
  | [], state => [state]
  | event :: rest, state => (children event state).flatMap (leaves children rest)

private theorem capped_fold {S : Type*} (bound : Nat) (states : List S)
    (visit : S → Nat → Nat) (weight : S → Nat)
    (law : ∀ state found, found ≤ bound → visit state found = min bound (found + weight state))
    (found : Nat) (bounded : found ≤ bound) :
    states.foldl (fun total state => visit state total) found =
      min bound (found + (states.map weight).sum) := by
  induction states generalizing found with
  | nil => simp [Nat.min_eq_right bounded]
  | cons state rest ih =>
    rw [List.foldl_cons, law state found bounded, ih _ (Nat.min_le_left _ _)]
    simp only [List.map_cons, List.sum_cons]
    omega

/-- Exact cutoff semantics for every finite search tree, including an arbitrary
counter already accumulated by earlier siblings. No search-count premise occurs. -/
theorem cappedSearch_eq {E S : Type*} (cap : Nat) (children : E → S → List S)
    (events : List E) (state : S) (found : Nat) (bounded : found ≤ cap + 1) :
    cappedSearch cap children events state found =
      min (cap + 1) (found + (leaves children events state).length) := by
  induction events generalizing state found with
  | nil =>
    simp only [cappedSearch, leaves, List.length_singleton]
    split <;> omega
  | cons event rest ih =>
    simp only [cappedSearch, leaves]
    split
    next stopped => omega
    next running =>
      rw [capped_fold (cap + 1) (children event state)
        (fun child total => cappedSearch cap children rest child total)
        (fun child => (leaves children rest child).length)
        (fun child total bound => ih child total bound) found bounded]
      simp only [List.length_flatMap]

theorem accepted_cutoff_exact {E S : Type*} (cap : Nat) (children : E → S → List S)
    (events : List E) (state : S)
    (accepted : cappedSearch cap children events state 0 ≤ cap) :
    cappedSearch cap children events state 0 = (leaves children events state).length := by
  rw [cappedSearch_eq cap children events state 0 (by omega), Nat.zero_add] at *
  omega

private theorem labeled_count_bound {A B S : Type*} [DecidableEq A] [DecidableEq B]
    (accepted : Finset A) (states : List S) (label : S → B) (encode : A → B)
    (injective : Function.Injective encode)
    (present : ∀ value ∈ accepted, encode value ∈ states.map label) :
    accepted.card ≤ states.length := by
  have included : accepted.image encode ⊆ (states.map label).toFinset := by
    intro result member
    obtain ⟨value, member, same⟩ := mem_image.mp member
    exact same ▸ List.mem_toFinset.mpr (present value member)
  calc
    accepted.card = (accepted.image encode).card := (card_image_of_injective accepted injective).symm
    _ ≤ (states.map label).toFinset.card := card_le_card included
    _ ≤ (states.map label).length := List.toFinset_card_le _
    _ = states.length := List.length_map _

private theorem filtered_labeled_count_bound {A B S : Type*} [Fintype A]
    [DecidableEq A] [DecidableEq B] (predicate : A → Prop) [DecidablePred predicate]
    (states : List S) (label : S → B) (encode : A → B)
    (injective : Function.Injective encode)
    (present : ∀ value, predicate value → encode value ∈ states.map label) :
    (univ.filter predicate).card ≤ states.length :=
  labeled_count_bound (univ.filter predicate) states label encode injective
    fun value member => present value (mem_filter.mp member).2

inductive Event
  | tag (group : Fin 3) (above : Nat)
  | opening (position : Fin 8) (above : Nat) (check : Option (Fin 3))
  deriving DecidableEq, Repr

/-- The group checks occur at copy zero: positions 4, 5 and 6, in that order. -/
def events : List Event :=
  [.tag 0 3, .opening 0 2 none, .opening 1 1 none, .tag 1 3,
   .opening 2 2 none, .tag 2 4, .opening 3 3 none, .opening 4 2 (some 2),
   .opening 5 1 (some 1), .opening 6 0 (some 0), .opening 7 0 none]

theorem planning_events_certificate :
    Source.plan.map Source.Planning.events = some
      [.tag 0 3, .lookup 0 2 2 0, .lookup 0 1 1 1, .tag 1 3,
       .lookup 1 1 2 2, .tag 2 4, .lookup 2 1 3 3, .lookup 2 0 2 4,
       .lookup 1 0 1 5, .lookup 0 0 0 6, .free 0 7] := by decide +kernel

structure State where
  pool : List (Fin 113)
  usedOpenings : List (Fin 113) := []
  usedTags : List (Fin 113) := []
  ranks : Fin 3 → Nat := fun _ => 0
  above : Fin 3 → Nat := fun _ => 0
  numbers : Fin 8 → Nat := fun _ => 0

def initial : State := { pool := List.finRange 113 }

/-- Source join 4 reads positions [6,1,0]; joins 2 read [5,2] and [4,3]. -/
def joinValue (group : Fin 3) (numbers : Fin 8 → Nat) : Int :=
  if group = 0 then (numbers 6 : Int) - numbers 1 + numbers 0
  else if group = 1 then ((numbers 5 : Int) - numbers 2).natAbs
  else ((numbers 4 : Int) - numbers 3).natAbs

def checkGroup (group : Fin 3) (state : State) : Bool :=
  decide (joinValue group state.numbers - state.above group = (state.ranks group : Int))

def afterTag (state : State) (group : Fin 3) (above : Nat)
    (entry : Fin 113) (rank : Nat) (pool : List (Fin 113)) : State :=
  { state with
    pool := pool
    usedTags := entry :: state.usedTags
    ranks := Function.update state.ranks group rank
    above := Function.update state.above group above }

def afterOpening (state : State) (position : Fin 8) (above : Nat)
    (entry : Fin 113) (rank : Nat) (pool : List (Fin 113)) : State :=
  { state with
    pool := pool
    usedOpenings := entry :: state.usedOpenings
    numbers := Function.update state.numbers position (rank + above) }

/-- The source copies the pool and removes one occurrence after computing its
index. The used sets are represented by lists; only membership is observed. -/
def step (event : Event) (entry : Fin 113) (state : State) : Option State :=
  match event with
  | .tag group above =>
      if entry ∈ state.usedTags ∨ entry ∉ state.pool then none else
        some (afterTag state group above entry (state.pool.idxOf entry) (state.pool.erase entry))
  | .opening position above check =>
      if entry ∈ state.usedOpenings ∨ entry ∉ state.pool then none else
        let next := afterOpening state position above entry (state.pool.idxOf entry) (state.pool.erase entry)
        if check.all (fun group => checkGroup group next) then some next else none

def choices (openings tags : List (Fin 113)) : Event → List (Fin 113)
  | .tag _ _ => tags
  | .opening _ _ _ => openings

def children (openings tags : List (Fin 113)) (event : Event) (state : State) : List State :=
  (choices openings tags event).filterMap fun entry => step event entry state

def arrangements (openings tags : List (Fin 113)) (cap : Nat) : Nat :=
  cappedSearch cap (children openings tags) events initial 0

/-- The counter is exactly the number of successful leaves, capped at cap+1. -/
theorem arrangements_eq (openings tags : List (Fin 113)) (cap : Nat) :
    arrangements openings tags cap =
      min (cap + 1) (leaves (children openings tags) events initial).length := by
  simpa only [arrangements, Nat.zero_add] using
    cappedSearch_eq cap (children openings tags) events initial 0 (Nat.zero_le _)

theorem arrangements_accepted_exact (openings tags : List (Fin 113)) (cap : Nat)
    (accepted : arrangements openings tags cap ≤ cap) :
    arrangements openings tags cap = (leaves (children openings tags) events initial).length :=
  accepted_cutoff_exact cap (children openings tags) events initial accepted

theorem takeEntry_data {pool rest : List (Fin 113)} {entry : Fin 113} {rank : Nat}
    (taken : PQSB.takeEntry pool entry = some (rank, rest)) :
    entry ∈ pool ∧ rank = pool.idxOf entry ∧ rest = pool.erase entry := by
  unfold PQSB.takeEntry at taken
  split at taken
  next member =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj taken)
    exact ⟨member, rfl, rfl⟩
  next => contradiction

theorem step_tag {state : State} {entry : Fin 113} {rank : Nat} {pool : List (Fin 113)}
    (group : Fin 3) (above : Nat)
    (taken : PQSB.takeEntry state.pool entry = some (rank, pool))
    (fresh : entry ∉ state.usedTags) :
    step (.tag group above) entry state = some (afterTag state group above entry rank pool) := by
  obtain ⟨member, rfl, rfl⟩ := takeEntry_data taken
  simp only [step, fresh, member, not_true_eq_false, or_self, ↓reduceIte]

theorem step_opening {state : State} {entry : Fin 113} {rank : Nat} {pool : List (Fin 113)}
    (position : Fin 8) (above : Nat) (check : Option (Fin 3))
    (taken : PQSB.takeEntry state.pool entry = some (rank, pool))
    (fresh : entry ∉ state.usedOpenings)
    (checked : check.all (fun group => checkGroup group (afterOpening state position above entry rank pool)) = true) :
    step (.opening position above check) entry state =
      some (afterOpening state position above entry rank pool) := by
  obtain ⟨member, rfl, rfl⟩ := takeEntry_data taken
  simp only [step, fresh, member, not_true_eq_false, or_self, ↓reduceIte, checked]

def supplied (openings : Fin 8 → Fin 113) (tags : Fin 3 → Fin 113) : Event → Fin 113
  | .tag group _ => tags group
  | .opening position _ _ => openings position

def follow (supply : Event → Fin 113) : List Event → State → Option State
  | [], state => some state
  | event :: rest, state => (step event (supply event) state).bind (follow supply rest)

/-- Every successful prescribed path whose candidates occur in the source
input lists is among the uncapped search leaves. -/
theorem follow_mem_leaves (openings tags : List (Fin 113)) (supply : Event → Fin 113)
    (available : ∀ event, supply event ∈ choices openings tags event)
    (schedule : List Event) (state finalState : State)
    (run : follow supply schedule state = some finalState) :
    finalState ∈ leaves (children openings tags) schedule state := by
  induction schedule generalizing state with
  | nil =>
    have same := Option.some.inj run
    subst finalState
    simp [leaves]
  | cons event rest ih =>
    obtain ⟨next, taken, tail⟩ := Option.bind_eq_some_iff.mp run
    apply List.mem_flatMap.mpr
    refine ⟨next, ?_, ih next tail⟩
    exact List.mem_filterMap.mpr ⟨supply event, available event, taken⟩

def outcome (state : State) : List (Fin 113) × List (Fin 113) :=
  (state.usedOpenings.reverse, state.usedTags.reverse)

def pairLists (pair : (Fin 8 → Fin 113) × (Fin 3 → Fin 113)) :
    List (Fin 113) × List (Fin 113) := (List.ofFn pair.1, List.ofFn pair.2)

theorem pairLists_injective : Function.Injective pairLists := by
  intro left right same
  exact Prod.ext (List.ofFn_inj.mp (congrArg Prod.fst same))
    (List.ofFn_inj.mp (congrArg Prod.snd same))

/-- Every upstream accepted pair survives the source's earlier group checks.
The proof follows all eleven removals and retains the selected order in the
actual source-model state; it does not invoke the optimized upstream search. -/
theorem follow_of_accepted {openings : Fin 8 → Fin 113} {tags : Fin 3 → Fin 113}
    (accepted : PQSB.TagAccepts 113 openings tags) :
    ∃ finalState, follow (supplied openings tags) events initial = some finalState ∧
      outcome finalState = pairLists (openings, tags) := by
  have openInj := PQSB.injective_of_tagAccepts accepted
  have tagInj := PQSB.injective_tags_of_tagAccepts accepted
  obtain ⟨w, rest, run⟩ := PQSB.tagAccepts_iff.mp accepted
  obtain ⟨p1, rt1, j0, p2, j1, p3, p4, rt2, j2, p5, p6, rt3, j3, p7, j4, p8,
    j5, p9, j6, p10, j7, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    rfl, c1, c2, c3⟩ := PQSB.tagPoolRun_eq_some_iff.mp run
  let s1 := afterTag initial 0 3 (tags 0) rt1 p1
  let s2 := afterOpening s1 0 2 (openings 0) j0 p2
  let s3 := afterOpening s2 1 1 (openings 1) j1 p3
  let s4 := afterTag s3 1 3 (tags 1) rt2 p4
  let s5 := afterOpening s4 2 2 (openings 2) j2 p5
  let s6 := afterTag s5 2 4 (tags 2) rt3 p6
  let s7 := afterOpening s6 3 3 (openings 3) j3 p7
  let s8 := afterOpening s7 4 2 (openings 4) j4 p8
  let s9 := afterOpening s8 5 1 (openings 5) j5 p9
  let s10 := afterOpening s9 6 0 (openings 6) j6 p10
  let s11 := afterOpening s10 7 0 (openings 7) j7 rest
  have checkC : checkGroup 2 s8 = true := by
    apply decide_eq_true (p := joinValue 2 s8.numbers - s8.above 2 = (s8.ranks 2 : Int))
    simpa [joinValue, s8, s7, s6, afterTag, afterOpening,
      PQSB.tagJoin3, PQSB.tagNumbers, PQSB.tagAbove] using c3.symm
  have checkB : checkGroup 1 s9 = true := by
    apply decide_eq_true (p := joinValue 1 s9.numbers - s9.above 1 = (s9.ranks 1 : Int))
    simpa [joinValue, s9, s8, s7, s6, s5, s4, afterTag, afterOpening,
      PQSB.tagJoin2, PQSB.tagNumbers, PQSB.tagAbove] using c2.symm
  have checkA : checkGroup 0 s10 = true := by
    apply decide_eq_true (p := joinValue 0 s10.numbers - s10.above 0 = (s10.ranks 0 : Int))
    simpa [joinValue, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, afterTag, afterOpening,
      PQSB.tagJoin1, PQSB.tagNumbers, PQSB.tagAbove] using c1.symm
  have a1 : step (.tag 0 3) (tags 0) initial = some s1 :=
    step_tag 0 3 h1 (by simp [initial])
  have a2 : step (.opening 0 2 none) (openings 0) s1 = some s2 :=
    step_opening 0 2 none h2 (by simp [s1, afterTag, initial]) rfl
  have a3 : step (.opening 1 1 none) (openings 1) s2 = some s3 :=
    step_opening 1 1 none h3 (by simp [s2, s1, afterOpening, afterTag, initial, openInj.eq_iff]) rfl
  have a4 : step (.tag 1 3) (tags 1) s3 = some s4 :=
    step_tag 1 3 h4 (by simp [s3, s2, s1, afterOpening, afterTag, initial, tagInj.eq_iff])
  have a5 : step (.opening 2 2 none) (openings 2) s4 = some s5 :=
    step_opening 2 2 none h5
      (by simp [s4, s3, s2, s1, afterOpening, afterTag, initial, openInj.eq_iff]) rfl
  have a6 : step (.tag 2 4) (tags 2) s5 = some s6 :=
    step_tag 2 4 h6
      (by simp [s5, s4, s3, s2, s1, afterOpening, afterTag, initial, tagInj.eq_iff])
  have a7 : step (.opening 3 3 none) (openings 3) s6 = some s7 :=
    step_opening 3 3 none h7
      (by simp [s6, s5, s4, s3, s2, s1, afterOpening, afterTag, initial, openInj.eq_iff]) rfl
  have a8 : step (.opening 4 2 (some 2)) (openings 4) s7 = some s8 :=
    step_opening 4 2 (some 2) h8
      (by simp [s7, s6, s5, s4, s3, s2, s1, afterOpening, afterTag, initial, openInj.eq_iff]) checkC
  have a9 : step (.opening 5 1 (some 1)) (openings 5) s8 = some s9 :=
    step_opening 5 1 (some 1) h9
      (by simp [s8, s7, s6, s5, s4, s3, s2, s1, afterOpening, afterTag, initial, openInj.eq_iff]) checkB
  have a10 : step (.opening 6 0 (some 0)) (openings 6) s9 = some s10 :=
    step_opening 6 0 (some 0) h10
      (by simp [s9, s8, s7, s6, s5, s4, s3, s2, s1, afterOpening, afterTag, initial, openInj.eq_iff]) checkA
  have a11 : step (.opening 7 0 none) (openings 7) s10 = some s11 :=
    step_opening 7 0 none h11
      (by simp [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, afterOpening, afterTag, initial, openInj.eq_iff]) rfl
  refine ⟨s11, ?_, ?_⟩
  · simp only [events, follow, supplied]
    rw [a1, Option.bind_some, a2, Option.bind_some, a3, Option.bind_some,
      a4, Option.bind_some, a5, Option.bind_some, a6, Option.bind_some,
      a7, Option.bind_some, a8, Option.bind_some, a9, Option.bind_some,
      a10, Option.bind_some, a11, Option.bind_some]
  · simp [outcome, pairLists, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
      afterOpening, afterTag, initial, List.ofFn_succ]

theorem arrangement_mem_outcomes (openings tags : List (Fin 113))
    (pair : (Fin 8 → Fin 113) × (Fin 3 → Fin 113))
    (arrangement : PQSB.IsTagArrangement 113 openings.toFinset tags.toFinset pair.1 pair.2) :
    pairLists pair ∈ (leaves (children openings tags) events initial).map outcome := by
  obtain ⟨_, openingRange, _, tagMembers, accepted⟩ := arrangement
  obtain ⟨finalState, run, retained⟩ := follow_of_accepted accepted
  have available : ∀ event, supplied pair.1 pair.2 event ∈ choices openings tags event := by
    intro event
    cases event with
    | tag group above => exact List.mem_toFinset.mp (tagMembers group)
    | opening position above check =>
      apply List.mem_toFinset.mp
      change pair.1 position ∈ openings.toFinset
      rw [← openingRange]
      exact mem_image_of_mem pair.1 (mem_univ position)
  exact List.mem_map.mpr ⟨finalState,
    follow_mem_leaves openings tags (supplied pair.1 pair.2) available events initial finalState run,
    retained⟩

attribute [local irreducible] leaves children step initial events

/-- Distinct accepted order/aim pairs map injectively to distinct leaf labels.
Repeated input candidates can only increase the number of enumerated leaves,
so this lower-bound theorem does not even require the input lists to be Nodup. -/
theorem count_le_leaves (openings tags : List (Fin 113)) :
    PQSB.tagArrangementCount 113 openings.toFinset tags.toFinset ≤
      (leaves (children openings tags) events initial).length := by
  exact filtered_labeled_count_bound
    (fun pair : (Fin 8 → Fin 113) × (Fin 3 → Fin 113) =>
      PQSB.IsTagArrangement 113 openings.toFinset tags.toFinset pair.1 pair.2)
    (leaves (children openings tags) events initial) outcome pairLists pairLists_injective
    (arrangement_mem_outcomes openings tags)

/-- If the production-shaped counter accepts a cap, every upstream arrangement
has been counted before the cutoff. The counted predicate is not a premise. -/
theorem count_le_of_accepted_cap (openings tags : List (Fin 113)) (cap : Nat)
    (accepted : arrangements openings tags cap ≤ cap) :
    PQSB.tagArrangementCount 113 openings.toFinset tags.toFinset ≤ cap := by
  have count := count_le_leaves openings tags
  rw [← arrangements_accepted_exact openings tags cap accepted] at count
  exact count.trans accepted

theorem cap_one_sound (openings tags : List (Fin 113))
    (accepted : arrangements openings tags 1 ≤ 1) :
    PQSB.tagArrangementCount 113 openings.toFinset tags.toFinset ≤ 1 :=
  count_le_of_accepted_cap openings tags 1 accepted

theorem released_count_eq_one (openings : Fin 8 → Fin 113) (tags : Fin 3 → Fin 113)
    (valid : PQSB.TagAccepts 113 openings tags)
    (accepted : arrangements (List.ofFn openings) (List.ofFn tags) 1 ≤ 1) :
    PQSB.tagArrangementCount 113 (univ.image openings) (univ.image tags) = 1 := by
  have bound := cap_one_sound (List.ofFn openings) (List.ofFn tags) accepted
  have positive := PQSB.one_le_tagArrangementCount valid
  rw [← Fin.univ_image_def, ← Fin.univ_image_def] at bound
  exact Nat.le_antisymm bound positive

end PQSBImprove.Generator.ArrangementSearch
