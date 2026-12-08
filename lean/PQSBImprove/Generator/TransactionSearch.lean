/- The pinned TagLock.try_tx candidate pass. Its cache stores actual digest
values, requests after before at each position, stops at the first empty row,
and assigns rows in original position order. The digest function is fixed
for one transaction. No signing distribution or Python runtime proof is
assumed here. -/
import PQSBImprove.Generator.SigningSearch
import PQSBImprove.Generator.SourceMatches
import PQSBImprove.Generator.TagPlanning
namespace PQSBImprove.Generator.TransactionSearch

abbrev Position := Fin 8
abbrev Coordinate := Fin 9

structure Cache (Digest : Type) where
  values : Coordinate → Option Digest
  queries : List Coordinate

def emptyCache : Cache Digest := ⟨fun _ => none, []⟩

def Cache.Sound (digest : Coordinate → Digest) (cache : Cache Digest) : Prop :=
  (∀ key value, cache.values key = some value → value = digest key) ∧
  cache.queries.Nodup ∧ ∀ key ∈ cache.queries, (cache.values key).isSome

/-- A cache miss makes one digest request; a hit reuses its stored value. -/
def access (digest : Coordinate → Digest) (key : Coordinate)
    (cache : Cache Digest) : Digest × Cache Digest :=
  match cache.values key with
  | some value => (value, cache)
  | none => (digest key, ⟨Function.update cache.values key (some (digest key)),
      cache.queries ++ [key]⟩)

theorem empty_sound (digest : Coordinate → Digest) : (emptyCache : Cache Digest).Sound digest := by
  simp [Cache.Sound, emptyCache]

theorem access_value (digest : Coordinate → Digest) (key : Coordinate)
    (cache : Cache Digest) (sound : cache.Sound digest) :
    (access digest key cache).1 = digest key := by
  unfold access
  split
  next value found => exact sound.1 key value found
  next => rfl

theorem access_sound (digest : Coordinate → Digest) (key : Coordinate)
    (cache : Cache Digest) (sound : cache.Sound digest) :
    (access digest key cache).2.Sound digest := by
  unfold access
  split
  next => exact sound
  next missing =>
    have fresh : key ∉ cache.queries := by
      intro present
      simpa [missing] using sound.2.2 key present
    refine ⟨?_, ?_, ?_⟩
    · intro other value found
      by_cases equal : other = key
      · subst other
        simpa using found.symm
      · exact sound.1 other value (by simpa [Function.update_of_ne equal] using found)
    · simpa using sound.2.1.concat fresh
    · intro other present
      simp only [List.mem_append, List.mem_singleton] at present
      rcases present with previous | equal
      · have unequal : other ≠ key := by intro same; subst other; exact fresh previous
        simpa [Function.update_of_ne unequal] using sound.2.2 other previous
      · subst other
        simp

theorem cache_query_bound (digest : Coordinate → Digest) (cache : Cache Digest)
    (sound : cache.Sound digest) : cache.queries.length ≤ 9 := by
  simpa using sound.2.1.length_le_card

abbrev Rows (Candidate : Type) := Position → List Candidate

def candidates (digest : Coordinate → Digest)
    (lookup : Position → Digest → Digest → List Candidate) : Rows Candidate :=
  fun position => lookup position (digest position.succ) (digest position.castSucc)

/-- The uncached pass retains early rejection and original-position updates.
Order may be any complete traversal, including the stable length sort. -/
def collectPure (rows : Rows Candidate) : List Position → Rows Candidate → Option (Rows Candidate)
  | [], filled => some filled
  | position :: rest, filled =>
      if (rows position).isEmpty then none
      else collectPure rows rest (Function.update filled position (rows position))

def collect (digest : Coordinate → Digest)
    (lookup : Position → Digest → Digest → List Candidate) :
    List Position → Rows Candidate → Cache Digest → Option (Rows Candidate) × Cache Digest
  | [], filled, cache => (some filled, cache)
  | position :: rest, filled, cache =>
      let after := access digest position.succ cache
      let before := access digest position.castSucc after.2
      let row := lookup position after.1 before.1
      if row.isEmpty then (none, before.2)
      else collect digest lookup rest (Function.update filled position row) before.2

/-- The cache preserves the full candidate-pass result and never repeats a
digest request, including when the pass terminates early. -/
theorem collect_refines (digest : Coordinate → Digest)
    (lookup : Position → Digest → Digest → List Candidate)
    (order : List Position) (filled : Rows Candidate) (cache : Cache Digest)
    (sound : cache.Sound digest) :
    (collect digest lookup order filled cache).1 =
      collectPure (candidates digest lookup) order filled ∧
    (collect digest lookup order filled cache).2.Sound digest := by
  induction order generalizing filled cache with
  | nil => exact ⟨rfl, sound⟩
  | cons position rest ih =>
    have afterSound := access_sound digest position.succ cache sound
    have beforeSound := access_sound digest position.castSucc
      (access digest position.succ cache).2 afterSound
    have afterValue := access_value digest position.succ cache sound
    have beforeValue := access_value digest position.castSucc
      (access digest position.succ cache).2 afterSound
    simp only [collect, afterValue, beforeValue, collectPure, candidates]
    split
    next empty =>
      simp only [empty, ↓reduceIte]
      exact ⟨trivial, beforeSound⟩
    next nonempty =>
      simp only [nonempty, Bool.false_eq_true, ↓reduceIte]
      exact ih _ _ beforeSound

/-- Successful passes fill exactly the positions visited. Repeated visits
are allowed and return the same fixed row. -/
theorem collectPure_sound (rows : Rows Candidate) (order : List Position)
    (filled output : Rows Candidate) (accepted : collectPure rows order filled = some output) :
    (∀ position ∈ order, rows position ≠ []) ∧
    ∀ position, output position = if position ∈ order then rows position else filled position := by
  induction order generalizing filled output with
  | nil =>
    cases Option.some.inj accepted
    simp
  | cons head rest ih =>
    simp only [collectPure] at accepted
    split at accepted
    next => contradiction
    next nonempty =>
      obtain ⟨restNonempty, values⟩ := ih _ _ accepted
      refine ⟨?_, ?_⟩
      · intro position present
        simp only [List.mem_cons] at present
        rcases present with equal | later
        · subst position
          intro empty
          exact nonempty (by simp [empty])
        · exact restNonempty position later
      · intro position
        rw [values]
        by_cases later : position ∈ rest
        · simp [later]
        · by_cases equal : position = head <;> simp [later, equal]

theorem collectPure_complete (rows : Rows Candidate) (order : List Position)
    (filled : Rows Candidate) (nonempty : ∀ position ∈ order, rows position ≠ []) :
    (collectPure rows order filled).isSome := by
  induction order generalizing filled with
  | nil => rfl
  | cons head rest ih =>
    have headNonempty := nonempty head (by simp)
    have notEmpty : ¬(rows head).isEmpty = true := by
      cases present : rows head <;> simp_all
    simp only [collectPure, notEmpty]
    exact ih _ (fun position member => nonempty position (by simp [member]))

/-- Complete traversals return the same original-position vector, regardless
of the digest evaluation order. Empty rows reject before assignment. -/
theorem collectPure_complete_order (rows : Rows Candidate) (order : List Position)
    (covers : ∀ position, position ∈ order) (filled : Rows Candidate) :
    collectPure rows order filled =
      if ∀ position, rows position ≠ [] then some rows else none := by
  split
  next nonempty =>
    obtain ⟨output, accepted⟩ := Option.isSome_iff_exists.mp
      (collectPure_complete rows order filled (fun position _ => nonempty position))
    have values := (collectPure_sound rows order filled output accepted).2
    have equal : output = rows := funext fun position => by simpa [covers position] using values position
    simpa [equal] using accepted
  next hasEmpty =>
    cases found : collectPure rows order filled with
    | none => rfl
    | some output => exact False.elim (hasEmpty (fun position =>
        (collectPure_sound rows order filled output found).1 position (covers position)))

variable {Entry : Type} [DecidableEq Entry]

def tryTx (digest : Coordinate → Digest)
    (lookup : Position → Digest → Digest → List Candidate)
    (entry : Candidate → Entry) (check : List Candidate → Bool) (order : List Position) :
    Option (List Candidate) × Cache Digest :=
  let got := collect digest lookup order (fun _ => []) emptyCache
  (got.1.bind fun rows => SigningSearch.assign entry check (List.ofFn rows), got.2)

/-- No assignment can use an empty candidate row. -/
theorem assign_none_of_empty (entry : Candidate → Entry) (check : List Candidate → Bool)
    (rows : Rows Candidate) (missing : ¬ ∀ position, rows position ≠ []) :
    SigningSearch.assign entry check (List.ofFn rows) = none := by
  cases found : SigningSearch.assign entry check (List.ofFn rows) with
  | none => rfl
  | some output =>
    have positions := (SigningSearch.assign_sound entry check _ _ found).1
    apply False.elim
    apply missing
    intro position empty
    have rightBound : position.val < (List.ofFn rows).length := by simp
    have member := positions.get (i := position.val)
      (by simpa only [positions.length_eq] using rightBound) rightBound
    simp only [List.get_eq_getElem, List.getElem_ofFn] at member
    simp only [empty, List.not_mem_nil] at member

/-- Exact output and rejection agree with assign on all eight direct rows.
Every attempt, successful or not, makes at most nine digest calls. -/
theorem tryTx_refines (digest : Coordinate → Digest)
    (lookup : Position → Digest → Digest → List Candidate)
    (entry : Candidate → Entry) (check : List Candidate → Bool) (order : List Position)
    (covers : ∀ position, position ∈ order) :
    (tryTx digest lookup entry check order).1 =
      SigningSearch.assign entry check (List.ofFn (candidates digest lookup)) ∧
    (tryTx digest lookup entry check order).2.Sound digest ∧
    (tryTx digest lookup entry check order).2.queries.length ≤ 9 := by
  have refinement := collect_refines digest lookup order (fun _ => []) emptyCache (empty_sound digest)
  refine ⟨?_, refinement.2, cache_query_bound _ _ refinement.2⟩
  simp only [tryTx, refinement.1, collectPure_complete_order _ _ covers]
  split
  next => rfl
  next missing =>
    exact (assign_none_of_empty entry check (candidates digest lookup) missing).symm

/-- Stable sorting is used only to choose evaluation order. The pass theorem
needs coverage, so it does not trust a signature-length ordering heuristic. -/
def sourceOrder (lengths : Position → Nat) : List Position :=
  (List.finRange 8).mergeSort (fun left right => lengths left ≤ lengths right)

theorem sourceOrder_covers (lengths : Position → Nat) (position : Position) :
    position ∈ sourceOrder lengths := by simp [sourceOrder]

def generatedLookup (cells : Equiv.Perm KeyMaterial.Cell)
    (offsets : KeyMaterial.Cell → KeyMaterial.Offset) (lengths : Position → Nat)
    (position : Position) (after before : Nat) : List UniqueSigning.Candidate :=
  SourceMatches.lookup cells offsets (lengths position) after before

def sourceTry (cells : Equiv.Perm KeyMaterial.Cell)
    (offsets : KeyMaterial.Cell → KeyMaterial.Offset) (lengths : Position → Nat)
    (digest : Coordinate → Nat) : Option (List UniqueSigning.Candidate) × Cache Nat :=
  tryTx digest (generatedLookup cells offsets lengths) Prod.snd
    (fun picked => TagPlanning.checkEntries (picked.map Prod.snd) 1) (sourceOrder lengths)

/-- A generated successful attempt uses actual four-probe source matches,
the first source-shaped tag plan, and exactly one remaining arrangement.
The returned indices, signs, witness numbers and remaining pool are retained. -/
theorem sourceTry_sound (cells : Equiv.Perm KeyMaterial.Cell)
    (offsets : KeyMaterial.Cell → KeyMaterial.Offset) (lengths : Position → Nat)
    (digest : Coordinate → Nat) (output : List UniqueSigning.Candidate)
    (accepted : (sourceTry cells offsets lengths digest).1 = some output) :
    List.Forall₂ (fun value choices => value ∈ choices) output
      (List.ofFn (candidates digest (generatedLookup cells offsets lengths))) ∧
    (output.map Prod.snd).Nodup ∧
    ∃ openings result, output.map Prod.snd = List.ofFn openings ∧
      TagPlanning.plan openings 1 = some result ∧
      PQSB.tagPoolRun (List.finRange 113) openings result.solution.tags =
        some (result.solution.numbers, result.solution.rest) ∧
      PQSB.tagArrangementCount 113 (Finset.univ.image openings)
        (Finset.univ.image result.solution.tags) = 1 := by
  have equality := (tryTx_refines digest (generatedLookup cells offsets lengths) Prod.snd
    (fun picked => TagPlanning.checkEntries (picked.map Prod.snd) 1) (sourceOrder lengths)
    (sourceOrder_covers lengths)).1
  exact TagPlanning.assigned_plan_sound Prod.snd _ output (equality.symm.trans accepted)

theorem sourceTry_query_bound (cells : Equiv.Perm KeyMaterial.Cell)
    (offsets : KeyMaterial.Cell → KeyMaterial.Offset) (lengths : Position → Nat)
    (digest : Coordinate → Nat) :
    (sourceTry cells offsets lengths digest).2.queries.length ≤ 9 :=
  (tryTx_refines digest (generatedLookup cells offsets lengths) Prod.snd
    (fun picked => TagPlanning.checkEntries (picked.map Prod.snd) 1) (sourceOrder lengths)
    (sourceOrder_covers lengths)).2.2

end PQSBImprove.Generator.TransactionSearch
