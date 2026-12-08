/- Exact support of the source-shaped nonce attempt. The accepted family
uses the production first tag plan, its cap-one check, and distinct entry
indices. It is fixed before the nine digest words are drawn. No alternative
tag plan is substituted when that first plan exceeds the cap. -/
import PQSBImprove.Generator.NonceSearch
import PQSBImprove.Generator.SigningWordFibers

namespace PQSBImprove.Generator.SigningSupport
open KeyMaterial UniqueSigning SourceItems SigningFibers SigningWordFibers
open TransactionSearch Encoding
open Curve.DigestSampling

local instance : NeZero scalarOrder := ⟨by decide +kernel⟩

/-- Both checks depend only on the eight ordered entry indices. -/
def entryAllowed (entries : Fin 8 → Cell) : Bool :=
  decide (List.ofFn entries).Nodup && TagPlanning.checkEntries (List.ofFn entries) 1

noncomputable def choices : Finset SigningFibers.Assignment :=
  entryChoices Finset.univ entryAllowed

theorem mem_choices (assignment : SigningFibers.Assignment) :
    assignment ∈ choices ↔
      ((List.ofFn assignment).map Prod.snd).Nodup ∧
        TagPlanning.checkEntries ((List.ofFn assignment).map Prod.snd) 1 = true := by
  simp only [choices, mem_entryChoices, Finset.mem_univ, true_and, entryAllowed,
    Bool.and_eq_true, decide_eq_true_eq, List.map_ofFn]
  rfl

attribute [local irreducible] choices assignmentWords

private theorem forall₂_ofFn_iff {α β : Type*} {size : Nat} (relation : α → β → Prop)
    (left : Fin size → α) (right : Fin size → β) :
    List.Forall₂ relation (List.ofFn left) (List.ofFn right) ↔
      ∀ index, relation (left index) (right index) := by
  rw [List.forall₂_iff_get]
  simp only [List.length_ofFn, List.get_eq_getElem, List.getElem_ofFn, true_and]
  exact ⟨fun all index => all index.val index.isLt index.isLt,
    fun all index bounded _ => all ⟨index, bounded⟩⟩

/-- Original unsigned words and their canonical scalar representatives
induce exactly the same integer-remainder signature test. -/
theorem sourcePass_reduce (cells : Equiv.Perm Cell) (noise : Cell → Offset)
    (length : Nat) (after before : Word) (candidate : Candidate) :
    SourcePass cells noise length after.val before.val candidate ↔
      SourcePass cells noise length (reduce after).val (reduce before).val candidate := by
  simp only [SourcePass, folded, remainder_eq_field, difference,
    ZMod.natCast_zmod_val, reduce]

theorem positions_iff (cells : Equiv.Perm Cell) (noise : Cell → Offset)
    (lengths : Fin 8 → Nat) (bounded : ∀ index, lengths index ≤ 59)
    (words : WordBlock) (assignment : SigningFibers.Assignment) :
    List.Forall₂ (fun value candidates => value ∈ candidates) (List.ofFn assignment)
      (List.ofFn (candidates (NonceSearch.digestWords words) (generatedLookup cells noise lengths))) ↔
      BlocksPass cells noise lengths assignment (reduceVector words) := by
  rw [forall₂_ofFn_iff]
  simp only [candidates, generatedLookup, NonceSearch.digestWords,
    SourceMatches.mem_matches_iff cells noise (bounded _), BlocksPass, reduceVector]
  exact forall_congr' (fun index => sourcePass_reduce cells noise (lengths index) _ _ _)

theorem sourceTry_eq_assign (cells : Equiv.Perm Cell) (noise : Cell → Offset)
    (lengths : Fin 8 → Nat) (digest : Coordinate → Nat) :
    (sourceTry cells noise lengths digest).1 =
      SigningSearch.assign Prod.snd
        (fun picked => TagPlanning.checkEntries (picked.map Prod.snd) 1)
        (List.ofFn (candidates digest (generatedLookup cells noise lengths))) :=
  (tryTx_refines digest (generatedLookup cells noise lengths) Prod.snd
    (fun picked => TagPlanning.checkEntries (picked.map Prod.snd) 1)
    (sourceOrder lengths) (sourceOrder_covers lengths)).1

theorem candidate_rows_unique (cells : Equiv.Perm Cell) (noise : Cell → Offset)
    (lengths : Fin 8 → Nat) (bounded : ∀ index, lengths index ≤ 59)
    (digest : Coordinate → Nat) :
    ∀ row ∈ List.ofFn (candidates digest (generatedLookup cells noise lengths)),
      ∀ left ∈ row, ∀ right ∈ row, left = right := by
  intro row member left leftMember right rightMember
  obtain ⟨index, rfl⟩ := List.mem_ofFn.mp member
  exact sourcePass_unique cells noise (bounded index)
    (SourceMatches.matches_sound cells noise _ _ _ leftMember)
    (SourceMatches.matches_sound cells noise _ _ _ rightMember)

/-- Completeness retains the exact returned vector, because generated
scalar separation makes every source candidate row a subsingleton. -/
theorem sourceTry_eq_some_iff (cells : Equiv.Perm Cell) (noise : Cell → Offset)
    (lengths : Fin 8 → Nat) (bounded : ∀ index, lengths index ≤ 59)
    (words : WordBlock) (assignment : SigningFibers.Assignment) :
    (sourceTry cells noise lengths (NonceSearch.digestWords words)).1 = some (List.ofFn assignment) ↔
      BlocksPass cells noise lengths assignment (reduceVector words) ∧ assignment ∈ choices := by
  rw [sourceTry_eq_assign, mem_choices]
  constructor
  · intro accepted
    have facts := SigningSearch.assign_sound Prod.snd _ _ _ accepted
    exact ⟨(positions_iff cells noise lengths bounded words assignment).mp facts.1, facts.2.2⟩
  · rintro ⟨passed, distinct, checked⟩
    have positions := (positions_iff cells noise lengths bounded words assignment).mpr passed
    have success := (SigningSearch.assign_isSome_iff Prod.snd
      (fun picked => TagPlanning.checkEntries (picked.map Prod.snd) 1) _).mpr
        ⟨List.ofFn assignment, positions, distinct, checked⟩
    obtain ⟨output, returned⟩ := Option.isSome_iff_exists.mp success
    have same := SigningSearch.positionwise_unique _
      (candidate_rows_unique cells noise lengths bounded (NonceSearch.digestWords words))
      output (List.ofFn assignment) (SigningSearch.assign_sound Prod.snd _ _ _ returned).1 positions
    exact same ▸ returned

theorem digestAt_scalar (words : WordBlock) (index : Fin 9) :
    (NonceSearch.digestAt words index.val : Scalar) = reduceVector words index := by
  simp only [NonceSearch.digestAt, index.isLt, ↓reduceDIte, reduceVector, reduce]

/-- The actual checkedAttempt returns this assignment exactly on its
counted word fiber and its entry-only first-plan gate. -/
theorem checkedAttempt_eq_some_iff (cells : Equiv.Perm Cell) (noise : Cell → Offset)
    (lengths : Fin 8 → Nat) (bounded : ∀ index, lengths index ≤ 59)
    (words : WordBlock) (assignment : SigningFibers.Assignment) :
    NonceSearch.checkedAttempt cells noise lengths words = some (List.ofFn assignment) ↔
      words ∈ assignmentWords cells noise lengths assignment ∧ assignment ∈ choices := by
  rw [NonceSearch.checkedAttempt_eq_some_iff, sourceTry_eq_some_iff cells noise lengths bounded,
    itemsOk_iff_itemsPass cells noise assignment _ _ (digestAt_scalar words), mem_assignmentWords]
  tauto

/-- Every successful output is the eight-position vector whose word fiber
contains the original digest block. No index or sign is reconstructed from
a different successful tag arrangement. -/
theorem checkedAttempt_output (cells : Equiv.Perm Cell) (noise : Cell → Offset)
    (lengths : Fin 8 → Nat) (bounded : ∀ index, lengths index ≤ 59)
    (words : WordBlock) (output : List Candidate)
    (accepted : NonceSearch.checkedAttempt cells noise lengths words = some output) :
    ∃ assignment : SigningFibers.Assignment,
      output = List.ofFn assignment ∧ words ∈ assignmentWords cells noise lengths assignment ∧
        assignment ∈ choices := by
  have source := (NonceSearch.checkedAttempt_eq_some_iff cells noise lengths words output).mp accepted
  have size := NonceSearch.sourceTry_length cells noise lengths words output source.1
  let assignment : SigningFibers.Assignment := fun index => output[index.val]'(by omega)
  have layout : output = List.ofFn assignment := by
    apply List.ext_getElem
    · simpa only [List.length_ofFn] using size
    · intro index leftBound rightBound
      simp only [List.getElem_ofFn, assignment]
  refine ⟨assignment, layout, ?_⟩
  exact (checkedAttempt_eq_some_iff cells noise lengths bounded words assignment).mp (layout ▸ accepted)

/-- The exact source success event is the disjoint union of the word fibers
for the fixed, distinct-entry, first-plan-cap-one family. -/
theorem checkedAttempt_isSome_iff (cells : Equiv.Perm Cell) (noise : Cell → Offset)
    (lengths : Fin 8 → Nat) (bounded : ∀ index, lengths index ≤ 59) (words : WordBlock) :
    (NonceSearch.checkedAttempt cells noise lengths words).isSome ↔
      words ∈ acceptedFor cells noise lengths choices := by
  classical
  rw [acceptedFor, Finset.mem_biUnion]
  constructor
  · intro success
    obtain ⟨output, returned⟩ := Option.isSome_iff_exists.mp success
    obtain ⟨assignment, _, member, allowed⟩ :=
      checkedAttempt_output cells noise lengths bounded words output returned
    exact ⟨assignment, allowed, member⟩
  · rintro ⟨assignment, allowed, member⟩
    exact Option.isSome_iff_exists.mpr ⟨List.ofFn assignment,
      (checkedAttempt_eq_some_iff cells noise lengths bounded words assignment).mpr ⟨member, allowed⟩⟩

/-- An unsuccessful source attempt is exactly outside that same family. -/
theorem checkedAttempt_eq_none_iff (cells : Equiv.Perm Cell) (noise : Cell → Offset)
    (lengths : Fin 8 → Nat) (bounded : ∀ index, lengths index ≤ 59) (words : WordBlock) :
    NonceSearch.checkedAttempt cells noise lengths words = none ↔
      words ∉ acceptedFor cells noise lengths choices := by
  rw [← checkedAttempt_isSome_iff cells noise lengths bounded words]
  simp

/-- A near_keys-enabled source attempt has exactly this support as well;
its proved-lossless prefilter does not alter the counted family. -/
theorem preFilteredAttempt_eq_some_iff (cells : Equiv.Perm Cell) (noise : Cell → Offset)
    (lengths : Fin 8 → Nat) (bounded : ∀ index, lengths index ≤ 59) (first : Fin 8)
    (words : WordBlock) (assignment : SigningFibers.Assignment) :
    NonceSearch.preFilteredAttempt cells noise lengths first words = some (List.ofFn assignment) ↔
      words ∈ assignmentWords cells noise lengths assignment ∧ assignment ∈ choices := by
  rw [NonceSearch.preFilteredAttempt_eq cells noise lengths first (bounded first)]
  exact checkedAttempt_eq_some_iff cells noise lengths bounded words assignment

/-- The earlier finite conditional count bound now applies to the exact
source entry gate, including rejection of a first plan above the cap. -/
theorem conditional_assignment_le (cells : Equiv.Perm Cell) (noise : Cell → Offset)
    (lengths : Fin 8 → Nat) {assignment : SigningFibers.Assignment} (allowed : assignment ∈ choices)
    (valid : ∀ index, 30 ≤ lengths index) (bounded : ∀ index, lengths index ≤ 59) :
    ((assignmentWords cells noise lengths assignment).card : ℚ) /
      (acceptedFor cells noise lengths choices).card ≤ wordFilterFactor / (choices.card : ℚ) :=
  SigningWordFibers.conditional_assignment_le cells noise lengths choices allowed valid bounded

end PQSBImprove.Generator.SigningSupport
