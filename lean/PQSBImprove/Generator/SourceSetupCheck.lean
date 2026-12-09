/- Ordered setup checks of the fixed TagLock constructor, after its script
has been built. The source sorts every s and N-s, checks adjacent gaps and
the circular final gap, and checks literal parsed opcode count. Generated
scalar arithmetic discharges every failure except duplicate commitments.

This models the final tagged constructor, not the earlier plain Lock
constructor used by TagLock.generate. Sorting is mathematical sorting;
OS randomness, Python execution, setup retries and conditioning on a
successful setup are not inferred. -/
module
public import PQSBImprove.Generator.SourceScriptScan
public import PQSBImprove.Generator.SourceMatches

@[expose] public section
namespace PQSBImprove.Generator.SourceSetupCheck
open Selection Encoding Segwit KeyMaterial

inductive Failure where
  | scalarRange
  | duplicateCommitments
  | signedGap
  | scriptParse
  | opcodeLimit
  deriving DecidableEq, Repr

def signed (scalars : List Nat) : List Nat :=
  (scalars.flatMap (fun value => [value, scalarOrder - value])).mergeSort (fun left right => left ≤ right)

def adjacent : List Nat → List Nat
  | left :: right :: rest => (right - left) :: adjacent (right :: rest)
  | _ => []

def gaps (values : List Nat) : List Nat :=
  adjacent values ++ [values.headD 0 + scalarOrder - values.getLastD 0]

/-- The input domain used here is generated positive scalar representatives.
After the scalar guard, every subtraction in the sorted source gap list is
nonnegative, so its natural subtraction is the same integer result. -/
def check (scalars : List Nat) (commitments : List Bytes) (script : Bytes) : Except Failure Unit :=
  if !(scalars.all (fun value => decide (radius < value ∧ value ≤ (scalarOrder - 1) / 2))) then
    .error .scalarRange
  else if commitments.toFinset.card ≠ scalars.length then .error .duplicateCommitments
  else if (gaps (signed scalars)).min?.getD 0 ≤ 2 * radius then .error .signedGap
  else match SourceScriptScan.countOps script with
    | none => .error .scriptParse
    | some count => if 201 < count then .error .opcodeLimit else .ok ()

def scalars (cells : Equiv.Perm Cell) (offsets : Cell → Offset) : List Nat :=
  (List.finRange 113).map (generated cells offsets)

def entries : List (Bool × Cell) :=
  (List.finRange 113).flatMap (fun index => [(false, index), (true, index)])

theorem entries_nodup : entries.Nodup := by decide +kernel

theorem signed_input (cells : Equiv.Perm Cell) (offsets : Cell → Offset) :
    (scalars cells offsets).flatMap (fun value => [value, scalarOrder - value]) =
      entries.map (signedGenerated cells offsets) := by
  simp [scalars, entries, List.flatMap_map, List.map_flatMap, signedGenerated]

theorem scalars_length (cells : Equiv.Perm Cell) (offsets : Cell → Offset) :
    (scalars cells offsets).length = 113 := by simp [scalars]

theorem scalar_check (cells : Equiv.Perm Cell) (offsets : Cell → Offset) :
    (scalars cells offsets).all (fun value => decide (radius < value ∧ value ≤ (scalarOrder - 1) / 2)) = true := by
  apply List.all_eq_true.mpr
  intro value member
  obtain ⟨index, _, rfl⟩ := List.mem_map.mp member
  apply decide_eq_true
  change radius < scalar (cells index) (offsets index) ∧ _
  exact ⟨by have := (scalar_bounds (cells index) (offsets index)).1; unfold lower at this; omega,
    scalar_low _ _⟩

theorem signed_length (cells : Equiv.Perm Cell) (offsets : Cell → Offset) :
    (signed (scalars cells offsets)).length = 226 := by
  simp only [signed, List.length_mergeSort, signed_input, List.length_map]
  decide +kernel

theorem signed_nodup (cells : Equiv.Perm Cell) (offsets : Cell → Offset) :
    (signed (scalars cells offsets)).Nodup := by
  apply (List.mergeSort_perm _ _).nodup_iff.mpr
  rw [signed_input]
  exact entries_nodup.map (signedGenerated_injective cells offsets)

theorem signed_member (cells : Equiv.Perm Cell) (offsets : Cell → Offset) {value : Nat}
    (member : value ∈ signed (scalars cells offsets)) :
    ∃ entry, value = signedGenerated cells offsets entry := by
  simp only [signed, List.mem_mergeSort, signed_input, List.mem_map] at member
  obtain ⟨entry, _, same⟩ := member
  exact ⟨entry, same.symm⟩

theorem signed_sorted (cells : Equiv.Perm Cell) (offsets : Cell → Offset) :
    (signed (scalars cells offsets)).Pairwise (fun left right => left ≤ right) := by
  unfold signed
  simpa only [decide_eq_true_eq] using List.pairwise_mergeSort
    (le := fun left right : Nat => decide (left ≤ right))
    (by intro a b c ab bc; simp only [decide_eq_true_eq] at *; omega)
    (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) _

theorem sorted_separated (cells : Equiv.Perm Cell) (offsets : Cell → Offset) :
    (signed (scalars cells offsets)).Pairwise (fun left right => left + 2 * radius < right) := by
  have ordered := (signed_sorted cells offsets).and (signed_nodup cells offsets)
  apply ordered.imp_of_mem
  intro left right leftMember rightMember relation
  obtain ⟨leftEntry, rfl⟩ := signed_member cells offsets leftMember
  obtain ⟨rightEntry, rfl⟩ := signed_member cells offsets rightMember
  have different : leftEntry ≠ rightEntry := by intro same; subst rightEntry; exact relation.2 rfl
  rcases signedGenerated_separated cells offsets different with forward | backward
  · exact forward.1
  · omega

theorem adjacent_zip (values : List Nat) :
    adjacent values = (values.zip values.tail).map (fun pair => pair.2 - pair.1) := by
  induction values with
  | nil => rfl
  | cons head tail ih =>
      cases tail with
      | nil => rfl
      | cons next rest => simpa only [adjacent, List.tail_cons, List.zip_cons_cons, List.map_cons] using congrArg ((next - head) :: ·) ih

theorem adjacent_large (values : List Nat) (separated : values.Pairwise (fun left right => left + 2 * radius < right)) :
    ∀ gap ∈ adjacent values, 2 * radius < gap := by
  induction values with
  | nil => simp [adjacent]
  | cons head tail ih =>
      cases tail with
      | nil => simp [adjacent]
      | cons next rest =>
          have first := (List.pairwise_cons.mp separated).1 next (by simp)
          have rest := ih (List.pairwise_cons.mp separated).2
          intro gap member
          simp only [adjacent, List.mem_cons] at member
          rcases member with rfl | member
          · omega
          · exact rest gap member

theorem signed_margins (cells : Equiv.Perm Cell) (offsets : Cell → Offset) {value : Nat}
    (member : value ∈ signed (scalars cells offsets)) :
    lower ≤ value ∧ value ≤ scalarOrder - lower := by
  obtain ⟨⟨sign, index⟩, rfl⟩ := signed_member cells offsets member
  have bounds := scalar_bounds (cells index) (offsets index)
  have room : upper + lower ≤ scalarOrder := by decide +kernel
  cases sign <;> simp only [signedGenerated, Bool.false_eq_true, ↓reduceIte, generated] <;> omega

theorem gaps_large (cells : Equiv.Perm Cell) (offsets : Cell → Offset) :
    ∀ gap ∈ gaps (signed (scalars cells offsets)), 2 * radius < gap := by
  have nonempty : signed (scalars cells offsets) ≠ [] := by
    have length := signed_length cells offsets
    intro empty; rw [empty] at length; contradiction
  have first := signed_margins cells offsets (List.head_mem nonempty)
  have last := signed_margins cells offsets (List.getLast_mem nonempty)
  intro gap member
  simp only [gaps, List.mem_append, List.mem_singleton] at member
  rcases member with member | rfl
  · exact adjacent_large _ (sorted_separated cells offsets) gap member
  · simp only [List.headD_eq_head?_getD, List.head?_eq_some_head nonempty,
      List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast nonempty, Option.getD_some]
    unfold lower at first last
    omega

theorem minimum_large (cells : Equiv.Perm Cell) (offsets : Cell → Offset) :
    2 * radius < (gaps (signed (scalars cells offsets))).min?.getD 0 := by
  cases minimum : (gaps (signed (scalars cells offsets))).min? with
  | none =>
      have empty := List.min?_eq_none_iff.mp minimum
      simp [gaps] at empty
  | some value =>
      exact gaps_large cells offsets value (List.min?_mem minimum)

theorem commitments_nodup_iff (pool : Bytecode.CommitmentPool) :
    (Bytecode.poolBytes pool).Nodup ↔ Function.Injective pool := by
  change (List.ofFn (fun index => List.ofFn (pool index))).Nodup ↔ _
  rw [List.nodup_ofFn]
  constructor
  · intro distinct left right same
    exact distinct (congrArg List.ofFn same)
  · intro distinct left right same
    apply distinct
    exact List.ofFn_injective same

/-- Actual generated scalars make the source's four checks reduce to
exactly its duplicate-commitment abort, preserving that failure label. -/
theorem check_generated (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    (pool : Bytecode.CommitmentPool) {first : Nat} (supported : first ∈ [55, 56, 57, 58])
    (pub : Bytes) (small : pub.length ≤ 75) :
    check (scalars cells offsets) (Bytecode.poolBytes pool) (fullBytes pool first pub) =
      if Function.Injective pool then .ok () else .error .duplicateCommitments := by
  classical
  have card : (Bytecode.poolBytes pool).toFinset.card = 113 ↔ Function.Injective pool := by
    simpa only [List.toFinset_coe, Multiset.coe_card, Multiset.coe_nodup, Bytecode.poolBytes_length, commitments_nodup_iff] using
      (Multiset.toFinset_card_eq_card_iff_nodup (m := (Bytecode.poolBytes pool : Multiset Bytes)))
  simp only [check, scalar_check, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    scalars_length, ne_eq, card, show ¬ (gaps (signed (scalars cells offsets))).min?.getD 0 ≤ 2 * radius from
      Nat.not_le.mpr (minimum_large cells offsets), SourceScriptScan.countOps_full pool supported pub small]
  by_cases distinct : Function.Injective pool <;> simp [distinct]

theorem source_script_check (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    (pool : Bytecode.CommitmentPool) {first : Nat} (supported : first ∈ [55, 56, 57, 58])
    (pub : Bytes) (small : pub.length ≤ 75) :
    (Source.script (Bytecode.poolBytes pool) pub (limits first)).map
      (check (scalars cells offsets) (Bytecode.poolBytes pool)) =
      some (if Function.Injective pool then .ok () else .error .duplicateCommitments) := by
  classical
  rw [script_eq_fullBytes pool supported pub small, Option.map_some, check_generated cells offsets pool supported pub small]

/-- The source's narrow-cell rejection is impossible at these exact
113-entry, maximum-length59 parameters; no random draw is required. -/
theorem spread_check : ¬ spread < 2 ^ 200 := by
  exact Nat.not_lt.mpr ((by decide +kernel : 2 ^ 200 ≤ 2 ^ 244).trans spread_ge)

end PQSBImprove.Generator.SourceSetupCheck
