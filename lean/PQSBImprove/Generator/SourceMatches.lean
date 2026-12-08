/- The pinned Lock.matches candidate lookup: the bisect_left boundary in
its sorted signed-scalar table, four signed integer probes, exact sign_of
checks and insertion-order duplicate suppression. Sorting and the bisect
boundary are mathematical specifications of the Python library calls;
Python runtime/library execution correspondence is not assumed proved. -/
module
public import PQSBImprove.Generator.UniqueSigning
public import Mathlib.Data.Finset.Sort

@[expose] public section
namespace PQSBImprove.Generator.SourceMatches
open KeyMaterial UniqueSigning Encoding Finset

local instance : NeZero scalarOrder := ⟨by decide +kernel⟩

instance keyTrans (cells : Equiv.Perm Cell) (offsets : Cell → Offset) :
    IsTrans Candidate (fun a b => signedGenerated cells offsets a ≤ signedGenerated cells offsets b) :=
  ⟨fun _ _ _ => Nat.le_trans⟩
instance keyAntisymm (cells : Equiv.Perm Cell) (offsets : Cell → Offset) :
    Std.Antisymm (fun a b => signedGenerated cells offsets a ≤ signedGenerated cells offsets b) :=
  ⟨fun _ _ left right => signedGenerated_injective cells offsets (Nat.le_antisymm left right)⟩
instance keyTotal (cells : Equiv.Perm Cell) (offsets : Cell → Offset) :
    Std.Total (fun a b => signedGenerated cells offsets a ≤ signedGenerated cells offsets b) :=
  ⟨fun _ _ => Nat.le_total _ _⟩

def table (cells : Equiv.Perm Cell) (offsets : Cell → Offset) : List Candidate :=
  letI := keyAntisymm cells offsets
  letI := keyTotal cells offsets
  letI := keyTrans cells offsets
  (univ : Finset Candidate).sort (fun a b => signedGenerated cells offsets a ≤ signedGenerated cells offsets b)

theorem table_sorted (cells : Equiv.Perm Cell) (offsets : Cell → Offset) :
    (table cells offsets).Pairwise (fun a b => signedGenerated cells offsets a ≤ signedGenerated cells offsets b) :=
  by unfold table; exact Finset.pairwise_sort _ _
theorem table_nodup (cells : Equiv.Perm Cell) (offsets : Cell → Offset) :
    (table cells offsets).Nodup := by unfold table; exact Finset.sort_nodup _ _
theorem mem_table (cells : Equiv.Perm Cell) (offsets : Cell → Offset) (candidate : Candidate) :
    candidate ∈ table cells offsets := by simp [table]
theorem table_length (cells : Equiv.Perm Cell) (offsets : Cell → Offset) :
    (table cells offsets).length = 226 := by simp [table]

/-- The insertion boundary returned by bisect_left: the first entry whose
key is at least the target, or length when every key is smaller. -/
def bisectLeft {α : Type} (key : α → Nat) (target : Nat) : List α → Nat
  | [] => 0
  | head :: tail => if key head < target then 1 + bisectLeft key target tail else 0

theorem bisectLeft_le_length {α : Type} (key : α → Nat) (target : Nat) (values : List α) :
    bisectLeft key target values ≤ values.length := by
  induction values with
  | nil => rfl
  | cons head tail ih => simp only [bisectLeft, List.length_cons]; split <;> omega

theorem bisectLeft_before {α : Type} (key : α → Nat) (target : Nat) (values : List α)
    (index : Fin values.length) (before : index.val < bisectLeft key target values) :
    key (values.get index) < target := by
  induction values with
  | nil => exact Fin.elim0 index
  | cons head tail ih =>
    simp only [bisectLeft] at before
    split at before
    next headBefore =>
      cases index using Fin.cases with
      | zero => exact headBefore
      | succ index =>
        exact ih index (by simp only [Fin.val_succ] at before; omega)
    next notBefore => omega

theorem bisectLeft_after {α : Type} (key : α → Nat) (target : Nat) (values : List α)
    (sorted : values.Pairwise (fun a b => key a ≤ key b))
    (index : Fin values.length) (after : bisectLeft key target values ≤ index.val) :
    target ≤ key (values.get index) := by
  induction values with
  | nil => exact Fin.elim0 index
  | cons head tail ih =>
    have parts := List.pairwise_cons.mp sorted
    simp only [bisectLeft] at after
    split at after
    next headBefore =>
      cases index using Fin.cases with
      | zero => simp at after
      | succ index => exact ih parts.2 index (by simp only [Fin.val_succ] at after; omega)
    next notBefore =>
      cases index using Fin.cases with
      | zero => exact Nat.le_of_not_gt notBefore
      | succ index => exact (Nat.le_of_not_gt notBefore).trans (parts.1 _ (List.get_mem _ index))

/-- Negative probes are rejected before list indexing, exactly as the source
range guard. They do not wrap to Python's last-element indexing behavior. -/
def probe {α : Type} (values : List α) (index : Int) : Option α :=
  if 0 ≤ index then values[index.toNat]? else none

def probeIndices (boundary size : Nat) : List Int :=
  [(boundary : Int) - 1, boundary, 0, (size : Int) - 1]

def target (z0 z1 : Nat) : Nat :=
  (scalarOrder - (difference z0 z1).val) % scalarOrder

theorem target_eq_neg_val (z0 z1 : Nat) : target z0 z1 = (-(difference z0 z1)).val := by
  rw [ZMod.neg_val]
  by_cases zero : difference z0 z1 = 0
  · simp [target, zero]
  · simp only [zero, ite_false]
    unfold target
    exact Nat.mod_eq_of_lt (Nat.sub_lt (NeZero.pos scalarOrder) (ZMod.val_pos.mpr zero))

/-- The target is exactly Python's (-d) % N for the canonical d residue. -/
theorem target_eq_python (z0 z1 : Nat) :
    target z0 z1 = ((-((difference z0 z1).val : Int)) % (scalarOrder : Int)).toNat := by
  rw [target_eq_neg_val]
  have converted := congrArg Int.toNat
    (ZMod.val_intCast (n := scalarOrder) (-((difference z0 z1).val : Int)))
  simpa only [Int.toNat_natCast, Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val] using converted

def probes (cells : Equiv.Perm Cell) (offsets : Cell → Offset) (z0 z1 : Nat) : List Candidate :=
  let entries := table cells offsets
  let boundary := bisectLeft (signedGenerated cells offsets) (target z0 z1) entries
  (probeIndices boundary entries.length).filterMap (probe entries)

theorem target_relation (z0 z1 : Nat) :
    (difference z0 z1).val + target z0 z1 = 0 ∨
      (difference z0 z1).val + target z0 z1 = scalarOrder := by
  have bounded := ZMod.val_lt (difference z0 z1)
  by_cases zero : (difference z0 z1).val = 0
  · left
    simp [target, zero]
  · right
    rw [target, Nat.mod_eq_of_lt (show scalarOrder - (difference z0 z1).val < scalarOrder by omega)]
    omega

/-- For an interior signed scalar, a short shifted residue forces the
insertion target strictly beyond its predecessor and no farther than its
successor. Endpoint probes handle the two circular wraparound cases. -/
theorem neighbors_bracket {modulus radius delta pivot previous center next : Nat}
    (deltaBound : delta < modulus) (centerBound : center < modulus) (nextBound : next < modulus)
    (pivotRelation : delta + pivot = 0 ∨ delta + pivot = modulus)
    (previousGap : previous + 2 * radius < center) (nextGap : center + 2 * radius < next)
    (near : min ((delta + center) % modulus) (modulus - (delta + center) % modulus) ≤ radius) :
    previous < pivot ∧ pivot ≤ next := by
  have wrap := add_mod_cases deltaBound centerBound
  have residueBound := Nat.mod_lt (delta + center) (show 0 < modulus by omega)
  simp only [min_le_iff] at near
  rcases pivotRelation with zero | nonzero <;>
    rcases wrap with noWrap | wrapped <;> rcases near with low | high <;> omega

theorem table_ordered_gap (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    {left right : Fin (table cells offsets).length} (ordered : left < right) :
    signedGenerated cells offsets ((table cells offsets).get left) + 2 * radius <
      signedGenerated cells offsets ((table cells offsets).get right) := by
  have monotone := (table_sorted cells offsets).rel_get_of_lt ordered
  have different : (table cells offsets).get left ≠ (table cells offsets).get right := by
    intro same
    have equal := (table_nodup cells offsets).injective_get same
    exact (ne_of_lt ordered) equal
  have separated := signedGenerated_separated cells offsets different
  rcases separated with forward | backward
  · exact forward.1
  · omega

/-- An actual finite index is retained by the Python-compatible range check. -/
theorem probe_get {α : Type} (values : List α) (index : Fin values.length) :
    probe values (index.val : Int) = some (values.get index) := by
  simp [probe]

theorem mem_probes_of_index (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    (z0 z1 : Nat) (index : Fin (table cells offsets).length)
    (selected : (index.val : Int) ∈ probeIndices
      (bisectLeft (signedGenerated cells offsets) (target z0 z1) (table cells offsets))
      (table cells offsets).length) :
    (table cells offsets).get index ∈ probes cells offsets z0 z1 := by
  apply List.mem_filterMap.mpr
  exact ⟨(index.val : Int), selected, probe_get _ index⟩

/-- Every source-valid candidate is one of the four actual probes. The proof
uses only the sorted labeled table, proved signed separation, and the exact
modular shortness bound; candidate coverage is not a premise. -/
theorem passing_mem_probes (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    {length z0 z1 : Nat} (bounded : length ≤ 59) {candidate : Candidate}
    (accepted : SourcePass cells offsets length z0 z1 candidate) :
    candidate ∈ probes cells offsets z0 z1 := by
  obtain ⟨index, same⟩ := List.mem_iff_get.mp (mem_table cells offsets candidate)
  rw [← same]
  apply mem_probes_of_index
  let entries := table cells offsets
  let boundary := bisectLeft (signedGenerated cells offsets) (target z0 z1) entries
  by_cases first : index.val = 0
  · simp [probeIndices, first]
  by_cases last : index.val + 1 = entries.length
  · have chosen : (index.val : Int) = (entries.length : Int) - 1 := by omega
    simp only [probeIndices, List.mem_cons, List.not_mem_nil, or_false]
    exact Or.inr (Or.inr (Or.inr chosen))
  have indexBound : index.val < entries.length := index.isLt
  have previousBound : index.val - 1 < entries.length := by omega
  have nextBound : index.val + 1 < entries.length := by omega
  let previous : Fin entries.length := ⟨index.val - 1, previousBound⟩
  let next : Fin entries.length := ⟨index.val + 1, nextBound⟩
  have leftGap := table_ordered_gap cells offsets (left := previous) (right := index)
    (by change index.val - 1 < index.val; omega)
  have rightGap := table_ordered_gap cells offsets (left := index) (right := next)
    (by change index.val < index.val + 1; omega)
  have short : min (((difference z0 z1).val + signedGenerated cells offsets (entries.get index)) % scalarOrder)
      (scalarOrder - ((difference z0 z1).val + signedGenerated cells offsets (entries.get index)) % scalarOrder) ≤ radius := by
    have near := accepted.2.2.trans (upperBound_le_radius bounded)
    rw [folded, remainder_eq_shift] at near
    simpa only [show entries.get index = candidate from same] using near
  have bracket := neighbors_bracket (ZMod.val_lt (difference z0 z1))
    (signedGenerated_range cells offsets (entries.get index)).2
    (signedGenerated_range cells offsets (entries.get next)).2
    (target_relation z0 z1) leftGap rightGap short
  have lower : boundary ≤ index.val + 1 := by
    by_contra notLower
    have before := bisectLeft_before (signedGenerated cells offsets) (target z0 z1) entries next
      (by change index.val + 1 < boundary; omega)
    exact (not_lt_of_ge bracket.2) before
  have upper : index.val ≤ boundary := by
    by_contra notUpper
    have after := bisectLeft_after (signedGenerated cells offsets) (target z0 z1) entries
      (table_sorted cells offsets) previous (by change boundary ≤ index.val - 1; omega)
    exact (not_lt_of_ge after) bracket.1
  have atBoundary : index.val = boundary ∨ index.val + 1 = boundary := by omega
  simp only [probeIndices, List.mem_cons, List.not_mem_nil, or_false]
  rcases atBoundary with equal | predecessor
  · exact Or.inr (Or.inl (by exact_mod_cast equal))
  · exact Or.inl (by change (index.val : Int) = (boundary : Int) - 1; omega)

/-- Retain successful probes once, preserving the first insertion order. -/
def retain {α : Type} [DecidableEq α] (passes : α → Bool) : List α → List α → List α
  | [], output => output
  | candidate :: rest, output =>
      retain passes rest (if passes candidate && decide (candidate ∉ output) then output ++ [candidate] else output)

theorem mem_retain {α : Type} [DecidableEq α] (passes : α → Bool) (values output : List α) (candidate : α) :
    candidate ∈ retain passes values output ↔ candidate ∈ output ∨ candidate ∈ values ∧ passes candidate = true := by
  induction values generalizing output with
  | nil => simp [retain]
  | cons head tail ih =>
    simp only [retain, ih]
    by_cases same : candidate = head
    · subst candidate
      by_cases accepted : passes head = true <;> by_cases present : head ∈ output <;>
        simp [accepted, present]
    · by_cases accepted : passes head = true <;> by_cases present : head ∈ output <;>
        simp [accepted, present, same]

theorem retain_nodup {α : Type} [DecidableEq α] (passes : α → Bool) (values output : List α)
    (noDuplicates : output.Nodup) : (retain passes values output).Nodup := by
  induction values generalizing output with
  | nil => exact noDuplicates
  | cons head tail ih =>
    unfold retain
    apply ih
    split
    next accepted =>
      have fresh : head ∉ output := by
        have both : passes head = true ∧ head ∉ output := by
          simpa only [Bool.and_eq_true, decide_eq_true_eq] using accepted
        exact both.2
      rw [List.nodup_append]
      refine ⟨noDuplicates, by simp, ?_⟩
      intro left present right singleton same
      simp only [List.mem_singleton] at singleton
      exact fresh (same.trans singleton ▸ present)
    next => exact noDuplicates

def test (cells : Equiv.Perm Cell) (offsets : Cell → Offset) (length z0 z1 : Nat) (candidate : Candidate) : Bool :=
  decide (signOf length z0 z1 (generated cells offsets candidate.2) = .ok (some candidate.1))

def lookup (cells : Equiv.Perm Cell) (offsets : Cell → Offset) (length z0 z1 : Nat) : List Candidate :=
  retain (test cells offsets length z0 z1) (probes cells offsets z0 z1) []

theorem mem_matches (cells : Equiv.Perm Cell) (offsets : Cell → Offset) (length z0 z1 : Nat)
    (candidate : Candidate) :
    candidate ∈ lookup cells offsets length z0 z1 ↔
      candidate ∈ probes cells offsets z0 z1 ∧
      signOf length z0 z1 (generated cells offsets candidate.2) = .ok (some candidate.1) := by
  simp only [lookup, mem_retain, List.not_mem_nil, false_or, test, decide_eq_true_eq]

theorem matches_sound (cells : Equiv.Perm Cell) (offsets : Cell → Offset) (length z0 z1 : Nat)
    {candidate : Candidate} (returned : candidate ∈ lookup cells offsets length z0 z1) :
    SourcePass cells offsets length z0 z1 candidate :=
  signOf_sound cells offsets ((mem_matches cells offsets length z0 z1 candidate).mp returned).2

theorem matches_nodup (cells : Equiv.Perm Cell) (offsets : Cell → Offset) (length z0 z1 : Nat) :
    (lookup cells offsets length z0 z1).Nodup := retain_nodup _ _ _ (by simp)

theorem matches_length_le_one (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    {length z0 z1 : Nat} (bounded : length ≤ 59) :
    (lookup cells offsets length z0 z1).length ≤ 1 :=
  passing_list_length_le_one cells offsets bounded _
    (fun _ returned => matches_sound cells offsets length z0 z1 returned)
    (matches_nodup cells offsets length z0 z1)

/-- The complete optimized lookup, including sign testing and duplicate
suppression, returns exactly the unique successful generated candidate. -/
theorem matches_complete (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    {length z0 z1 : Nat} (bounded : length ≤ 59) {candidate : Candidate}
    (accepted : SourcePass cells offsets length z0 z1 candidate) :
    candidate ∈ lookup cells offsets length z0 z1 := by
  apply (mem_matches cells offsets length z0 z1 candidate).mpr
  exact ⟨passing_mem_probes cells offsets bounded accepted,
    signOf_complete cells offsets bounded accepted⟩

theorem mem_matches_iff (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    {length z0 z1 : Nat} (bounded : length ≤ 59) (candidate : Candidate) :
    candidate ∈ lookup cells offsets length z0 z1 ↔ SourcePass cells offsets length z0 z1 candidate :=
  ⟨matches_sound cells offsets length z0 z1, matches_complete cells offsets bounded⟩

end PQSBImprove.Generator.SourceMatches
