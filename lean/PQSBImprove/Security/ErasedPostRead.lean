/- Locate an erasure-induced prediction in the actual post transcript.
When deleted scan addresses are distinct from retained scan addresses,
the retained first occurrence must be a post query. The embedded window
remains in the exact earlier/current visible prefix; future post inputs
are not added to the prediction set. No probability is asserted here. -/
import PQSBImprove.Security.CausalErasure

namespace PQSBImprove.Security.ErasedPostRead
open OracleComp OracleSpec LazyDoubleHash CausalErasure

section Lists
variable {Entry : Type}

def visible (log : List Entry) : List (Bool × Entry) := log.map (fun entry => (true, entry))

theorem kept_visible (log : List Entry) : kept (visible log) = log := by
  induction log with
  | nil => rfl
  | cons entry rest ih => simp only [visible, List.map_cons, kept, ite_true] at ih ⊢; rw [ih]

theorem no_deleted_visible (log : List Entry) (entry : Entry) : (false, entry) ∉ visible log := by
  simp [visible]

end Lists

variable {Outer Middle : Type}

theorem first_after_prefix (earlier post : QueryLog (spec Outer Middle))
    (query : Outer ⊕ Middle) (value : Middle) (before : QueryLog (spec Outer Middle))
    (absent : ∀ entry ∈ earlier, entry.1 ≠ query)
    (first : CausalAliases.FirstReceipt (earlier ++ post) query value before) :
    ∃ afterPrefix after, post = afterPrefix ++ ⟨query, value⟩ :: after ∧ before = earlier ++ afterPrefix := by
  obtain ⟨after, split, fresh⟩ := first
  induction earlier generalizing before with
  | nil => exact ⟨before, after, split, rfl⟩
  | cons entry rest ih =>
    cases before with
    | nil =>
      have equal := (List.cons.inj split).1
      exact False.elim (absent entry List.mem_cons_self (congrArg Sigma.fst equal))
    | cons head before =>
      have equal := List.cons.inj split
      obtain ⟨rfl, tail⟩ := equal
      obtain ⟨postPrefix, later, postSplit, beforeEq⟩ := ih before
        (fun item member => absent item (List.mem_cons_of_mem _ member)) tail
        (fun item member => fresh item (List.mem_cons_of_mem _ member))
      exact ⟨postPrefix, later, postSplit, by simp only [beforeEq, List.cons_append]⟩

/-- The same retained first query is in the actual postlog, with no earlier
visible equal-address receipt. Its window is in the retained pre/scan and
strict post prefix, or its current input, never a future post input. -/
theorem hidden_post (contains : (Outer ⊕ Middle) → Middle → Prop)
    (pre post : QueryLog (spec Outer Middle)) (scan : List (Bool × Sigma (spec Outer Middle)))
    (separate : ∀ deleted, (false, deleted) ∈ scan → ∀ retained, (true, retained) ∈ scan →
      deleted.1 ≠ retained.1)
    (hidden : HiddenPrediction contains (visible pre ++ scan ++ visible post)) :
    ∃ query value before after,
      post = before ++ ⟨query, value⟩ :: after ∧
      (∀ entry ∈ pre ++ kept scan ++ before, entry.1 ≠ query) ∧
      (false, (⟨query, value⟩ : Sigma (spec Outer Middle))) ∈ scan ∧
      ∃ prior ∈ pre ++ kept scan ++ before ++ [⟨query, value⟩], contains prior.1 value := by
  obtain ⟨query, value, markedBefore, markedAfter, split, fresh, deleted, prior, present, embedded⟩ := hidden
  have falseWhole : (false, (⟨query, value⟩ : Sigma (spec Outer Middle))) ∈ visible pre ++ scan ++ visible post := by
    rw [split]
    exact List.mem_append_left _ deleted
  have falseScan : (false, (⟨query, value⟩ : Sigma (spec Outer Middle))) ∈ scan := by
    rcases List.mem_append.mp falseWhole with early | late
    · rcases List.mem_append.mp early with inPre | inScan
      · exact False.elim (no_deleted_visible pre _ inPre)
      · exact inScan
    · exact False.elim (no_deleted_visible post _ late)
  have initial : List.IsPrefix (visible pre) (visible pre ++ scan ++ visible post) :=
    ⟨scan ++ visible post, (List.append_assoc _ _ _).symm⟩
  have marked : List.IsPrefix markedBefore (visible pre ++ scan ++ visible post) :=
    ⟨(true, ⟨query, value⟩) :: markedAfter, split.symm⟩
  have initialBefore : List.IsPrefix (visible pre) markedBefore := by
    rcases List.prefix_or_prefix_of_prefix initial marked with earlier | later
    · exact earlier
    · exact False.elim (no_deleted_visible pre _ (later.mem deleted))
  have absentPre : ∀ entry ∈ pre, entry.1 ≠ query := by
    intro entry member
    apply fresh entry
    apply (kept_member markedBefore entry).mpr
    exact initialBefore.mem (List.mem_map.mpr ⟨entry, member, rfl⟩)
  have absentScan : ∀ entry ∈ kept scan, entry.1 ≠ query := by
    intro entry member equal
    exact separate ⟨query, value⟩ falseScan entry ((kept_member scan entry).mp member) equal.symm
  have absent : ∀ entry ∈ pre ++ kept scan, entry.1 ≠ query := by
    intro entry member
    exact (List.mem_append.mp member).elim (absentPre entry) (absentScan entry)
  have retainedSplit : pre ++ kept scan ++ post = kept markedBefore ++ ⟨query, value⟩ :: kept markedAfter := by
    have mapped := congrArg kept split
    simpa only [kept_append, kept_visible, kept, ite_true] using mapped
  obtain ⟨before, after, postSplit, prefixEq⟩ := first_after_prefix (pre ++ kept scan) post query value
    (kept markedBefore) absent ⟨kept markedAfter, retainedSplit, fresh⟩
  refine ⟨query, value, before, after, postSplit, ?_, falseScan, prior, ?_, embedded⟩
  · intro entry member
    exact fresh entry (prefixEq ▸ member)
  · simpa only [prefixEq] using present

end PQSBImprove.Security.ErasedPostRead
