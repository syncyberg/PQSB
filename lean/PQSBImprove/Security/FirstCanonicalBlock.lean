/- Select the earliest actual raw query in one canonical nine-coordinate
block, preserving the complete before/after transcript. Prefix owner
provenance rules out hidden inner reads of that block before this boundary.
The statements concern actual execution order, not a sampling law. -/
import PQSBImprove.Security.CausalCanonical

namespace PQSBImprove.Security.FirstCanonicalBlock
open OracleComp OracleSpec LazyDoubleHash LazyDoubleHashFlat FlatAgreement

variable {Outer Middle : Type}

def Free (targets : Fin 9 → Outer) (log : QueryLog (spec Outer Middle)) : Prop :=
  ∀ entry ∈ log, ∀ gate, entry.1 ≠ Sum.inl (targets gate)

/-- The first coordinate is selected from the actual chronological log.
Repeated coordinates and arbitrary other raw inputs remain unchanged. -/
theorem first_nine (targets : Fin 9 → Outer) (log : QueryLog (spec Outer Middle))
    (present : ∃ gate value, (⟨Sum.inl (targets gate), value⟩ : Sigma (spec Outer Middle)) ∈ log) :
    ∃ gate value before after, log = before ++ ⟨Sum.inl (targets gate), value⟩ :: after ∧ Free targets before := by
  classical
  induction log with
  | nil => obtain ⟨_, _, impossible⟩ := present; cases impossible
  | cons head tail ih =>
    by_cases selected : ∃ gate, head.1 = Sum.inl (targets gate)
    · obtain ⟨gate, same⟩ := selected
      refine ⟨gate, head.2, [], tail, ?_, by simp [Free]⟩
      have equal : head = ⟨Sum.inl (targets gate), head.2⟩ := by
        rcases head with ⟨query, value⟩
        exact congrArg (fun query => (⟨query, value⟩ : Sigma (spec Outer Middle))) same
      simp only [List.nil_append, equal]
    · have later : ∃ gate value, (⟨Sum.inl (targets gate), value⟩ : Sigma (spec Outer Middle)) ∈ tail := by
        obtain ⟨gate, value, member⟩ := present
        rcases List.mem_cons.mp member with same | member
        · exact False.elim (selected ⟨gate, (congrArg Sigma.fst same).symm⟩)
        · exact ⟨gate, value, member⟩
      obtain ⟨gate, value, before, after, split, free⟩ := ih later
      refine ⟨gate, value, head :: before, after, by simp only [List.cons_append, split], ?_⟩
      intro entry member index
      rcases List.mem_cons.mp member with rfl | member
      · exact fun same => selected ⟨index, same⟩
      · exact free entry member index

theorem first_receipt (targets : Fin 9 → Outer) (log : QueryLog (spec Outer Middle))
    (gate : Fin 9) (value : Middle) (before after : QueryLog (spec Outer Middle))
    (split : log = before ++ ⟨Sum.inl (targets gate), value⟩ :: after)
    (free : Free targets before) :
    CausalAliases.FirstReceipt log (.inl (targets gate)) value before :=
  ⟨after, split, fun entry member => free entry member gate⟩

variable [DecidableEq Outer] [DecidableEq Middle] [SampleableType Middle]

/-- An inner receipt in a canonical-free actual prefix cannot have a
final owner in that canonical block. Good execution transfers ownership
back to this specified occurrence, so later owner allocation cannot hide
an earlier inner read. The complete final raw log is preserved. -/
theorem prefix_inner_owner {Result : Type} (table : Outer → Middle)
    (client : OracleComp (spec Outer Middle) Result)
    (result : (Result × QueryLog (spec Outer Middle)) × Cache Outer Middle)
    (execution : result ∈ support (simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn table))
      (program client.withQueryLog))) (good : result.2.failed = false)
    (targets : Fin 9 → Outer) (before : QueryLog (spec Outer Middle))
    (initial : List.IsPrefix before result.1.2) (free : Free targets before)
    (middle value : Middle)
    (receipt : (⟨Sum.inr middle, value⟩ : Sigma (spec Outer Middle)) ∈ before)
    (gate : Fin 9) : result.2.owner middle ≠ some (targets gate) := by
  intro owned
  obtain ⟨suffix, whole⟩ := initial
  obtain ⟨left, right, split⟩ := List.mem_iff_append.mp receipt
  have occurrence : result.1.2 = left ++ ⟨Sum.inr middle, value⟩ :: (right ++ suffix) := by
    rw [← whole, split]
    simp only [List.append_assoc, List.cons_append]
  rw [program, fixed_run] at execution
  rcases CausalAliases.logged_owner_prefix table client (empty Outer Middle)
    (empty_invariant Outer Middle) (consistent_empty table) result execution good
    (targets gate) middle value owned left (right ++ suffix) occurrence with initial | assigning
  · cases initial
  · have inBefore : (⟨Sum.inl (targets gate), middle⟩ : Sigma (spec Outer Middle)) ∈ before := by
      rw [split]
      exact List.mem_append_left _ assigning
    exact free _ inBefore gate rfl

end PQSBImprove.Security.FirstCanonicalBlock
