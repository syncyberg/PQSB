/- Deleting receipts does not preserve first-query prediction events.
The exact exception is an earlier deleted copy of the same raw address
and response. Annotation keeps the original chronological occurrence, not
just set membership. This module assigns no probability to that exception
and does not treat a virtual scan as observed post queries. -/
import PQSBImprove.Security.CausalAliases

namespace PQSBImprove.Security.CausalErasure
open OracleComp OracleSpec LazyDoubleHash

section Lists
variable {Entry : Type}

def kept : List (Bool × Entry) → List Entry
  | [] => []
  | (retain, entry) :: rest => if retain then entry :: kept rest else kept rest

def full (log : List (Bool × Entry)) : List Entry := log.map Prod.snd

theorem kept_append (left right : List (Bool × Entry)) : kept (left ++ right) = kept left ++ kept right := by
  induction left with
  | nil => rfl
  | cons entry rest ih => cases entry with
    | mk retain value => cases retain <;> simp only [List.cons_append, kept, Bool.false_eq_true,
        ite_false, ite_true, ih, List.cons_append]

theorem kept_member (log : List (Bool × Entry)) (entry : Entry) :
    entry ∈ kept log ↔ (true, entry) ∈ log := by
  induction log with
  | nil => simp [kept]
  | cons head rest ih => cases head with
    | mk retain value => cases retain <;> simp [kept, ih]

/-- Lift a specific retained occurrence to its original chronological
split. Repeated equal receipts remain distinct occurrences. -/
theorem kept_split (log : List (Bool × Entry)) (before after : List Entry) (entry : Entry)
    (split : kept log = before ++ entry :: after) :
    ∃ leftPart suffix, log = leftPart ++ (true, entry) :: suffix ∧ kept leftPart = before ∧ kept suffix = after := by
  induction log generalizing before with
  | nil =>
    cases before <;> cases split
  | cons head rest ih =>
    obtain ⟨retain, value⟩ := head
    cases retain with
    | false =>
      change kept rest = before ++ entry :: after at split
      obtain ⟨leftPart, suffix, same, left, right⟩ := ih before split
      exact ⟨(false, value) :: leftPart, suffix, by simp only [List.cons_append, same], left, right⟩
    | true =>
      cases before with
      | nil =>
        have equal := List.cons.inj split
        obtain ⟨rfl, tail⟩ := equal
        exact ⟨[], rest, rfl, rfl, tail⟩
      | cons earlier before =>
        have equal := List.cons.inj split
        obtain ⟨rfl, tail⟩ := equal
        obtain ⟨leftPart, suffix, same, left, right⟩ := ih before tail
        exact ⟨(true, value) :: leftPart, suffix, by simp only [List.cons_append, same],
          by simp only [kept, ite_true, left], right⟩

end Lists

variable {Outer Middle : Type}

/-- The retained first query had an earlier erased equal-address receipt.
The response is the same actual value under the supplied full-log cache. -/
def HiddenPrediction (contains : (Outer ⊕ Middle) → Middle → Prop) (log : List (Bool × Sigma (spec Outer Middle))) : Prop :=
  ∃ query value before after,
    log = before ++ (true, (⟨query, value⟩ : Sigma (spec Outer Middle))) :: after ∧
    (∀ entry ∈ kept before, entry.1 ≠ query) ∧
    (false, (⟨query, value⟩ : Sigma (spec Outer Middle))) ∈ before ∧
    ∃ prior ∈ kept before ++ [⟨query, value⟩], contains prior.1 value

/-- A prediction introduced by erasure is either an original prediction,
or exposes precisely an earlier deleted predecessor. No monotonicity of
the prediction predicate under arbitrary sublists is asserted. -/
theorem prediction_or_hidden (contains : (Outer ⊕ Middle) → Middle → Prop)
    (log : List (Bool × Sigma (spec Outer Middle))) (cache : Cache Outer Middle)
    (cached : ∀ entry ∈ full log, cache.raw entry.1 = some entry.2)
    (predicted : CausalAliases.Prediction contains (kept log)) :
    CausalAliases.Prediction contains (full log) ∨ HiddenPrediction contains log := by
  classical
  obtain ⟨query, value, before, ⟨after, split, fresh⟩, prior, present, embedded⟩ := predicted
  obtain ⟨leftPart, suffix, original, keptPrefix, keptSuffix⟩ := kept_split log before after ⟨query, value⟩ split
  by_cases first : ∀ entry ∈ full leftPart, entry.1 ≠ query
  · left
    refine ⟨query, value, full leftPart, ⟨full suffix, ?_, first⟩, prior, ?_, embedded⟩
    · simp only [original, full, List.map_append, List.map_cons]
    · rcases List.mem_append.mp present with earlier | current
      · apply List.mem_append_left
        rw [← keptPrefix] at earlier
        exact List.mem_map.mpr ⟨(true, prior), (kept_member leftPart prior).mp earlier, rfl⟩
      · exact List.mem_append_right _ current
  · right
    push Not at first
    obtain ⟨earlier, member, sameQuery⟩ := first
    obtain ⟨⟨retain, stored⟩, annotated, sameEntry⟩ := List.mem_map.mp member
    dsimp only at sameEntry
    subst earlier
    have inFull : stored ∈ full log := by
      apply List.mem_map.mpr
      exact ⟨(retain, stored), original ▸ List.mem_append_left _ annotated, rfl⟩
    have currentFull : (⟨query, value⟩ : Sigma (spec Outer Middle)) ∈ full log := by
      rw [original]
      apply List.mem_map.mpr
      exact ⟨(true, ⟨query, value⟩), List.mem_append_right _ List.mem_cons_self, rfl⟩
    have old := cached stored inFull
    have current := cached ⟨query, value⟩ currentFull
    rw [sameQuery] at old
    have sameValue : stored.2 = value := Option.some.inj (old.symm.trans current)
    have same : stored = ⟨query, value⟩ := by
      rcases stored with ⟨label, reply⟩
      dsimp only at sameQuery sameValue
      subst label
      subst reply
      rfl
    cases retain with
    | true =>
      have keptMember := (kept_member leftPart stored).mpr annotated
      rw [keptPrefix] at keptMember
      exact False.elim (fresh stored keptMember sameQuery)
    | false =>
      exact ⟨query, value, leftPart, suffix, original,
        fun entry member => fresh entry (keptPrefix ▸ member), same ▸ annotated,
        prior, by simpa only [keptPrefix] using present, embedded⟩

/-- A syntactic classification of deleted entries identifies the exact
query family of the exposed predecessor, without treating it as fresh. -/
theorem hidden_classified (contains : (Outer ⊕ Middle) → Middle → Prop) (log : List (Bool × Sigma (spec Outer Middle)))
    (family : (Outer ⊕ Middle) → Prop)
    (deleted : ∀ entry, (false, entry) ∈ log → family entry.1)
    (hidden : HiddenPrediction contains log) :
    ∃ query value before after,
      log = before ++ (true, (⟨query, value⟩ : Sigma (spec Outer Middle))) :: after ∧
      (∀ entry ∈ kept before, entry.1 ≠ query) ∧
      (false, (⟨query, value⟩ : Sigma (spec Outer Middle))) ∈ before ∧ family query ∧
      ∃ prior ∈ kept before ++ [⟨query, value⟩], contains prior.1 value := by
  obtain ⟨query, value, before, after, split, fresh, erased, predicted⟩ := hidden
  refine ⟨query, value, before, after, split, fresh, erased, ?_, predicted⟩
  apply deleted ⟨query, value⟩
  rw [split]
  exact List.mem_append_left _ erased

end PQSBImprove.Security.CausalErasure
