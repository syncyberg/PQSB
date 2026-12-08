/- Representatives derived from a finite component receipt history.
Selection reads only that history, not an arbitrary complete hash table.
Compared collision inputs are proved to occur in the same history. This
removes the unqueried-input gap of unrestricted choice representatives.

The history must still be derived from the actual execution. Choosing a
causal prefix before a canonical query, handling missing components and
shared raw SHA aliases, and bounding the resulting events are separate. -/
import PQSBImprove.Sighash.AlternativeContexts
import PQSBImprove.Sighash.ComponentDependencies

namespace PQSBImprove.Sighash.ObservedContexts
open Selection CanonicalFields ContextBinding ComponentDependencies AlternativeContexts

abbrev Receipt := Bytes × (Fin 32 → UInt8)
abbrev History := List Receipt

def Known (history : History) (input : Bytes) : Prop := ∃ value, (input, value) ∈ history

def Consistent (hash : Hash256) (history : History) : Prop :=
  ∀ receipt ∈ history, hash receipt.1 = receipt.2

/-- First recorded reply at this exact input; an absent input has an
explicit zero fallback, which coverage hypotheses exclude when used. -/
def lookup : History → Hash256
  | [], _ => zeroHash
  | (input, value) :: rest, query => if query = input then value else lookup rest query

theorem lookup_eq {hash : Hash256} {history : History} {input : Bytes}
    (consistent : Consistent hash history) (known : Known history input) :
    lookup history input = hash input := by
  induction history with
  | nil => obtain ⟨value, member⟩ := known; cases member
  | cons receipt rest ih =>
    obtain ⟨other, value⟩ := receipt
    by_cases same : input = other
    · subst input
      simpa [lookup] using (consistent (other, value) (by simp)).symm
    · rw [lookup, ite_eq_right same]
      apply ih (fun entry member => consistent entry (List.mem_cons_of_mem _ member))
      obtain ⟨answer, member⟩ := known
      simp only [List.mem_cons, Prod.mk.injEq] at member
      rcases member with equal | member
      · exact (same equal.1).elim
      · exact ⟨answer, member⟩

def CoversAll (history : History) (context : Context) : Prop :=
  ∀ input ∈ allInputs context.tx, Known history input

def Covers (history : History) (context : Context) : Prop :=
  ∀ input ∈ inputs context, Known history input

theorem Covers.all {history : History} {context : Context} (covered : Covers history context) :
    CoversAll history context := fun input member => covered input (all_mem_inputs context member)

theorem all_fields_eq {hash : Hash256} {history : History} {context : Context}
    (consistent : Consistent hash history) (covered : CoversAll history context) :
    ofContext (lookup history) context = ofContext hash context := by
  have previous := lookup_eq consistent (covered _ (by simp [allInputs] : prevoutBytes context.tx ∈ _))
  have sequence := lookup_eq consistent (covered _ (by simp [allInputs] : sequenceBytes context.tx ∈ _))
  have outputs := lookup_eq consistent (covered _ (by simp [allInputs] : outputBytes context.tx ∈ _))
  change (⟨context.tx.version, lookup history (prevoutBytes context.tx),
    lookup history (sequenceBytes context.tx), context.input.previous, context.amount,
    context.input.sequence, lookup history (outputBytes context.tx), context.tx.locktime⟩ : Fields) = _
  rw [previous, sequence, outputs]
  rfl

theorem preimages_eq {hash : Hash256} {history : History} {context : Context}
    (consistent : Consistent hash history) (covered : Covers history context)
    (script : Bytes) (hashType : UInt8) :
    preimage (lookup history) context script hashType = preimage hash context script hashType :=
  preimage_eq (fun input member => lookup_eq consistent (covered input member)) script hashType

def Realized (history : History) (admissible : Context → Prop) (fields : Fields) : Prop :=
  Realizable (lookup history) (fun context => admissible context ∧ CoversAll history context) fields

noncomputable def representative (history : History) (admissible : Context → Prop) (fields : Fields)
    (realized : Realized history admissible fields) : Context :=
  AlternativeContexts.representative (lookup history)
    (fun context => admissible context ∧ CoversAll history context) fields realized

theorem representative_spec (history : History) (admissible : Context → Prop) (fields : Fields)
    (realized : Realized history admissible fields) :
    (representative history admissible fields realized).tx.Serializable ∧
      admissible (representative history admissible fields realized) ∧
      CoversAll history (representative history admissible fields realized) ∧
      ofContext (lookup history) (representative history admissible fields realized) = fields := by
  obtain ⟨valid, ⟨allowed, covered⟩, same⟩ := AlternativeContexts.representative_spec
    (lookup history) (fun context => admissible context ∧ CoversAll history context) fields realized
  exact ⟨valid, allowed, covered, same⟩

theorem actual_realized {hash : Hash256} {history : History} (admissible : Context → Prop)
    (context : Context) (consistent : Consistent hash history) (covered : CoversAll history context)
    (valid : context.tx.Serializable) (allowed : admissible context) :
    Realized history admissible (ofContext hash context) :=
  ⟨context, valid, ⟨allowed, covered⟩, all_fields_eq consistent covered⟩

/-- Both distinct input bytes and their common recorded reply are retained. -/
def Collision (history : History) : Prop :=
  ∃ left right value, (left, value) ∈ history ∧ (right, value) ∈ history ∧ left ≠ right

theorem known_collision {hash : Hash256} {history : History} {left right : Bytes}
    (consistent : Consistent hash history) (leftKnown : Known history left)
    (rightKnown : Known history right) (different : left ≠ right) (same : hash left = hash right) :
    Collision history := by
  obtain ⟨leftValue, leftMember⟩ := leftKnown
  obtain ⟨rightValue, rightMember⟩ := rightKnown
  have equal : leftValue = rightValue :=
    (consistent _ leftMember).symm.trans (same.trans (consistent _ rightMember))
  exact ⟨left, right, leftValue, leftMember, equal.symm ▸ rightMember, different⟩

theorem component_collision {hash : Hash256} {history : History} {left right : Context}
    (consistent : Consistent hash history) (leftCovered : CoversAll history left)
    (rightCovered : CoversAll history right) (collision : ComponentCollision hash left.tx right.tx) :
    Collision history := by
  rcases collision with previous | sequence | outputs
  · exact known_collision consistent (leftCovered _ (by simp [allInputs]))
      (rightCovered _ (by simp [allInputs])) previous.1 previous.2
  · exact known_collision consistent (leftCovered _ (by simp [allInputs]))
      (rightCovered _ (by simp [allInputs])) sequence.1 sequence.2
  · exact known_collision consistent (leftCovered _ (by simp [allInputs]))
      (rightCovered _ (by simp [allInputs])) outputs.1 outputs.2

/-- A history-backed representative agrees with the actual context, or
exposes two actually recorded collision inputs or the selected-index ambiguity. -/
theorem context_eq_or_logged_collision {hash : Hash256} {history : History}
    (admissible : Context → Prop) (context : Context)
    (consistent : Consistent hash history) (covered : CoversAll history context)
    (valid : context.tx.Serializable) (allowed : admissible context) :
    context = representative history admissible (ofContext hash context)
      (actual_realized admissible context consistent covered valid allowed) ∨
      Collision history ∨ SelectedDuplicate context := by
  let realized := actual_realized admissible context consistent covered valid allowed
  have facts := representative_spec history admissible (ofContext hash context) realized
  have same := (all_fields_eq consistent facts.2.2.1).symm.trans facts.2.2.2
  rcases AlternativeContexts.context_eq_or_bad same.symm valid facts.1 with equal | collision | duplicate
  · exact Or.inl equal
  · exact Or.inr (Or.inl (component_collision consistent covered facts.2.2.1 collision))
  · exact Or.inr (Or.inr duplicate)

/-- Fixing the actual selected index removes the duplicate branch without
assuming unrelated outpoints are unique. -/
theorem context_eq_or_logged_collision_at_index {hash : Hash256} {history : History}
    (admissible : Context → Prop) (index : Nat)
    (fixed : ∀ context, admissible context → context.inputIndex.val = index)
    (context : Context) (consistent : Consistent hash history) (covered : CoversAll history context)
    (valid : context.tx.Serializable) (allowed : admissible context) :
    context = representative history admissible (ofContext hash context)
      (actual_realized admissible context consistent covered valid allowed) ∨ Collision history := by
  let realized := actual_realized admissible context consistent covered valid allowed
  have facts := representative_spec history admissible (ofContext hash context) realized
  have same := (all_fields_eq consistent facts.2.2.1).symm.trans facts.2.2.2
  have indices := (fixed context allowed).trans (fixed _ facts.2.1).symm
  rcases context_eq_or_collision_at_index same.symm valid facts.1 indices with equal | collision
  · exact Or.inl equal
  · exact Or.inr (component_collision consistent covered facts.2.2.1 collision)

/-- Total messages computed from the receipt history alone. The fallback
does not claim a realizing transaction for an unrealized field label. -/
noncomputable def query (history : History) (admissible : Context → Prop)
    (fields : Fields) (script : Bytes) (hashType : UInt8) : Bytes := by
  classical
  exact if realized : Realized history admissible fields then
    preimage (lookup history) (representative history admissible fields realized) script hashType
  else message fields script hashType

theorem query_of_realized (history : History) (admissible : Context → Prop)
    (fields : Fields) (realized : Realized history admissible fields) (script : Bytes) (hashType : UInt8) :
    query history admissible fields script hashType =
      preimage (lookup history) (representative history admissible fields realized) script hashType := by
  simp only [query, dite_eq_left realized]

theorem query_all (history : History) (admissible : Context → Prop) (fields : Fields) (script : Bytes) :
    query history admissible fields script 1 = message fields script 1 := by
  classical
  by_cases realized : Realized history admissible fields
  · rw [query_of_realized history admissible fields realized, ← message_ofContext,
      (representative_spec history admissible fields realized).2.2.2]
  · simp only [query, dite_eq_right realized]

theorem query_length (history : History) (admissible : Context → Prop) (fields : Fields)
    (script : Bytes) (hashType : UInt8) :
    (query history admissible fields script hashType).length =
      156 + compactWidth script.length + script.length := by
  classical
  by_cases realized : Realized history admissible fields
  · rw [query_of_realized history admissible fields realized, preimage_length]
  · simp only [query, dite_eq_right realized, message_length]

/-- All actual modes are preserved when their at most four component
requests are in the history, unless two recorded inputs collide or the
selected outpoint is ambiguous. No global collision-freedom premise is used. -/
theorem queries_preserved_or_logged_collision {hash : Hash256} {history : History}
    (admissible : Context → Prop) (context : Context)
    (consistent : Consistent hash history) (covered : Covers history context)
    (valid : context.tx.Serializable) (allowed : admissible context) :
    (∀ script hashType, preimage hash context script hashType =
      query history admissible (ofContext hash context) script hashType) ∨
      Collision history ∨ SelectedDuplicate context := by
  rcases context_eq_or_logged_collision admissible context consistent covered.all valid allowed with
    equal | collision | duplicate
  · left
    intro script hashType
    rw [query_of_realized history admissible _
      (actual_realized admissible context consistent covered.all valid allowed), ← equal]
    exact (preimages_eq consistent covered script hashType).symm
  · exact Or.inr (Or.inl collision)
  · exact Or.inr (Or.inr duplicate)

theorem queries_preserved_or_logged_collision_at_index {hash : Hash256} {history : History}
    (admissible : Context → Prop) (index : Nat)
    (fixed : ∀ context, admissible context → context.inputIndex.val = index)
    (context : Context) (consistent : Consistent hash history) (covered : Covers history context)
    (valid : context.tx.Serializable) (allowed : admissible context) :
    (∀ script hashType, preimage hash context script hashType =
      query history admissible (ofContext hash context) script hashType) ∨ Collision history := by
  rcases context_eq_or_logged_collision_at_index admissible index fixed context
    consistent covered.all valid allowed with equal | collision
  · left
    intro script hashType
    rw [query_of_realized history admissible _
      (actual_realized admissible context consistent covered.all valid allowed), ← equal]
    exact (preimages_eq consistent covered script hashType).symm
  · exact Or.inr collision

end PQSBImprove.Sighash.ObservedContexts
