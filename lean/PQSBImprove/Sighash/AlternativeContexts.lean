/- Alternative BIP143 messages descend to opaque ALL labels only with the
actual component-collision and selected-outpoint ambiguity branches retained.
The representative is chosen from serializable contexts under one common
hash function. It may depend on that function's entire table. Nothing here
asserts that representatives or alternative addresses depend only on an
independent outside table, or that arbitrary decoded transactions are valid. -/
module
public import PQSBImprove.Sighash.CanonicalFields

@[expose] public section
namespace PQSBImprove.Sighash.AlternativeContexts
open Selection Segwit CanonicalFields ContextBinding

/-- A second occurrence of the currently selected outpoint, rather than
an unrelated duplicate elsewhere in the input list. -/
def SelectedDuplicate (context : Context) : Prop :=
  ∃ other : Fin context.tx.inputs.length, other ≠ context.inputIndex ∧
    context.tx.inputs[other].previous = context.input.previous

theorem SelectedDuplicate.duplicateInputs {context : Context}
    (duplicate : SelectedDuplicate context) : DuplicateInputs context.tx := by
  obtain ⟨other, different, same⟩ := duplicate
  exact ⟨other, context.inputIndex, different, same⟩

theorem fields_eq_iff_all (hash : Hash256) (left right : Context) (script : Bytes) :
    ofContext hash left = ofContext hash right ↔
      preimage hash left script 1 = preimage hash right script 1 := by
  constructor
  · intro same
    exact congrArg (fun fields => message fields script 1) same
  · intro same
    exact fields_of_message_eq same

theorem index_eq_or_selectedDuplicate {left right : Context} (sameTx : left.tx = right.tx)
    (previous : left.input.previous = right.input.previous) :
    left.inputIndex.val = right.inputIndex.val ∨ SelectedDuplicate left := by
  cases left with
  | mk leftTx leftIndex leftAmount =>
    cases right with
    | mk rightTx rightIndex rightAmount =>
      cases sameTx
      by_cases same : leftIndex = rightIndex
      · exact Or.inl (congrArg Fin.val same)
      · exact Or.inr ⟨rightIndex, Ne.symm same, previous.symm⟩

/-- Equal ALL fields bind the actual context, unless a compared component
input collides or the selected outpoint occurs at another input position. -/
theorem context_eq_or_bad {hash : Hash256} {left right : Context}
    (fields : ofContext hash left = ofContext hash right)
    (leftValid : left.tx.Serializable) (rightValid : right.tx.Serializable) :
    left = right ∨ ComponentCollision hash left.tx right.tx ∨ SelectedDuplicate left := by
  have same := (fields_eq_iff_all hash left right []).mp fields
  have recovered := all_fields same
  rcases recovered.transaction_or_collision leftValid rightValid with ⟨transaction, amount⟩ | collision
  · rcases index_eq_or_selectedDuplicate transaction recovered.outpoint with indices | duplicate
    · exact Or.inl (context_eq_of_fields transaction indices amount)
    · exact Or.inr (Or.inr duplicate)
  · exact Or.inr (Or.inl collision)

theorem context_eq {hash : Hash256} {left right : Context}
    (fields : ofContext hash left = ofContext hash right)
    (leftValid : left.tx.Serializable) (rightValid : right.tx.Serializable)
    (noCollision : ¬ ComponentCollision hash left.tx right.tx)
    (unique : ¬ SelectedDuplicate left) : left = right := by
  rcases context_eq_or_bad fields leftValid rightValid with equal | collision | duplicate
  · exact equal
  · exact (noCollision collision).elim
  · exact (unique duplicate).elim

/-- Production index-zero callers can use the supplied index equality even
when some unrelated or selected outpoint is duplicated. -/
theorem context_eq_or_collision_at_index {hash : Hash256} {left right : Context}
    (fields : ofContext hash left = ofContext hash right)
    (leftValid : left.tx.Serializable) (rightValid : right.tx.Serializable)
    (index : left.inputIndex.val = right.inputIndex.val) :
    left = right ∨ ComponentCollision hash left.tx right.tx :=
  context_eq_or_collision ((fields_eq_iff_all hash left right []).mp fields)
    leftValid rightValid index

theorem all_preimages_or_bad {hash : Hash256} {left right : Context}
    (fields : ofContext hash left = ofContext hash right)
    (leftValid : left.tx.Serializable) (rightValid : right.tx.Serializable) :
    (∀ script hashType, preimage hash left script hashType = preimage hash right script hashType) ∨
      ComponentCollision hash left.tx right.tx ∨ SelectedDuplicate left := by
  rcases context_eq_or_bad fields leftValid rightValid with rfl | collision | duplicate
  · exact Or.inl (fun _ _ => rfl)
  · exact Or.inr (Or.inl collision)
  · exact Or.inr (Or.inr duplicate)

/-- The exact ambiguity already demonstrated by ContextBinding also occurs
at equal opaque field labels. No component collision is present. -/
theorem fields_do_not_determine_alternatives :
    ∃ hash : Hash256, ∃ left right : Context,
      left.tx.Serializable ∧ right.tx.Serializable ∧
      ofContext hash left = ofContext hash right ∧
      ¬ ComponentCollision hash left.tx right.tx ∧
      preimage hash left [] 3 ≠ preimage hash right [] 3 := by
  obtain ⟨hash, left, right, leftValid, rightValid, _, _, noCollision, same, different⟩ :=
    duplicate_index_counterexample
  exact ⟨hash, left, right, leftValid, rightValid,
    (fields_eq_iff_all hash left right []).mpr same, noCollision, different⟩

/-- An optional context predicate allows a fixed selected index, resource
bounds, or other independently justified admissibility restrictions. It is
not assumed that every opaque label has a realizing context. -/
def Realizable (hash : Hash256) (admissible : Context → Prop) (fields : Fields) : Prop :=
  ∃ context, context.tx.Serializable ∧ admissible context ∧ ofContext hash context = fields

noncomputable def representative (hash : Hash256) (admissible : Context → Prop) (fields : Fields)
    (realizable : Realizable hash admissible fields) : Context := Classical.choose realizable

theorem representative_spec (hash : Hash256) (admissible : Context → Prop) (fields : Fields)
    (realizable : Realizable hash admissible fields) :
    (representative hash admissible fields realizable).tx.Serializable ∧
      admissible (representative hash admissible fields realizable) ∧
      ofContext hash (representative hash admissible fields realizable) = fields :=
  Classical.choose_spec realizable

theorem actual_realizable (hash : Hash256) (admissible : Context → Prop) (context : Context)
    (valid : context.tx.Serializable) (allowed : admissible context) :
    Realizable hash admissible (ofContext hash context) := ⟨context, valid, allowed, rfl⟩

/-- Total alternative bytes on the universal label space. Unrealizable
labels use a syntactic opaque-field message, which is never substituted for
an actual admitted context. This completion makes no realizability claim. -/
noncomputable def query (hash : Hash256) (admissible : Context → Prop) (fields : Fields)
    (script : Bytes) (hashType : UInt8) : Bytes := by
  classical
  exact if realizable : Realizable hash admissible fields then
    preimage hash (representative hash admissible fields realizable) script hashType
  else message fields script hashType

theorem query_of_realizable (hash : Hash256) (admissible : Context → Prop) (fields : Fields)
    (realizable : Realizable hash admissible fields) (script : Bytes) (hashType : UInt8) :
    query hash admissible fields script hashType =
      preimage hash (representative hash admissible fields realizable) script hashType := by
  simp only [query, dite_eq_left realizable]

theorem query_of_unrealizable (hash : Hash256) (admissible : Context → Prop) (fields : Fields)
    (unrealizable : ¬ Realizable hash admissible fields) (script : Bytes) (hashType : UInt8) :
    query hash admissible fields script hashType = message fields script hashType := by
  simp only [query, dite_eq_right unrealizable]

/-- Regardless of realizability, the canonical branch is precisely the
universal opaque-field message. -/
theorem query_all (hash : Hash256) (admissible : Context → Prop) (fields : Fields) (script : Bytes) :
    query hash admissible fields script 1 = message fields script 1 := by
  classical
  by_cases realizable : Realizable hash admissible fields
  · rw [query_of_realizable hash admissible fields realizable,
      ← message_ofContext, (representative_spec hash admissible fields realizable).2.2]
  · exact query_of_unrealizable hash admissible fields realizable script 1

theorem query_length (hash : Hash256) (admissible : Context → Prop) (fields : Fields)
    (script : Bytes) (hashType : UInt8) :
    (query hash admissible fields script hashType).length =
      156 + compactWidth script.length + script.length := by
  classical
  by_cases realizable : Realizable hash admissible fields
  · rw [query_of_realizable hash admissible fields realizable, preimage_length]
  · rw [query_of_unrealizable hash admissible fields realizable, message_length]

/-- All completed non-ALL labels remain outside every canonical byte block.
This separates byte domains, not the dependencies used to select addresses. -/
theorem query_ne_canonical (hash : Hash256) (admissible : Context → Prop)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fields canonical : Fields) (script : Bytes) (gate : Fin 9) {hashType : UInt8}
    (notAll : hashType ≠ 1) :
    query hash admissible fields script hashType ≠ block pool first pub canonical gate := by
  classical
  by_cases realizable : Realizable hash admissible fields
  · rw [query_of_realizable hash admissible fields realizable]
    exact Ne.symm (block_ne_actual_other pool first pub canonical gate hash _ script notAll)
  · rw [query_of_unrealizable hash admissible fields realizable]
    exact Ne.symm (block_ne_other pool first pub canonical fields gate script notAll)

/-- The exact compared component inputs and the actual selected-outpoint
ambiguity remain explicit when replacing an admitted context by its label. -/
theorem queries_preserved_or_bad (hash : Hash256) (admissible : Context → Prop) (context : Context)
    (valid : context.tx.Serializable) (allowed : admissible context) :
    (∀ script hashType, preimage hash context script hashType =
      query hash admissible (ofContext hash context) script hashType) ∨
      ComponentCollision hash context.tx
        (representative hash admissible (ofContext hash context)
          (actual_realizable hash admissible context valid allowed)).tx ∨
      SelectedDuplicate context := by
  let realized := actual_realizable hash admissible context valid allowed
  have facts := representative_spec hash admissible (ofContext hash context) realized
  rcases all_preimages_or_bad facts.2.2.symm valid facts.1 with same | collision | duplicate
  · refine Or.inl (fun script hashType => ?_)
    rw [query_of_realizable hash admissible (ofContext hash context) realized]
    exact same script hashType
  · exact Or.inr (Or.inl collision)
  · exact Or.inr (Or.inr duplicate)

/-- If the admissible family fixes the input index, only the actual
component-collision branch is needed. No global collision freedom is assumed. -/
theorem queries_preserved_or_collision_at_index (hash : Hash256) (admissible : Context → Prop)
    (index : Nat) (fixedIndex : ∀ context, admissible context → context.inputIndex.val = index)
    (context : Context) (valid : context.tx.Serializable) (allowed : admissible context) :
    (∀ script hashType, preimage hash context script hashType =
      query hash admissible (ofContext hash context) script hashType) ∨
      ComponentCollision hash context.tx
        (representative hash admissible (ofContext hash context)
          (actual_realizable hash admissible context valid allowed)).tx := by
  let realized := actual_realizable hash admissible context valid allowed
  have facts := representative_spec hash admissible (ofContext hash context) realized
  have indices := (fixedIndex context allowed).trans (fixedIndex _ facts.2.1).symm
  rcases context_eq_or_collision_at_index facts.2.2.symm valid facts.1 indices with same | collision
  · refine Or.inl (fun script hashType => ?_)
    rw [query_of_realizable hash admissible (ofContext hash context) realized]
    exact congrArg (fun selected => preimage hash selected script hashType) same
  · exact Or.inr collision

end PQSBImprove.Sighash.AlternativeContexts
