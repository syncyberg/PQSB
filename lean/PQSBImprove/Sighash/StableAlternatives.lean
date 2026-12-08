/- Own-block-invariant alternative messages on the universal Fields domain.
The representative is selected using the component table with that one block
erased, among contexts whose four concrete component inputs avoid the block.
All other block values may influence this choice. No global independence of
alternatives is assumed.

Actual contexts either refine this representative, expose an original-table
component collision, have an ambiguous selected outpoint, or exhibit the
explicit self-embedded digest event. A fixed selected-index premise removes
only the ambiguity branch; it is not imposed on arbitrary attackers. -/
import PQSBImprove.Sighash.ComponentDependencies
import PQSBImprove.Sighash.AlternativeContexts

namespace PQSBImprove.Sighash.StableAlternatives
open Selection Segwit CanonicalFields ContextBinding ComponentDependencies

variable (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)

/-- Erase exactly one universal canonical block, retaining every other
actual byte input, including every non-ALL preimage. -/
noncomputable def erase (hash : Hash256) (fields : Fields) : Hash256 := by
  classical
  exact fun input => if input ∈ Set.range (block pool first pub fields) then zeroHash else hash input

theorem erase_outside (hash : Hash256) (fields : Fields) (input : Bytes)
    (outside : input ∉ Set.range (block pool first pub fields)) :
    erase pool first pub hash fields input = hash input := by
  simp only [erase, ite_eq_right outside]

theorem erase_inside (hash : Hash256) (fields : Fields) (input : Bytes)
    (inside : input ∈ Set.range (block pool first pub fields)) :
    erase pool first pub hash fields input = zeroHash := by
  simp only [erase, ite_eq_left inside]

theorem erase_congr (left right : Hash256) (fields : Fields)
    (outside : ∀ input, input ∉ Set.range (block pool first pub fields) → left input = right input) :
    erase pool first pub left fields = erase pool first pub right fields := by
  classical
  funext input
  by_cases inside : input ∈ Set.range (block pool first pub fields)
  · rw [erase_inside pool first pub left fields input inside,
      erase_inside pool first pub right fields input inside]
  · rw [erase_outside pool first pub left fields input inside,
      erase_outside pool first pub right fields input inside, outside input inside]

def admissibleAt (admissible : Context → Prop) (fields : Fields) (context : Context) : Prop :=
  admissible context ∧ Avoids context pool first pub fields

def Realizable (hash : Hash256) (admissible : Context → Prop) (fields : Fields) : Prop :=
  AlternativeContexts.Realizable (erase pool first pub hash fields)
    (admissibleAt pool first pub admissible fields) fields

noncomputable def representative (hash : Hash256) (admissible : Context → Prop) (fields : Fields)
    (realized : Realizable pool first pub hash admissible fields) : Context :=
  AlternativeContexts.representative (erase pool first pub hash fields)
    (admissibleAt pool first pub admissible fields) fields realized

theorem representative_spec (hash : Hash256) (admissible : Context → Prop) (fields : Fields)
    (realized : Realizable pool first pub hash admissible fields) :
    let other := representative pool first pub hash admissible fields realized
    other.tx.Serializable ∧ admissible other ∧ Avoids other pool first pub fields ∧
      ofContext (erase pool first pub hash fields) other = fields := by
  have facts := AlternativeContexts.representative_spec (erase pool first pub hash fields)
    (admissibleAt pool first pub admissible fields) fields realized
  exact ⟨facts.1, facts.2.1.1, facts.2.1.2, facts.2.2⟩

noncomputable def query (hash : Hash256) (admissible : Context → Prop) (fields : Fields)
    (script : Bytes) (hashType : UInt8) : Bytes :=
  AlternativeContexts.query (erase pool first pub hash fields)
    (admissibleAt pool first pub admissible fields) fields script hashType

theorem query_of_realizable (hash : Hash256) (admissible : Context → Prop) (fields : Fields)
    (realized : Realizable pool first pub hash admissible fields) (script : Bytes) (hashType : UInt8) :
    query pool first pub hash admissible fields script hashType =
      preimage (erase pool first pub hash fields)
        (representative pool first pub hash admissible fields realized) script hashType :=
  AlternativeContexts.query_of_realizable _ _ _ realized _ _

theorem query_all (hash : Hash256) (admissible : Context → Prop) (fields : Fields) (script : Bytes) :
    query pool first pub hash admissible fields script 1 = message fields script 1 :=
  AlternativeContexts.query_all _ _ _ _

theorem query_length (hash : Hash256) (admissible : Context → Prop) (fields : Fields)
    (script : Bytes) (hashType : UInt8) :
    (query pool first pub hash admissible fields script hashType).length =
      156 + compactWidth script.length + script.length :=
  AlternativeContexts.query_length _ _ _ _ _

theorem query_ne_canonical (hash : Hash256) (admissible : Context → Prop) (fields canonical : Fields)
    (script : Bytes) (gate : Fin 9) {hashType : UInt8} (notAll : hashType ≠ 1) :
    query pool first pub hash admissible fields script hashType ≠ block pool first pub canonical gate :=
  AlternativeContexts.query_ne_canonical _ _ _ _ _ _ _ _ _ notAll

/-- The entire alternative address is invariant under resampling its own
block. This allows arbitrary dependence on every other block. -/
theorem query_stable (left right : Hash256) (admissible : Context → Prop) (fields : Fields)
    (outside : ∀ input, input ∉ Set.range (block pool first pub fields) → left input = right input)
    (script : Bytes) (hashType : UInt8) :
    query pool first pub left admissible fields script hashType =
      query pool first pub right admissible fields script hashType := by
  unfold query
  rw [erase_congr pool first pub left right fields outside]

/-- The alternative reply, not just its address, is unchanged when the same
table supplies component digests and top-level digest replies. -/
theorem reply_stable (left right : Hash256) (admissible : Context → Prop) (fields : Fields)
    (outside : ∀ input, input ∉ Set.range (block pool first pub fields) → left input = right input)
    (script : Bytes) {hashType : UInt8} (notAll : hashType ≠ 1) :
    left (query pool first pub left admissible fields script hashType) =
      right (query pool first pub right admissible fields script hashType) := by
  rw [query_stable pool first pub left right admissible fields outside]
  apply outside
  rintro ⟨gate, same⟩
  exact query_ne_canonical pool first pub right admissible fields fields script gate notAll same.symm

theorem agree_erase (hash : Hash256) (context : Context) (fields : Fields)
    (avoids : Avoids context pool first pub fields) :
    Agree hash (erase pool first pub hash fields) context :=
  agree_of_avoids avoids (fun input outside => (erase_outside pool first pub hash fields input outside).symm)

theorem actual_realizable (hash : Hash256) (admissible : Context → Prop) (context : Context)
    (valid : context.tx.Serializable) (allowed : admissible context)
    (avoids : Avoids context pool first pub (ofContext hash context)) :
    Realizable pool first pub hash admissible (ofContext hash context) :=
  ⟨context, valid, ⟨allowed, avoids⟩, (fields_eq (agree_erase pool first pub hash context _ avoids)).symm⟩

/-- Collision transfer uses both contexts' actual component-input lists.
Erasing cells cannot manufacture the collision branch used below. -/
theorem collision_transfer {left right : Hash256} {context other : Context}
    (sameContext : Agree left right context) (sameOther : Agree left right other) :
    ComponentCollision right context.tx other.tx ↔ ComponentCollision left context.tx other.tx := by
  unfold ComponentCollision
  rw [sameContext _ (all_mem_inputs context (by simp [allInputs])),
    sameOther _ (all_mem_inputs other (by simp [allInputs])),
    sameContext _ (all_mem_inputs context (by simp [allInputs])),
    sameOther _ (all_mem_inputs other (by simp [allInputs])),
    sameContext _ (all_mem_inputs context (by simp [allInputs])),
    sameOther _ (all_mem_inputs other (by simp [allInputs]))]

/-- A concrete original-table collision against an admitted, serializable
context at the same Fields label. Both input lists avoid the erased block. -/
def Collision (hash : Hash256) (admissible : Context → Prop) (context : Context) : Prop :=
  ∃ other : Context, other.tx.Serializable ∧ admissible other ∧
    Avoids other pool first pub (ofContext hash context) ∧
    ofContext hash other = ofContext hash context ∧ ComponentCollision hash context.tx other.tx

theorem representative_original (hash : Hash256) (admissible : Context → Prop) (fields : Fields)
    (realized : Realizable pool first pub hash admissible fields) :
    ofContext hash (representative pool first pub hash admissible fields realized) = fields := by
  have facts := representative_spec pool first pub hash admissible fields realized
  exact (fields_eq (agree_erase pool first pub hash _ fields facts.2.2.1)).trans facts.2.2.2

theorem collision_original (hash : Hash256) (admissible : Context → Prop) (context : Context)
    (avoids : Avoids context pool first pub (ofContext hash context))
    (realized : Realizable pool first pub hash admissible (ofContext hash context))
    (collision : ComponentCollision (erase pool first pub hash (ofContext hash context)) context.tx
      (representative pool first pub hash admissible (ofContext hash context) realized).tx) :
    Collision pool first pub hash admissible context := by
  have facts := representative_spec pool first pub hash admissible (ofContext hash context) realized
  refine ⟨_, facts.1, facts.2.1, facts.2.2.1,
    representative_original pool first pub hash admissible _ realized, ?_⟩
  exact (collision_transfer (agree_erase pool first pub hash context _ avoids)
    (agree_erase pool first pub hash _ _ facts.2.2.1)).mp collision

theorem queries_preserved_or_bad (hash : Hash256) (admissible : Context → Prop) (context : Context)
    (valid : context.tx.Serializable) (allowed : admissible context)
    (avoids : Avoids context pool first pub (ofContext hash context)) :
    (∀ script hashType, preimage hash context script hashType =
      query pool first pub hash admissible (ofContext hash context) script hashType) ∨
      Collision pool first pub hash admissible context ∨ AlternativeContexts.SelectedDuplicate context := by
  let realized := actual_realizable pool first pub hash admissible context valid allowed avoids
  have facts := representative_spec pool first pub hash admissible (ofContext hash context) realized
  have same := agree_erase pool first pub hash context _ avoids
  have fieldEq := (fields_eq same).symm.trans facts.2.2.2.symm
  rcases AlternativeContexts.context_eq_or_bad fieldEq valid facts.1 with equal | collision | duplicate
  · apply Or.inl
    intro script hashType
    rw [query_of_realizable pool first pub hash admissible _ realized]
    exact (preimage_eq same script hashType).trans
      (congrArg (fun selected => preimage (erase pool first pub hash (ofContext hash context)) selected script hashType) equal)
  · exact Or.inr (Or.inl (collision_original pool first pub hash admissible context avoids realized collision))
  · exact Or.inr (Or.inr duplicate)

theorem queries_preserved_at_index (hash : Hash256) (admissible : Context → Prop)
    (index : Nat) (fixedIndex : ∀ context, admissible context → context.inputIndex.val = index)
    (context : Context) (valid : context.tx.Serializable) (allowed : admissible context)
    (avoids : Avoids context pool first pub (ofContext hash context)) :
    (∀ script hashType, preimage hash context script hashType =
      query pool first pub hash admissible (ofContext hash context) script hashType) ∨
      Collision pool first pub hash admissible context := by
  let realized := actual_realizable pool first pub hash admissible context valid allowed avoids
  have facts := representative_spec pool first pub hash admissible (ofContext hash context) realized
  have same := agree_erase pool first pub hash context _ avoids
  have fieldEq := (fields_eq same).symm.trans facts.2.2.2.symm
  have indices := (fixedIndex context allowed).trans (fixedIndex _ facts.2.1).symm
  rcases AlternativeContexts.context_eq_or_collision_at_index fieldEq valid facts.1 indices with equal | collision
  · apply Or.inl
    intro script hashType
    rw [query_of_realizable pool first pub hash admissible _ realized]
    exact (preimage_eq same script hashType).trans
      (congrArg (fun selected => preimage (erase pool first pub hash (ofContext hash context)) selected script hashType) equal)
  · exact Or.inr (collision_original pool first pub hash admissible context avoids realized collision)

/-- This event names a true ALL component input under the original table.
Its length certificate excludes the SHA intermediate-input domain. -/
def SelfEmbedding (hash : Hash256) (context : Context) : Prop :=
  ∃ input ∈ allInputs context.tx, SelfEmbedded hash input ∧ 157 ≤ input.length

/-- Every admitted actual context has either the exact stable alternatives
or an explicit collision, index ambiguity, or self-embedded-digest witness.
Avoidance is discharged by a case split, not assumed as a final interface. -/
theorem queries_preserved_or_event (hash : Hash256) (admissible : Context → Prop) (context : Context)
    (valid : context.tx.Serializable) (allowed : admissible context) :
    (∀ script hashType, preimage hash context script hashType =
      query pool first pub hash admissible (ofContext hash context) script hashType) ∨
      Collision pool first pub hash admissible context ∨ AlternativeContexts.SelectedDuplicate context ∨
        SelfEmbedding hash context := by
  classical
  by_cases avoids : Avoids context pool first pub (ofContext hash context)
  · rcases queries_preserved_or_bad pool first pub hash admissible context valid allowed avoids with
      preserved | collision | duplicate
    · exact Or.inl preserved
    · exact Or.inr (Or.inl collision)
    · exact Or.inr (Or.inr (Or.inl duplicate))
  · have dependency : OwnDependency hash context pool first pub := by
      by_contra absent
      exact avoids ((avoids_own_iff hash context pool first pub).mpr absent)
    exact Or.inr (Or.inr (Or.inr (dependency_selfEmbedded hash context pool first pub dependency)))

/-- Fixed-index callers discharge ambiguity explicitly. This theorem does
not identify the different alternative families belonging to different
selected indices, or remove an index choice from an adversarial game. -/
theorem queries_preserved_or_event_at_index (hash : Hash256) (admissible : Context → Prop)
    (index : Nat) (fixedIndex : ∀ context, admissible context → context.inputIndex.val = index)
    (context : Context) (valid : context.tx.Serializable) (allowed : admissible context) :
    (∀ script hashType, preimage hash context script hashType =
      query pool first pub hash admissible (ofContext hash context) script hashType) ∨
      Collision pool first pub hash admissible context ∨ SelfEmbedding hash context := by
  classical
  by_cases avoids : Avoids context pool first pub (ofContext hash context)
  · rcases queries_preserved_at_index pool first pub hash admissible index fixedIndex
      context valid allowed avoids with preserved | collision
    · exact Or.inl preserved
    · exact Or.inr (Or.inl collision)
  · have dependency : OwnDependency hash context pool first pub := by
      by_contra absent
      exact avoids ((avoids_own_iff hash context pool first pub).mpr absent)
    exact Or.inr (Or.inr (dependency_selfEmbedded hash context pool first pub dependency))

end PQSBImprove.Sighash.StableAlternatives
