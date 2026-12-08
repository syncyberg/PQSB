/- Exact component-input locality for all witness-v0 signature modes.
Only three ALL serializations and the selected SINGLE output are consulted.
If one of those inputs enters its own canonical block, an actual ALL
serialization contains its own 32-byte digest. The SINGLE case uses the
selected output's literal occurrence in the all-outputs serialization.

These are deterministic byte statements, not an independence assumption or
a probability bound. Component-query execution/receipts and first-use random
oracle accounting are separate obligations. -/
import PQSBImprove.Sighash.CanonicalFields
import PQSBImprove.Sighash.ContextBinding

namespace PQSBImprove.Sighash.ComponentDependencies
open Selection Segwit CanonicalFields ContextBinding

def allInputs (tx : Sighash.Transaction) : List Bytes :=
  [prevoutBytes tx, sequenceBytes tx, outputBytes tx]

def singleInput (context : Context) : Option Bytes :=
  context.tx.outputs[context.inputIndex.val]?.map Output.bytes

/-- Repeated inputs remain repeated; an absent SINGLE output adds no query. -/
def inputs (context : Context) : List Bytes :=
  allInputs context.tx ++ (singleInput context).toList

theorem inputs_length (context : Context) : (inputs context).length ≤ 4 := by
  simp only [inputs, allInputs, List.length_append, List.length_cons, List.length_nil]
  cases singleInput context <;> simp

theorem all_mem_inputs (context : Context) {input : Bytes} (member : input ∈ allInputs context.tx) :
    input ∈ inputs context := List.mem_append_left _ member

theorem selected_mem_inputs (context : Context) (output : Output)
    (selected : context.tx.outputs[context.inputIndex.val]? = some output) :
    output.bytes ∈ inputs context := by
  simp [inputs, singleInput, selected]

def Agree (left right : Hash256) (context : Context) : Prop :=
  ∀ input ∈ inputs context, left input = right input

theorem prevouts_eq {left right : Hash256} {context : Context} (same : Agree left right context)
    (hashType : UInt8) : prevoutsHash left context.tx hashType = prevoutsHash right context.tx hashType := by
  unfold prevoutsHash
  split
  · rfl
  · exact same _ (all_mem_inputs context (by simp [allInputs, prevoutBytes]))

theorem sequences_eq {left right : Hash256} {context : Context} (same : Agree left right context)
    (hashType : UInt8) : sequenceHash left context.tx hashType = sequenceHash right context.tx hashType := by
  unfold sequenceHash
  split
  · rfl
  · exact same _ (all_mem_inputs context (by simp [allInputs, sequenceBytes]))

theorem outputs_eq {left right : Hash256} {context : Context} (same : Agree left right context)
    (hashType : UInt8) : outputsHash left context hashType = outputsHash right context hashType := by
  unfold outputsHash
  split
  · rfl
  · split
    · cases selected : context.tx.outputs[context.inputIndex.val]? with
      | none => rfl
      | some output => exact same _ (selected_mem_inputs context output selected)
    · exact same _ (all_mem_inputs context (by simp [allInputs, outputBytes]))

/-- Agreement on those concrete inputs preserves every original hash byte,
script suffix, and all ten serialized fields. No hash injectivity is needed. -/
theorem preimage_eq {left right : Hash256} {context : Context} (same : Agree left right context)
    (script : Bytes) (hashType : UInt8) :
    preimage left context script hashType = preimage right context script hashType := by
  simp only [preimage, preimageFields, prevouts_eq same, sequences_eq same, outputs_eq same]

theorem fields_eq {left right : Hash256} {context : Context} (same : Agree left right context) :
    ofContext left context = ofContext right context := by
  simp only [ofContext, ofContextAt, prevouts_eq same, sequences_eq same, outputs_eq same]

/-- A changed message requires a changed digest at a named concrete
serialization input; the selected SINGLE input is not silently omitted. -/
theorem changed_input {left right : Hash256} {context : Context} {script : Bytes} {hashType : UInt8}
    (changed : preimage left context script hashType ≠ preimage right context script hashType) :
    ∃ input ∈ inputs context, left input ≠ right input := by
  classical
  by_contra absent
  have same : Agree left right context := by
    intro input member
    by_contra different
    exact absent ⟨input, member, different⟩
  exact changed (preimage_eq same script hashType)

def OwnBlock (hash : Hash256) (context : Context) (pool : Bytecode.CommitmentPool)
    (first : Nat) (pub : Bytes) : Set Bytes :=
  Set.range (block pool first pub (ofContext hash context))

def OwnDependency (hash : Hash256) (context : Context) (pool : Bytecode.CommitmentPool)
    (first : Nat) (pub : Bytes) : Prop :=
  ∃ input ∈ inputs context, input ∈ OwnBlock hash context pool first pub

/-- This admissibility condition uses only the actual serialized context
and the supplied opaque label, not any oracle response or representative. -/
def Avoids (context : Context) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fields : Fields) : Prop :=
  ∀ input ∈ inputs context, input ∉ Set.range (block pool first pub fields)

theorem avoids_own_iff (hash : Hash256) (context : Context) (pool : Bytecode.CommitmentPool)
    (first : Nat) (pub : Bytes) :
    Avoids context pool first pub (ofContext hash context) ↔
      ¬ OwnDependency hash context pool first pub := by
  simp only [Avoids, OwnDependency, OwnBlock, not_exists, not_and]

theorem agree_of_avoids {left right : Hash256} {context : Context}
    {pool : Bytecode.CommitmentPool} {first : Nat} {pub : Bytes} {fields : Fields}
    (avoids : Avoids context pool first pub fields)
    (outside : ∀ input, input ∉ Set.range (block pool first pub fields) → left input = right input) :
    Agree left right context := fun input member => outside input (avoids input member)

/-- A fixed-label realizing context remains the same realizing context
after any own-block resampling, whenever its concrete inputs avoid that
block. This is a pointwise realization theorem, not a sampler law. -/
theorem realization_stable {left right : Hash256} {context : Context}
    {pool : Bytecode.CommitmentPool} {first : Nat} {pub : Bytes} {fields : Fields}
    (realized : ofContext left context = fields) (avoids : Avoids context pool first pub fields)
    (outside : ∀ input, input ∉ Set.range (block pool first pub fields) → left input = right input) :
    ofContext right context = fields ∧
      ∀ script hashType, preimage left context script hashType = preimage right context script hashType := by
  have same := agree_of_avoids avoids outside
  exact ⟨(fields_eq same).symm.trans realized, preimage_eq same⟩

/-- Resampling only one's own canonical block either preserves every actual
mode message or exposes a concrete component read from that block. -/
theorem preimages_eq_or_dependency (left right : Hash256) (context : Context)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (outside : ∀ input, input ∉ OwnBlock left context pool first pub → left input = right input) :
    (∀ script hashType, preimage left context script hashType = preimage right context script hashType) ∨
      OwnDependency left context pool first pub := by
  classical
  by_cases dependency : OwnDependency left context pool first pub
  · exact Or.inr dependency
  · apply Or.inl
    intro script hashType
    apply preimage_eq
    intro input member
    exact outside input (fun inside => dependency ⟨input, member, inside⟩)

def SelfEmbedded (hash : Hash256) (input : Bytes) : Prop :=
  List.ofFn (hash input) <:+: input

private theorem field_infix (hash : Hash256) (context : Context) (script : Bytes)
    (input : Bytes) (member : List.ofFn (hash input) ∈ preimageFields hash context script 1) :
    List.ofFn (hash input) <:+: preimage hash context script 1 :=
  List.infix_of_mem_flatten member

theorem prevouts_infix (hash : Hash256) (context : Context) (script : Bytes) :
    List.ofFn (hash (prevoutBytes context.tx)) <:+: preimage hash context script 1 := by
  apply field_infix
  simp [preimageFields, prevoutsHash, anyoneCanPay, prevoutBytes]

theorem sequences_infix (hash : Hash256) (context : Context) (script : Bytes) :
    List.ofFn (hash (sequenceBytes context.tx)) <:+: preimage hash context script 1 := by
  apply field_infix
  simp [preimageFields, sequenceHash, anyoneCanPay, baseMode, sequenceBytes]

theorem outputs_infix (hash : Hash256) (context : Context) (script : Bytes) :
    List.ofFn (hash (outputBytes context.tx)) <:+: preimage hash context script 1 := by
  apply field_infix
  simp [preimageFields, outputsHash, baseMode, outputBytes]

theorem selected_infix (context : Context) (output : Output)
    (selected : context.tx.outputs[context.inputIndex.val]? = some output) :
    output.bytes <:+: outputBytes context.tx := by
  apply List.infix_of_mem_flatten
  exact List.mem_map.mpr ⟨output, List.mem_of_getElem? selected, rfl⟩

/-- A SINGLE component in the canonical block embeds the ALL-outputs
digest into that selected output, hence into its actual enclosing
serialization. The digest guessed is H(all outputs), not H(SINGLE). -/
theorem selected_selfEmbedded (hash : Hash256) (context : Context)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (output : Output)
    (selected : context.tx.outputs[context.inputIndex.val]? = some output) (gate : Fin 9)
    (same : output.bytes = block pool first pub (ofContext hash context) gate) :
    SelfEmbedded hash (outputBytes context.tx) ∧ 157 ≤ (outputBytes context.tx).length := by
  have embedded := outputs_infix hash context (actualGateContext pool first pub gate)
  change List.ofFn (hash (outputBytes context.tx)) <:+:
    block pool first pub (ofContext hash context) gate at embedded
  rw [← same] at embedded
  have selectedIn := selected_infix context output selected
  refine ⟨embedded.trans selectedIn, ?_⟩
  have minimum := block_min_length pool first pub (ofContext hash context) gate
  rw [← same] at minimum
  exact minimum.trans selectedIn.length_le

/-- Every own-block dependency exhibits one of the three exact ALL
component inputs containing its own digest. All such witnesses are at least
157 bytes, and therefore belong to the outer domain of the SHA adapter. -/
theorem dependency_selfEmbedded (hash : Hash256) (context : Context)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (dependency : OwnDependency hash context pool first pub) :
    ∃ input ∈ allInputs context.tx, SelfEmbedded hash input ∧ 157 ≤ input.length := by
  obtain ⟨input, member, gate, same⟩ := dependency
  have minimum := block_min_length pool first pub (ofContext hash context) gate
  rw [same] at minimum
  rcases List.mem_append.mp member with all | single
  · simp only [allInputs, List.mem_cons, List.not_mem_nil, or_false] at all
    rcases all with rfl | rfl | rfl
    · refine ⟨_, by simp [allInputs], ?_, minimum⟩
      have embedded := prevouts_infix hash context (actualGateContext pool first pub gate)
      change List.ofFn (hash (prevoutBytes context.tx)) <:+:
        block pool first pub (ofContext hash context) gate at embedded
      exact same ▸ embedded
    · refine ⟨_, by simp [allInputs], ?_, minimum⟩
      have embedded := sequences_infix hash context (actualGateContext pool first pub gate)
      change List.ofFn (hash (sequenceBytes context.tx)) <:+:
        block pool first pub (ofContext hash context) gate at embedded
      exact same ▸ embedded
    · refine ⟨_, by simp [allInputs], ?_, minimum⟩
      have embedded := outputs_infix hash context (actualGateContext pool first pub gate)
      change List.ofFn (hash (outputBytes context.tx)) <:+:
        block pool first pub (ofContext hash context) gate at embedded
      exact same ▸ embedded
  · simp only [singleInput] at single
    cases selected : context.tx.outputs[context.inputIndex.val]? with
    | none => simp [selected] at single
    | some output =>
      have eqInput : input = output.bytes := by simpa [selected] using single
      exact ⟨_, by simp [allInputs],
        selected_selfEmbedded hash context pool first pub output selected gate (same.trans eqInput).symm⟩

/-- Excluding the explicit self-embedding event supplies own-block avoidance
for every actual selected mode, including SINGLE. -/
theorem avoids_of_no_selfEmbedded (hash : Hash256) (context : Context)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (absent : ∀ input ∈ allInputs context.tx, ¬ SelfEmbedded hash input) :
    Avoids context pool first pub (ofContext hash context) := by
  rw [avoids_own_iff]
  intro dependency
  obtain ⟨input, member, embedded, _⟩ := dependency_selfEmbedded hash context pool first pub dependency
  exact absent input member embedded

theorem preimages_stable_of_no_selfEmbedded (left right : Hash256) (context : Context)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (absent : ∀ input ∈ allInputs context.tx, ¬ SelfEmbedded left input)
    (outside : ∀ input, input ∉ OwnBlock left context pool first pub → left input = right input) :
    ofContext left context = ofContext right context ∧
      ∀ script hashType, preimage left context script hashType = preimage right context script hashType := by
  have same := agree_of_avoids (avoids_of_no_selfEmbedded left context pool first pub absent) outside
  exact ⟨fields_eq same, preimage_eq same⟩

end PQSBImprove.Sighash.ComponentDependencies
