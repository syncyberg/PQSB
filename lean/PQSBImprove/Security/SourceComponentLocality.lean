/- Component locality for the production one-input spend-builder path.
Every short non-32-byte aggregate is outside the entire canonical ALL
partition. The nonce-invariant prevouts and outputs are explicitly read
once from the physical oracle. In particular, a 32-byte output aggregate
is retained as that actual read; it is not replaced by an independent
beta composition or silently treated as an outer input.

After those exact preread values are retained in the prephase return,
the one-input per-nonce sequence component is a four-byte outside cell.
The resulting canonical label family depends only on that return and the
outside table. This does not restrict arbitrary forged transactions, or
claim that generic Lock.search always receives a one-input transaction. -/
import PQSBImprove.Security.SourceByteBounds
import PQSBImprove.Security.PrefixCounting

namespace PQSBImprove.Security.SourceComponentLocality
open OracleComp OracleSpec Selection Segwit Sighash CanonicalFields ContextBinding
open TypedHashChain ByteDoubleHash CausalByteHistory

/-- Short aggregate inputs cannot be canonical ALL preimages, regardless
of the opaque fields or gate. This statement also covers length 32, but
only non-32 inputs belong to the outer flat-table domain. -/
theorem short_not_canonical (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (input : Bytes) (short : input.length < 157) (fields : Fields) (gate : Fin 9) :
    input ≠ block pool first pub fields gate := by
  intro same
  have minimum := block_min_length pool first pub fields gate
  rw [← same] at minimum
  omega

theorem short_components (context : Context) (fits : FullChallengeProgram.ComponentFits 156 context)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (input : Bytes) (member : input ∈ ComponentDependencies.allInputs context.tx)
    (fields : Fields) (gate : Fin 9) : input ≠ block pool first pub fields gate := by
  apply short_not_canonical pool first pub input _ fields gate
  simp only [ComponentDependencies.allInputs, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact Nat.lt_succ_of_le fits.prevouts
  · exact Nat.lt_succ_of_le fits.sequences
  · exact Nat.lt_succ_of_le fits.outputs

def shortOther (bound : Nat) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound) (input : Bytes) (bounded : input.length ≤ bound)
    (not32 : input.length ≠ 32) (short : input.length < 157) : CanonicalBlocks.Other bound pool first pub fits :=
  ⟨⟨ofBytes input bounded, by simpa only [bytes_ofBytes] using not32⟩, by
    rintro ⟨⟨fields, gate⟩, same⟩
    have equal := congrArg (fun value : Outside32 bound => bytes value.val) same
    exact short_not_canonical pool first pub input short fields gate equal.symm⟩

/-- The whole canonical answer table may vary. The actual short outer
cell is determined by the retained outside table alone. -/
theorem short_flat (bound : Nat) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound) (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
    (answers : AdaptiveBlocks.Answers Fields) (input : Bytes) (bounded : input.length ≤ bound)
    (not32 : input.length ≠ 32) (short : input.length < 157) :
    PrefixCounting.flat bound pool first pub fits outside answers
      (shortOther bound pool first pub fits input bounded not32 short).val =
        CanonicalBlocks.responseEquiv.symm (outside (shortOther bound pool first pub fits input bounded not32 short)) := by
  let other := shortOther bound pool first pub fits input bounded not32 short
  change CanonicalBlocks.responseEquiv.symm
    (Sum.elim (Function.uncurry answers) outside ((CanonicalBlocks.labels bound pool first pub fits).symm other.val)) = _
  rw [← CanonicalBlocks.labels_other bound pool first pub fits other, Equiv.symm_apply_apply]
  rfl

/-- The actual supported good raw execution supplies digest equality at a
recorded short outer cell. No global physical/flat oracle equality is used. -/
theorem recorded_short {bound : Nat} {Result : Type} (enough : 32 ≤ bound)
    (run : AllModeSelector.Run bound Result) (raw : QueryLog (byteSpec bound))
    (sameLog : run.result.1.2 = relabel enough raw)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
    (answers : AdaptiveBlocks.Answers Fields)
    (factored : run.flat = PrefixCounting.flat bound pool first pub fits outside answers)
    (input : Bytes) (bounded : input.length ≤ bound) (not32 : input.length ≠ 32)
    (short : input.length < 157) (value : Middle)
    (known : (input, value) ∈ ObservedCompletion.history enough raw) :
    value = CanonicalBlocks.responseEquiv.symm
      (outside (shortOther bound pool first pub fits input bounded not32 short)) := by
  have actual := run.outer_value enough raw sameLog
    (shortOther bound pool first pub fits input bounded not32 short).val value known
  rw [factored, short_flat] at actual
  exact actual.symm

theorem selected_input (context : Context) (input : Sighash.Input) (single : context.tx.inputs = [input]) :
    context.input = input := by
  have member : context.input ∈ context.tx.inputs := List.get_mem _ _
  rw [single] at member
  exact List.mem_singleton.mp member

theorem nonce_inputs (context : Context) (input : Sighash.Input) (single : context.tx.inputs = [input])
    (nonce : SourceByteBounds.Nonce) :
    (context.withNonce nonce.1 nonce.2).tx.inputs = [{input with sequence := nonce.1}] := by
  have index : context.inputIndex.val = 0 := by
    have bounded := context.inputIndex.isLt
    have length : context.tx.inputs.length = 1 := by rw [single]; rfl
    omega
  simp [Context.withNonce, single, index]

theorem nonce_prevouts (context : Context) (input : Sighash.Input) (single : context.tx.inputs = [input])
    (nonce : SourceByteBounds.Nonce) :
    prevoutBytes (context.withNonce nonce.1 nonce.2).tx = input.previous.bytes := by
  simp only [prevoutBytes, nonce_inputs context input single nonce, List.flatMap_cons,
    List.flatMap_nil, List.append_nil]

theorem nonce_sequences (context : Context) (input : Sighash.Input) (single : context.tx.inputs = [input])
    (nonce : SourceByteBounds.Nonce) :
    sequenceBytes (context.withNonce nonce.1 nonce.2).tx = littleEndian 4 nonce.1.toNat := by
  simp only [sequenceBytes, nonce_inputs context input single nonce, List.flatMap_cons,
    List.flatMap_nil, List.append_nil]

theorem nonce_outputs (context : Context) (nonce : SourceByteBounds.Nonce) :
    outputBytes (context.withNonce nonce.1 nonce.2).tx = outputBytes context.tx := rfl

theorem builder_component_lengths (context : Context) (input : Sighash.Input) (output : Sighash.Output)
    (single : context.tx.inputs = [input]) (oneOutput : context.tx.outputs = [output])
    (scriptBound : output.script.length ≤ 42) :
    (prevoutBytes context.tx).length = 36 ∧ (sequenceBytes context.tx).length = 4 ∧
      (outputBytes context.tx).length ≤ 51 := by
  have width : compactWidth output.script.length = 1 := by
    simp only [compactWidth, show output.script.length < 253 by omega, ite_true]
  refine ⟨by simp [prevoutBytes, single], by simp [sequenceBytes, single], ?_⟩
  simpa only [outputBytes, oneOutput, List.flatMap_cons, List.flatMap_nil, List.append_nil, Output.bytes_length, width] using
    (show 8 + 1 + output.script.length ≤ 51 by omega)

/-- The pinned address builder permits witness programs through 40 bytes,
so its output script has at most 42 bytes. P2PKH and P2SH are shorter. The
explicit shape premises correspond to the actual one-input/one-output
builder; they are not imposed on generic transactions or forged spends. -/
theorem builder_components (context : Context) (input : Sighash.Input) (output : Sighash.Output)
    (single : context.tx.inputs = [input]) (oneOutput : context.tx.outputs = [output])
    (scriptBound : output.script.length ≤ 42) : FullChallengeProgram.ComponentFits 156 context := by
  have width : compactWidth output.script.length = 1 := by
    simp only [compactWidth, show output.script.length < 253 by omega, ite_true]
  constructor
  · simp [single]
  · simp [single]
  · simpa only [oneOutput, List.flatMap_cons, List.flatMap_nil, List.append_nil, Output.bytes_length, width] using
      (show 8 + 1 + output.script.length ≤ 156 by omega)

/-- These two actual double-SHA reads are nonce-invariant. A possibly
32-byte output serialization keeps its real first and second raw queries. -/
def preread {bound : Nat} (enough : 520 ≤ bound) (context : Context)
    (fits : FullChallengeProgram.ComponentFits bound context) :
    OracleComp (SharedBaseQueries.RawSpec bound) (Middle × Middle) := do
  let previous ← FullChallengeProgram.digest enough (ofBytes (prevoutBytes context.tx) fits.prevouts)
  let outputs ← FullChallengeProgram.digest enough (ofBytes (outputBytes context.tx) fits.outputs)
  pure (previous, outputs)

theorem preread_eval {bound : Nat} (enough : 520 ≤ bound) (context : Context)
    (fits : FullChallengeProgram.ComponentFits bound context) (oracle : ByteOracleDomains.FullInput bound → Item) :
    evalWithAnswerFn (QueryImpl.ofFn oracle) (preread enough context fits) =
      (FullChallengeProgram.hash enough oracle (prevoutBytes context.tx),
        FullChallengeProgram.hash enough oracle (outputBytes context.tx)) := by
  simp only [preread, evalWithAnswerFn_bind, FullChallengeProgram.digest_eval_hash,
    evalWithAnswerFn_pure]
  rfl

theorem preread_bound {bound : Nat} (enough : 520 ≤ bound) (context : Context)
    (fits : FullChallengeProgram.ComponentFits bound context) : IsTotalQueryBound (preread enough context fits) 4 := by
  apply isTotalQueryBound_bind (FullChallengeProgram.digest_bound enough _) (n₂ := 2)
  intro previous
  simpa only [Nat.add_zero] using isTotalQueryBound_bind (FullChallengeProgram.digest_bound enough _) (n₂ := 0)
    (fun outputs => (show IsTotalQueryBound (pure (previous, outputs) :
      OracleComp (SharedBaseQueries.RawSpec bound) (Middle × Middle)) 0 from trivial))

theorem nonce_prevouts_eq (context : Context) (input : Sighash.Input) (single : context.tx.inputs = [input])
    (nonce : SourceByteBounds.Nonce) :
    prevoutBytes (context.withNonce nonce.1 nonce.2).tx = prevoutBytes context.tx := by
  rw [nonce_prevouts context input single nonce]
  simp only [prevoutBytes, single, List.flatMap_cons, List.flatMap_nil, List.append_nil]

noncomputable def sequenceDigest (bound : Nat) (enough : 520 ≤ bound)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (fits : blockBound pool first pub ≤ bound)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
    (sequence : UInt32) : Middle :=
  CanonicalBlocks.responseEquiv.symm (outside
    (shortOther bound pool first pub fits (littleEndian 4 sequence.toNat)
      (by simpa only [littleEndian_length] using (show 4 ≤ bound by omega))
      (by simp) (by simp)))

/-- Once the nonce-invariant actual components have been read, only the
four-byte sequence cell is consulted to determine the label. This function
has no canonical-block-table argument. -/
noncomputable def label (bound : Nat) (enough : 520 ≤ bound)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (fits : blockBound pool first pub ≤ bound)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
    (context : Context) (preread : Middle × Middle) (nonce : SourceByteBounds.Nonce) : Fields :=
  ⟨context.tx.version, preread.1, sequenceDigest bound enough pool first pub fits outside nonce.1,
    context.input.previous, context.amount, nonce.1, preread.2, nonce.2⟩

theorem label_injective (bound : Nat) (enough : 520 ≤ bound)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (fits : blockBound pool first pub ≤ bound)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
    (context : Context) (preread : Middle × Middle) :
    Function.Injective (label bound enough pool first pub fits outside context preread) := by
  intro left right same
  exact Prod.ext (congrArg Fields.sequence same) (congrArg Fields.locktime same)

/-- This is a pointwise refinement with the actual preread results and
actual sequence digest. There is no oracle independence premise. -/
theorem fields_eq_label (bound : Nat) (enough : 520 ≤ bound)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (fits : blockBound pool first pub ≤ bound)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
    (context : Context) (input : Sighash.Input) (single : context.tx.inputs = [input])
    (hash : Hash256) (preread : Middle × Middle)
    (previous : hash (prevoutBytes context.tx) = preread.1)
    (outputs : hash (outputBytes context.tx) = preread.2) (nonce : SourceByteBounds.Nonce)
    (sequence : hash (littleEndian 4 nonce.1.toNat) = sequenceDigest bound enough pool first pub fits outside nonce.1) :
    ofContext hash (context.withNonce nonce.1 nonce.2) =
      label bound enough pool first pub fits outside context preread nonce := by
  change Fields.mk context.tx.version (hash (prevoutBytes (context.withNonce nonce.1 nonce.2).tx))
    (hash (sequenceBytes (context.withNonce nonce.1 nonce.2).tx))
    (context.withNonce nonce.1 nonce.2).input.previous context.amount
    (context.withNonce nonce.1 nonce.2).input.sequence
    (hash (outputBytes (context.withNonce nonce.1 nonce.2).tx)) nonce.2 = _
  rw [nonce_prevouts_eq context input single nonce, nonce_sequences context input single nonce,
    nonce_outputs, previous, outputs, sequence, Context.withNonce_outpoint, Context.withNonce_sequence]
  rfl

/-- The sequence digest equality required above follows from the actual
recorded complete digest in a good supported shared-oracle execution. -/
theorem recorded_sequence {bound : Nat} {Result : Type} (enough : 520 ≤ bound)
    (run : AllModeSelector.Run bound Result) (raw : QueryLog (byteSpec bound))
    (sameLog : run.result.1.2 = relabel (by omega : 32 ≤ bound) raw)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (fits : blockBound pool first pub ≤ bound)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
    (answers : AdaptiveBlocks.Answers Fields)
    (factored : run.flat = PrefixCounting.flat bound pool first pub fits outside answers)
    (hash : Hash256) (consistent : ObservedContexts.Consistent hash
      (ObservedCompletion.history (by omega : 32 ≤ bound) raw)) (sequence : UInt32)
    (known : ObservedContexts.Known (ObservedCompletion.history (by omega : 32 ≤ bound) raw)
      (littleEndian 4 sequence.toNat)) :
    hash (littleEndian 4 sequence.toNat) = sequenceDigest bound enough pool first pub fits outside sequence := by
  obtain ⟨value, member⟩ := known
  have exactValue := consistent _ member
  change hash (littleEndian 4 sequence.toNat) = value at exactValue
  rw [exactValue]
  exact recorded_short (by omega) run raw sameLog pool first pub fits outside answers factored
    (littleEndian 4 sequence.toNat) (by simpa only [littleEndian_length] using (show 4 ≤ bound by omega))
    (by simp) (by simp) value member

/-- The actual nonce-specific fields equal the fixed outside/preread label.
Only the recorded four-byte sequence digest varies across attempts. The
same actual output preread is retained even when its serialization has length 32. -/
theorem recorded_fields {bound : Nat} {Result : Type} (enough : 520 ≤ bound)
    (run : AllModeSelector.Run bound Result) (raw : QueryLog (byteSpec bound))
    (sameLog : run.result.1.2 = relabel (by omega : 32 ≤ bound) raw)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (fits : blockBound pool first pub ≤ bound)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
    (answers : AdaptiveBlocks.Answers Fields)
    (factored : run.flat = PrefixCounting.flat bound pool first pub fits outside answers)
    (context : Context) (input : Sighash.Input) (single : context.tx.inputs = [input])
    (hash : Hash256) (consistent : ObservedContexts.Consistent hash
      (ObservedCompletion.history (by omega : 32 ≤ bound) raw)) (preread : Middle × Middle)
    (previous : hash (prevoutBytes context.tx) = preread.1)
    (outputs : hash (outputBytes context.tx) = preread.2) (nonce : SourceByteBounds.Nonce)
    (covered : ObservedContexts.CoversAll (ObservedCompletion.history (by omega : 32 ≤ bound) raw)
      (context.withNonce nonce.1 nonce.2)) :
    ofContext hash (context.withNonce nonce.1 nonce.2) =
      label bound enough pool first pub fits outside context preread nonce := by
  apply fields_eq_label bound enough pool first pub fits outside context input single hash preread previous outputs nonce
  apply recorded_sequence enough run raw sameLog pool first pub fits outside answers factored hash consistent nonce.1
  have known := covered (sequenceBytes (context.withNonce nonce.1 nonce.2).tx)
    (by simp [ComponentDependencies.allInputs])
  simpa only [nonce_sequences context input single nonce] using known

/-- The fixed values in the label are obtained by the concrete four-query
physical preread program itself. Its exact32 output case remains present
in the actual query program and in the same raw history. -/
theorem recorded_fields_preread {bound : Nat} {Result : Type} (enough : 520 ≤ bound)
    (run : AllModeSelector.Run bound Result) (raw : QueryLog (byteSpec bound))
    (sameLog : run.result.1.2 = relabel (by omega : 32 ≤ bound) raw)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (fits : blockBound pool first pub ≤ bound)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
    (answers : AdaptiveBlocks.Answers Fields)
    (factored : run.flat = PrefixCounting.flat bound pool first pub fits outside answers)
    (context : Context) (input : Sighash.Input) (single : context.tx.inputs = [input])
    (components : FullChallengeProgram.ComponentFits bound context)
    (oracle : ByteOracleDomains.FullInput bound → Item)
    (consistent : ObservedContexts.Consistent (FullChallengeProgram.hash enough oracle)
      (ObservedCompletion.history (by omega : 32 ≤ bound) raw)) (nonce : SourceByteBounds.Nonce)
    (covered : ObservedContexts.CoversAll (ObservedCompletion.history (by omega : 32 ≤ bound) raw)
      (context.withNonce nonce.1 nonce.2)) :
    ofContext (FullChallengeProgram.hash enough oracle) (context.withNonce nonce.1 nonce.2) =
      label bound enough pool first pub fits outside context
        (evalWithAnswerFn (QueryImpl.ofFn oracle) (preread enough context components)) nonce := by
  rw [preread_eval]
  exact recorded_fields enough run raw sameLog pool first pub fits outside answers factored context input single
    (FullChallengeProgram.hash enough oracle) consistent _ rfl rfl nonce covered

end PQSBImprove.Security.SourceComponentLocality
