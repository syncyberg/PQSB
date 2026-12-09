/- The actual accepted Script call list and the original witness share one
selection projection. Opening ALL provenance is stated on original bytes;
short-signature types remain the actual arbitrary parsed bytes. -/
import PQSBImprove.Security.WitnessSignatureReceipts

namespace PQSBImprove.Security.WitnessCallProjection
open Selection Segwit Encoding Transaction ECDSA ScriptVerifyCalls

theorem accepted (crypto : Segwit.Crypto)
    (hashSize : ∀ mode bytes, Digest (crypto.hash mode bytes))
    (keyLength : ∀ context signature pub, crypto.verify context signature pub = true → KeyLength pub)
    (pool : Bytecode.CommitmentPool) {first : Nat} (supported : first ∈ [55, 56, 57, 58])
    (pub : Bytes) (pubFits : pub.length ≤ 75) (witness : Stack)
    (success : Segwit.accepts crypto (fullBytes pool first pub) witness = true) :
    ∃ frames ordinary openings tags,
      frames.length = 8 ∧
      WitnessRun crypto.hash (selectionWitnessActions openings tags) witness
        (frames.flatMap Frame.stack ++ [ordinary]) ∧
      GatesChecks crypto (encode (finalCode pub)) (limits first) (fullBytes pool first pub) frames ∧
      gatesCalls (encode (finalCode pub)) (limits first) (fullBytes pool first pub) frames ⊆
        scriptCalls crypto (fullBytes pool first pub) witness := by
  obtain ⟨context, success⟩ := (accepts_iff crypto _ _).mp success
  have decoded := decode_full pool supported pub pubFits
  have executed := (execute_eq_run crypto witness decoded).symm.trans success
  obtain ⟨before, selected, tailRun⟩ := run_program_parts crypto _ witness _ pub _ executed
  have frontRun := run_tail_front crypto keyLength tailRun
  have selection := Bytecode.run_lift_sound (crypto.atContext (fullBytes pool first pub)) (keyLength _)
    (ops := selectionOps) (input := Bytecode.poolBytes pool ++ witness) (output := before) selected
  have front := Bytecode.run_lift_sound (crypto.atContext (fullBytes pool first pub)) (keyLength _)
    (ops := firstGateCode first) (input := before) (output := before) frontRun
  obtain ⟨_, openings, tags, _, _, _, _, execution, gate, _⟩ :=
    checked_prefix_refines (eval_append selection front) (Bytecode.poolBytes_length pool)
      (Bytecode.poolBytes_digest pool) hashSize
  have projection := accepted_witness_projection execution gate (Bytecode.poolBytes_length pool)
    (Bytecode.poolBytes_digest pool) hashSize
  obtain ⟨frames, ordinary, stackEq, checks, verified, _⟩ := run_tail_sound crypto keyLength _ pub tailRun
  refine ⟨frames, ordinary, openings, tags, by simpa [limits] using checks.length,
    stackEq ▸ projection, checks, ?_⟩
  have prefixRun : Segwit.run crypto
      (decorate (loadedOps (Bytecode.poolBytes pool) selectionOps) (encode (tailCode (limits first) pub)))
      ⟨witness, fullBytes pool first pub⟩ = some ⟨before, fullBytes pool first pub⟩ := by
    rw [run_loaded_ops, selected]
    rfl
  simp only [scriptCalls, decoded, program, decorate_append, List.append_nil, calls_append, prefixRun]
  rw [stackEq, tail_calls checks ordinary verified]
  intro call member
  exact List.mem_append_right _ (List.mem_append_left _ member)

/-- The numbered gate retains both actual verification facts and actual call
positions under the two corresponding separator suffixes. -/
theorem gate_at {crypto : Segwit.Crypto} {tail before : Bytes} {lengths : List Nat} {frames : List Frame}
    (checks : GatesChecks crypto tail lengths before frames)
    {index : Nat} {frame : Frame} (present : frames[index]? = some frame) :
    ∃ limit, lengths[index]? = some limit ∧
      GateChecks crypto (gateContextAt lengths before tail index)
        (gateContextAt lengths before tail (index + 1)) limit frame ∧
      gateCalls (gateContextAt lengths before tail index)
        (gateContextAt lengths before tail (index + 1)) frame ⊆ gatesCalls tail lengths before frames := by
  induction checks generalizing index with
  | nil => simp at present
  | @cons limit lengths before head frames headChecks remaining ih =>
    cases index with
    | zero =>
      have same := Option.some.inj present
      subst frame
      refine ⟨limit, rfl, by simpa [gateContextAt] using headChecks, ?_⟩
      simpa only [gateContextAt, Nat.zero_eq, ite_true, List.drop_succ_cons, List.drop_zero,
        Nat.zero_add, Nat.one_ne_zero, ite_false, gatesCalls] using
        List.subset_append_left (gateCalls before (afterContext lengths tail) head)
          (gatesCalls tail lengths (afterContext lengths tail) frames)
    | succ index =>
      obtain ⟨limit, atLimit, gate, called⟩ := ih (by simpa using present)
      refine ⟨limit, by simpa using atLimit, ?_, ?_⟩
      · cases index <;> simpa [gateContextAt] using gate
      · have included : gateCalls (gateContextAt lengths (afterContext lengths tail) tail index)
            (gateContextAt lengths (afterContext lengths tail) tail (index + 1)) frame ⊆
            gateCalls before (afterContext lengths tail) head ++ gatesCalls tail lengths (afterContext lengths tail) frames := by
          intro call member
          exact List.mem_append_right _ (called member)
        cases index <;> simpa [gateContextAt, gatesCalls] using included

/-- This predicate concerns the original opening slots, with successful
parsing retained. It is not asserted for arbitrary accepted witnesses. -/
def OpeningsAll (witness : Stack) : Prop :=
  ∀ index : Fin 8, ∀ bytes signature, witness[5 * index.val + 2]? = some bytes →
    parseSignature bytes = some signature → signature.hashType = 1

theorem openings_all_of_references (trace : WitnessTrace) (environment : Environment Curve.Point)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (witness : Stack)
    (valid : trace.Valid environment pool first pub witness)
    (references : Fin 113 → ReferenceOpening) (indices : Fin 8 → Fin 113)
    (origins : OpeningReferencesAt references trace.frames indices) : OpeningsAll witness := by
  intro index bytes signature read parsed
  obtain ⟨frame, atFrame, same⟩ := origins index
  obtain ⟨actual, atActual, original, _⟩ := valid.2.2.2.2.2.2.2.2.2.1 index
  have equalFrame : actual = frame := Option.some.inj (atActual.symm.trans atFrame)
  subst actual
  have equalBytes : bytes = frame.opening := Option.some.inj (read.symm.trans original)
  have signatureEq := ReferenceOpening.parsed_eq (equalBytes.trans same) parsed
  exact signatureEq ▸ (references (indices index)).sighashAll

theorem opening_type {crypto : Segwit.Crypto} {witness : Stack} {frames : List Frame}
    {ordinary : Bytes} {openings : Fin 8 → Bytes} {tags : Fin 3 → Bytes}
    (projection : WitnessRun crypto.hash (selectionWitnessActions openings tags) witness
      (frames.flatMap Frame.stack ++ [ordinary]))
    (all : OpeningsAll witness) (index : Fin 8) (frame : Frame) (signature : Signature)
    (present : frames[index.val]? = some frame) (parsed : parseSignature frame.opening = some signature) :
    signature.hashType = 1 := by
  have original := projection.reindex (4 * index.val + 1)
  rw [opening_survives] at original
  exact all index frame.opening signature (original.symm.trans (frame_opening_at present [ordinary])) parsed

theorem short_type {crypto : Segwit.Crypto} {witness : Stack} {frames : List Frame}
    {ordinary : Bytes} {openings : Fin 8 → Bytes} {tags : Fin 3 → Bytes}
    (projection : WitnessRun crypto.hash (selectionWitnessActions openings tags) witness
      (frames.flatMap Frame.stack ++ [ordinary]))
    (index : Fin 8) (frame : Frame) (signature : Signature)
    (present : frames[index.val]? = some frame) (parsed : parseSignature frame.short = some signature) :
    WitnessTypeExtraction.types witness index = signature.hashType := by
  have original := projection.reindex (4 * index.val + 3)
  rw [WitnessTypeExtraction.short_survives] at original
  have read := original.symm.trans (WitnessTypeExtraction.frame_short_at present [ordinary])
  simp only [WitnessTypeExtraction.types, read, Option.bind_some, parsed, Option.map_some, Option.getD_some]

end PQSBImprove.Security.WitnessCallProjection
