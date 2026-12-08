/- Complete generated-script structural soundness, with explicit crypto interfaces. -/
module
public import PQSBImprove.Segwit.Construction

@[expose] public section
namespace PQSBImprove.Segwit
open Selection

/-- An accepted complete spend yields the actual selection transcript and all
thirty-three verifier calls under their exact script suffixes. This theorem
does not identify those verifier calls with ECV, nor yet identify each frame's
opening hash with its position in the extracted pool-model transcript. -/
theorem full_script_sound (crypto : Crypto)
    (hashSize : ∀ mode bytes, Digest (crypto.hash mode bytes))
    (keyLength : ∀ context signature pub, crypto.verify context signature pub = true → KeyLength pub)
    (pool : Bytecode.CommitmentPool) {first : Nat} (supported : first ∈ [55, 56, 57, 58])
    (pub : Bytes) (pubSize : pub.length ≤ 75) (witness : Stack)
    (accepted : accepts crypto (fullBytes pool first pub) witness = true) :
    ∃ beforeGates frames signature w es ts rest selectedStack raws,
      frames.length = 8 ∧
      beforeGates = frames.flatMap Frame.stack ++ [signature] ∧
      GatesChecks crypto (encode (finalCode pub)) (limits first) (fullBytes pool first pub) frames ∧
      crypto.verify (finalContext (limits first) (fullBytes pool first pub) (encode (finalCode pub)))
        signature pub = true ∧
      Eval ScriptNum.codec crypto.hash
        (Bytecode.signatureSemantics (crypto.atContext (fullBytes pool first pub)) (keyLength _))
        (programCode selectionProgram) (Bytecode.poolBytes pool ++ witness) selectedStack ∧
      Execution ScriptNum.decode crypto.hash selectionProgram (Bytecode.poolBytes pool ++ witness)
        selectedStack raws (selectedOrder es ts) ∧
      FirstGate (Bytecode.signatureSemantics (crypto.atContext (fullBytes pool first pub)) (keyLength _))
        first (selectedStack.drop 102) beforeGates ∧
      PQSB.tagPoolRunDepth (Bytecode.poolBytes pool) w = some (es, ts, rest) := by
  obtain ⟨context, success⟩ := (accepts_iff crypto _ _).mp accepted
  have decoded := decode_full pool supported pub pubSize
  have executed := (execute_eq_run crypto witness decoded).symm.trans success
  obtain ⟨beforeGates, selectionRun, tailRun⟩ := run_program_parts crypto _ witness _ pub _ executed
  have frontRun := run_tail_front crypto keyLength tailRun
  have selection := Bytecode.run_lift_sound (crypto.atContext (fullBytes pool first pub)) (keyLength _)
    (ops := selectionOps) (input := Bytecode.poolBytes pool ++ witness) (output := beforeGates) selectionRun
  have front := Bytecode.run_lift_sound (crypto.atContext (fullBytes pool first pub)) (keyLength _)
    (ops := firstGateCode first) (input := beforeGates) (output := beforeGates) frontRun
  have prefixRun := eval_append selection front
  obtain ⟨w, es, ts, rest, selectedStack, raws, selectionTrace, executionTrace, gate, model⟩ :=
    checked_prefix_refines prefixRun (Bytecode.poolBytes_length pool) (Bytecode.poolBytes_digest pool) hashSize
  obtain ⟨frames, signature, stackEq, checks, signatureOk, _⟩ := run_tail_sound crypto keyLength _ pub tailRun
  have count : frames.length = 8 := by simpa [limits] using checks.length
  exact ⟨beforeGates, frames, signature, w, es, ts, rest, selectedStack, raws,
    count, stackEq, checks, signatureOk, selectionTrace, executionTrace, gate, model⟩

end PQSBImprove.Segwit
