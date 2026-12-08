/- Gate sequence plus the ordinary signature and the exact final stack. -/
module
public import PQSBImprove.Segwit.Gates

@[expose] public section
namespace PQSBImprove.Segwit
open Selection

def finalCode (pub : Bytes) : List Instruction := [.data pub, .check]

def tailCode (limits : List Nat) (pub : Bytes) : List Instruction := gatesCode limits ++ finalCode pub

theorem decorate_final (pub tail : Bytes) :
    decorate (finalCode pub) tail = [.base (.push pub), .check] := by
  simp [finalCode, decorate, decorateOne]

theorem run_final_sound (crypto : Crypto) (pub : Bytes) {input : Stack} {before after : Bytes}
    (accepted : run crypto [.base (.push pub), .check] ⟨input, before⟩ = some ⟨[[1]], after⟩) :
    ∃ signature, input = [signature] ∧ crypto.verify before signature pub = true ∧ after = before := by
  cases input with
  | nil => simp [run, exec, Bytecode.execInstruction] at accepted
  | cons signature rest =>
    by_cases valid : crypto.verify before signature pub = true
    · have result : rest = [] ∧ before = after := by
        simpa [run, exec, Bytecode.execInstruction, valid, State.mk.injEq] using accepted
      exact ⟨signature, by rw [result.1], valid, result.2.symm⟩
    · simp [run, exec, Bytecode.execInstruction, valid, State.mk.injEq] at accepted

theorem run_tail_sound (crypto : Crypto)
    (keyLength : ∀ context signature pub, crypto.verify context signature pub = true → KeyLength pub)
    (limits : List Nat) (pub : Bytes) {input : Stack} {before after : Bytes}
    (accepted : run crypto (decorate (tailCode limits pub) []) ⟨input, before⟩ = some ⟨[[1]], after⟩) :
    ∃ frames signature, input = frames.flatMap Frame.stack ++ [signature] ∧
      GatesChecks crypto (encode (finalCode pub)) limits before frames ∧
      crypto.verify (finalContext limits before (encode (finalCode pub))) signature pub = true ∧
      after = finalContext limits before (encode (finalCode pub)) := by
  have code : decorate (tailCode limits pub) [] =
      decorate (gatesCode limits) (encode (finalCode pub)) ++ [.base (.push pub), .check] := by
    simp [tailCode, decorate_append, decorate_final]
  rw [code] at accepted
  obtain ⟨middle, gates, final⟩ := run_append_success crypto accepted
  rcases middle with ⟨stack, context⟩
  obtain ⟨signature, stackEq, signatureOk, contextEq⟩ := run_final_sound crypto pub final
  obtain ⟨frames, inputEq, checks, lastContext⟩ := run_gates_sound crypto keyLength limits _ gates
  simp only at inputEq lastContext
  rw [stackEq] at inputEq
  exact ⟨frames, signature, inputEq, checks, lastContext ▸ signatureOk, contextEq.trans lastContext⟩

theorem run_tail_front (crypto : Crypto)
    (keyLength : ∀ context signature pub, crypto.verify context signature pub = true → KeyLength pub)
    {limit : Nat} {limits : List Nat} {pub : Bytes} {input : Stack} {before : Bytes} {output : State}
    (accepted : run crypto (decorate (tailCode (limit :: limits) pub) []) ⟨input, before⟩ = some output) :
    Bytecode.run (crypto.atContext before) ((firstGateCode limit).map Bytecode.liftOp) input = some input := by
  have code : decorate (tailCode (limit :: limits) pub) [] =
      decorate (gatesCode (limit :: limits)) (encode (finalCode pub)) ++ [.base (.push pub), .check] := by
    simp [tailCode, decorate_append, decorate_final]
  rw [code] at accepted
  obtain ⟨middle, first, _⟩ := run_append_success crypto accepted
  exact run_gates_front crypto keyLength first

end PQSBImprove.Segwit
