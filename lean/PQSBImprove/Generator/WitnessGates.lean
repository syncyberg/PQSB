/- Forward execution of the actual ECDSA gate bytecode. Each gate's four
individual byte-verifier facts and exact short-signature length imply its
stack transition; the recursive theorem consumes precisely the eight frames.
Successful ordinary signing then finishes the tail. No tail/run/acceptance
premise replaces these transitions. Source candidate-to-gate and selection
execution remain separate obligations. -/
import PQSBImprove.Generator.OrdinaryWitness

namespace PQSBImprove.Generator.WitnessGates
open Selection Encoding Segwit

/-- The duplicated pre-separator checks restore the entire input stack. -/
theorem first_gate (crypto : Crypto) (before after : Bytes) (limit : Nat)
    (frame : Frame) (rest : Stack) (checks : GateChecks crypto before after limit frame) :
    Bytecode.run (crypto.atContext before) ((firstGateCode limit).map Bytecode.liftOp)
      (frame.stack ++ rest) = some (frame.stack ++ rest) := by
  rcases checks with ⟨opening, size, short, _, _⟩
  have three : (ScriptNum.encode 3).length ≤ 4 := by decide +kernel
  simp [firstGateCode, Bytecode.liftOp, Bytecode.run, Bytecode.execInstruction,
    Bytecode.execOp, Crypto.atContext, Frame.stack, opening, short, size,
    ScriptNum.decode_encode, three]

/-- The post-separator checks consume exactly one frame. -/
theorem post_checks (crypto : Crypto) (before after : Bytes) (limit : Nat)
    (frame : Frame) (rest : Stack) (checks : GateChecks crypto before after limit frame) :
    run crypto [.separator after, .base (.op .check), .base (.op .check)]
      ⟨frame.stack ++ rest, before⟩ = some ⟨rest, after⟩ := by
  rcases checks with ⟨_, _, _, opening, short⟩
  simp [run, exec, Bytecode.execInstruction, Bytecode.execOp,
    Crypto.atContext, Frame.stack, opening, short]

theorem gate (crypto : Crypto) (before after : Bytes) (limit : Nat)
    (frame : Frame) (rest : Stack) (checks : GateChecks crypto before after limit frame) :
    run crypto (gateTokens limit after) ⟨frame.stack ++ rest, before⟩ = some ⟨rest, after⟩ := by
  rw [gateTokens, run_append, run_base, first_gate crypto before after limit frame rest checks]
  exact post_checks crypto before after limit frame rest checks

/-- Every listed frame is consumed with the same chronological separator
contexts. No extra item can disappear through this forward execution. -/
theorem gates {crypto : Crypto} {tail before : Bytes} {lengths : List Nat} {frames : List Frame}
    (checks : GatesChecks crypto tail lengths before frames) (rest : Stack) :
    run crypto (decorate (gatesCode lengths) tail)
      ⟨frames.flatMap Frame.stack ++ rest, before⟩ =
      some ⟨rest, finalContext lengths before tail⟩ := by
  induction checks with
  | nil before => rfl
  | @cons limit lengths before frame frames head tailChecks ih =>
    have code : decorate (gatesCode (limit :: lengths)) tail =
        gateTokens limit (afterContext lengths tail) ++ decorate (gatesCode lengths) tail := by
      simp only [gatesCode, List.flatMap_cons, decorate_append, decorate_gate, afterContext]
    rw [code, List.flatMap_cons, List.append_assoc, run_append,
      gate crypto before _ limit frame _ head]
    exact ih

theorem tail {crypto : Crypto} {before pub : Bytes} {lengths : List Nat} {frames : List Frame}
    (checks : GatesChecks crypto (encode (finalCode pub)) lengths before frames)
    (ordinary : Bytes)
    (verified : crypto.verify (finalContext lengths before (encode (finalCode pub))) ordinary pub = true) :
    run crypto (decorate (tailCode lengths pub) [])
      ⟨frames.flatMap Frame.stack ++ [ordinary], before⟩ =
      some ⟨[[1]], finalContext lengths before (encode (finalCode pub))⟩ := by
  rw [tailCode, decorate_append, List.append_nil, run_append, gates checks [ordinary]]
  exact OrdinaryWitness.run_final crypto ordinary pub _ verified

/-- The exact fixed eight-gate tail is completed by the source's successful
ordinary signature on its ninth BIP143 message. -/
theorem signed_tail (hash160 : Bool → Bytes → Fin 20 → UInt8)
    (hash : Sighash.Hash256) (context : Sighash.Context)
    (pool : Bytecode.CommitmentPool) (first : Nat)
    (frames : Fin 8 → Frame) {fuel secret : Nat} {ordinary pub : Bytes}
    (range : 0 < secret ∧ secret < scalarOrder)
    (signed : OrdinarySignature.signTransaction hash context
      (Sighash.actualGateContext pool first pub 8) fuel secret 1 = some (ordinary, pub))
    (checks : GatesChecks (Curve.environment hash160 hash context).backend.crypto
      (encode (finalCode pub)) (limits first) (fullBytes pool first pub) (List.ofFn frames)) :
    run (Curve.environment hash160 hash context).backend.crypto
      (decorate (tailCode (limits first) pub) [])
      ⟨(List.ofFn frames).flatMap Frame.stack ++ [ordinary], fullBytes pool first pub⟩ =
      some ⟨[[1]], OrdinaryWitness.scriptCode pub⟩ := by
  have verified := OrdinarySignature.transaction_verified hash160 hash context
    (Sighash.actualGateContext pool first pub 8) range signed
  rw [OrdinaryWitness.last_context] at verified
  have finalVerified : (Curve.environment hash160 hash context).backend.crypto.verify
      (finalContext (limits first) (fullBytes pool first pub) (encode (finalCode pub))) ordinary pub = true := by
    rw [OrdinaryWitness.final_context]
    exact verified
  simpa only [OrdinaryWitness.final_context] using tail checks ordinary finalVerified

/-- Indexed local checks assemble the actual chronological eight-gate
predicate without an execution premise or a freely chosen context list. -/
theorem eight_checks (crypto : Crypto) (pool : Bytecode.CommitmentPool) (first : Nat)
    (pub : Bytes) (frames : Fin 8 → Frame)
    (checks : ∀ index : Fin 8, GateChecks crypto
      (Sighash.actualGateContext pool first pub index.castSucc)
      (Sighash.actualGateContext pool first pub index.succ)
      (gateLimit first index) (frames index)) :
    GatesChecks crypto (encode (finalCode pub)) (limits first)
      (fullBytes pool first pub) (List.ofFn frames) :=
  .cons (checks 0) (.cons (checks 1) (.cons (checks 2) (.cons (checks 3)
    (.cons (checks 4) (.cons (checks 5) (.cons (checks 6) (.cons (checks 7) (.nil _))))))))

theorem signed_eight (hash160 : Bool → Bytes → Fin 20 → UInt8)
    (hash : Sighash.Hash256) (context : Sighash.Context)
    (pool : Bytecode.CommitmentPool) (first : Nat)
    (frames : Fin 8 → Frame) {fuel secret : Nat} {ordinary pub : Bytes}
    (range : 0 < secret ∧ secret < scalarOrder)
    (signed : OrdinarySignature.signTransaction hash context
      (Sighash.actualGateContext pool first pub 8) fuel secret 1 = some (ordinary, pub))
    (checks : ∀ index : Fin 8, GateChecks (Curve.environment hash160 hash context).backend.crypto
      (Sighash.actualGateContext pool first pub index.castSucc)
      (Sighash.actualGateContext pool first pub index.succ)
      (gateLimit first index) (frames index)) :
    run (Curve.environment hash160 hash context).backend.crypto
      (decorate (tailCode (limits first) pub) [])
      ⟨(List.ofFn frames).flatMap Frame.stack ++ [ordinary], fullBytes pool first pub⟩ =
      some ⟨[[1]], OrdinaryWitness.scriptCode pub⟩ :=
  signed_tail hash160 hash context pool first frames range signed (eight_checks _ pool first pub frames checks)

end PQSBImprove.Generator.WitnessGates
