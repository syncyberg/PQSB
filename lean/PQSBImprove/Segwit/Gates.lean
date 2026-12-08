/- All four signature checks, exact stack consumption, and repeated ECDSA gates. -/
module
public import PQSBImprove.Segwit.Encoding

@[expose] public section
namespace PQSBImprove.Segwit
open Selection

structure Frame where
  b : Bytes
  opening : Bytes
  a : Bytes
  short : Bytes
  deriving DecidableEq, Repr

def Frame.stack (frame : Frame) : Stack := [frame.b, frame.opening, frame.a, frame.short]

/-- These are the four actual verifier calls, not yet ECV facts. -/
structure GateChecks (crypto : Crypto) (before after : Bytes) (limit : Nat) (frame : Frame) : Prop where
  opening_before : crypto.verify before frame.opening frame.a = true
  short_size : frame.short.length = limit
  short_before : crypto.verify before frame.short frame.b = true
  opening_after : crypto.verify after frame.opening frame.b = true
  short_after : crypto.verify after frame.short frame.a = true

def gateCode (limit : Nat) : List Instruction :=
  (firstGateCode limit).map Instruction.op ++ [.separator, .op .check, .op .check]

def gatesCode (limits : List Nat) : List Instruction := limits.flatMap gateCode

def afterContext (remaining : List Nat) (tail : Bytes) : Bytes :=
  [0xad, 0xad] ++ (encode (gatesCode remaining) ++ tail)

def finalContext : List Nat → Bytes → Bytes → Bytes
  | [], before, _ => before
  | _ :: remaining, _, tail => finalContext remaining (afterContext remaining tail) tail

def gateTokens (limit : Nat) (after : Bytes) : List Token :=
  ((firstGateCode limit).map Bytecode.liftOp).map Token.base ++
    [.separator after, .base (.op .check), .base (.op .check)]

theorem decorate_gate (limit : Nat) (tail : Bytes) :
    decorate (gateCode limit) tail = gateTokens limit ([0xad, 0xad] ++ tail) := by
  simp [gateCode, decorate_append, decorate_ops, decorate, decorateOne, encode,
    encodeInstruction, encodeOp, gateTokens, Bytecode.liftOp]

theorem run_append_success (crypto : Crypto) {first rest : List Token} {input output : State}
    (accepted : run crypto (first ++ rest) input = some output) :
    ∃ middle, run crypto first input = some middle ∧ run crypto rest middle = some output := by
  rw [run_append] at accepted
  cases head : run crypto first input with
  | none => simp [head] at accepted
  | some middle => exact ⟨middle, rfl, by simpa [head] using accepted⟩

theorem run_ops_success (crypto : Crypto) {ops : List Op} {input : Stack} {before : Bytes} {output : State}
    (accepted : run crypto ((ops.map Bytecode.liftOp).map Token.base) ⟨input, before⟩ = some output) :
    ∃ stack, Bytecode.run (crypto.atContext before) (ops.map Bytecode.liftOp) input = some stack ∧
      output = ⟨stack, before⟩ := by
  rw [run_base] at accepted
  cases head : Bytecode.run (crypto.atContext before) (ops.map Bytecode.liftOp) input with
  | none => simp [head] at accepted
  | some stack => exact ⟨stack, rfl, by simpa [head] using accepted.symm⟩

theorem run_post_checks (crypto : Crypto) (frame : Frame) (rest : Stack) (before after : Bytes)
    {output : State}
    (accepted : run crypto [.separator after, .base (.op .check), .base (.op .check)]
      ⟨frame.stack ++ rest, before⟩ = some output) :
    crypto.verify after frame.opening frame.b = true ∧
      crypto.verify after frame.short frame.a = true ∧ output = ⟨rest, after⟩ := by
  by_cases first : crypto.verify after frame.opening frame.b = true
  · by_cases second : crypto.verify after frame.short frame.a = true
    · have outputEq : output = ⟨rest, after⟩ := by
        simpa [run, exec, Frame.stack, Bytecode.execInstruction, Bytecode.execOp,
          Crypto.atContext, first, second] using accepted.symm
      exact ⟨first, second, outputEq⟩
    · simp [run, exec, Frame.stack, Bytecode.execInstruction, Bytecode.execOp,
        Crypto.atContext, first, second] at accepted
  · simp [run, exec, Frame.stack, Bytecode.execInstruction, Bytecode.execOp,
      Crypto.atContext, first] at accepted

theorem run_gate_sound (crypto : Crypto)
    (keyLength : ∀ context signature pub, crypto.verify context signature pub = true → KeyLength pub)
    {limit : Nat} {input : Stack} {before after : Bytes} {output : State}
    (accepted : run crypto (gateTokens limit after) ⟨input, before⟩ = some output) :
    ∃ frame, input = frame.stack ++ output.stack ∧ output.context = after ∧
      GateChecks crypto before after limit frame := by
  obtain ⟨middle, first, second⟩ := run_append_success crypto (by exact accepted)
  obtain ⟨stack, front, rfl⟩ := run_ops_success crypto first
  have semantics := Bytecode.run_lift_sound (crypto.atContext before) (keyLength before)
    (ops := firstGateCode limit) (input := input) (output := stack) front
  cases semantics.firstGate with
  | checked b opening a short rest openingOk size shortOk =>
    have post := run_post_checks crypto ⟨b, opening, a, short⟩ rest before after second
    obtain ⟨third, fourth, rfl⟩ := post
    exact ⟨⟨b, opening, a, short⟩, rfl, rfl, ⟨openingOk, size, shortOk, third, fourth⟩⟩

inductive GatesChecks (crypto : Crypto) (tail : Bytes) : List Nat → Bytes → List Frame → Prop
  | nil (before : Bytes) : GatesChecks crypto tail [] before []
  | cons {limit : Nat} {limits : List Nat} {before : Bytes} {frame : Frame} {frames : List Frame}
      (head : GateChecks crypto before (afterContext limits tail) limit frame)
      (rest : GatesChecks crypto tail limits (afterContext limits tail) frames) :
      GatesChecks crypto tail (limit :: limits) before (frame :: frames)

theorem GatesChecks.length {crypto : Crypto} {tail before : Bytes} {limits : List Nat} {frames : List Frame}
    (checked : GatesChecks crypto tail limits before frames) : frames.length = limits.length := by
  induction checked <;> simp_all

theorem run_gates_sound (crypto : Crypto)
    (keyLength : ∀ context signature pub, crypto.verify context signature pub = true → KeyLength pub)
    (limits : List Nat) (tail : Bytes) {input : Stack} {before : Bytes} {output : State}
    (accepted : run crypto (decorate (gatesCode limits) tail) ⟨input, before⟩ = some output) :
    ∃ frames, input = frames.flatMap Frame.stack ++ output.stack ∧
      GatesChecks crypto tail limits before frames ∧
      output.context = finalContext limits before tail := by
  induction limits generalizing input before with
  | nil =>
    have eq : output = ⟨input, before⟩ := by simpa [gatesCode, decorate, run] using accepted.symm
    subst output
    exact ⟨[], rfl, .nil before, rfl⟩
  | cons limit limits ih =>
    have code : decorate (gatesCode (limit :: limits)) tail =
        gateTokens limit (afterContext limits tail) ++ decorate (gatesCode limits) tail := by
      simp only [gatesCode, List.flatMap_cons, decorate_append, decorate_gate, afterContext]
    rw [code] at accepted
    obtain ⟨middle, first, remaining⟩ := run_append_success crypto accepted
    obtain ⟨frame, inputEq, contextEq, checks⟩ := run_gate_sound crypto keyLength first
    rcases middle with ⟨stack, context⟩
    simp only at contextEq
    subst context
    obtain ⟨frames, restEq, restChecks, finalEq⟩ := ih remaining
    refine ⟨frame :: frames, ?_, .cons checks restChecks, finalEq⟩
    rw [inputEq, restEq]
    simp [List.append_assoc]

/-- Successful execution of a nonempty gate sequence includes its first
two checks. They preserve the entry stack, which the selection proof needs. -/
theorem run_gates_front (crypto : Crypto)
    (keyLength : ∀ context signature pub, crypto.verify context signature pub = true → KeyLength pub)
    {limit : Nat} {limits : List Nat} {tail before : Bytes} {input : Stack} {output : State}
    (accepted : run crypto (decorate (gatesCode (limit :: limits)) tail) ⟨input, before⟩ = some output) :
    Bytecode.run (crypto.atContext before) ((firstGateCode limit).map Bytecode.liftOp) input = some input := by
  have code : decorate (gatesCode (limit :: limits)) tail =
      gateTokens limit (afterContext limits tail) ++ decorate (gatesCode limits) tail := by
    simp only [gatesCode, List.flatMap_cons, decorate_append, decorate_gate, afterContext]
  rw [code] at accepted
  obtain ⟨middle, first, _⟩ := run_append_success crypto accepted
  obtain ⟨frontOutput, front, _⟩ := run_append_success crypto (by exact first)
  obtain ⟨stack, execution, _⟩ := run_ops_success crypto front
  have semantics := Bytecode.run_lift_sound (crypto.atContext before) (keyLength before)
    (ops := firstGateCode limit) (input := input) (output := stack) execution
  have same : stack = input := by cases semantics.firstGate; rfl
  subst stack
  exact execution

end PQSBImprove.Segwit
