/- Actual CHECKSIG/CHECKSIGVERIFY call provenance for the effectful Script
interpreter. Each call retains the current separator suffix, signature and
public-key bytes. The fixed gate list is connected to the actual successful
execution; semantic verification facts alone are not query receipts. -/
import PQSBImprove.Security.ScriptHashCalls
import PQSBImprove.Generator.WitnessGates

namespace PQSBImprove.Security.ScriptVerifyCalls
open OracleComp OracleSpec Selection Segwit Resources TypedHashChain

abbrev Call := Bytes × Bytes × Bytes

def atStep : Token → State → List Call
  | .base (.op .check), ⟨pub :: signature :: _, context⟩ => [(context, signature, pub)]
  | .check, ⟨pub :: signature :: _, context⟩ => [(context, signature, pub)]
  | _, _ => []

def calls (crypto : Segwit.Crypto) : List Token → State → List Call
  | [], _ => []
  | token :: rest, state => atStep token state ++
      match Segwit.exec crypto token state with
      | none => []
      | some next => calls crypto rest next

def scriptCalls (crypto : Segwit.Crypto) (script : Bytes) (witness : Stack) : List Call :=
  match Segwit.decode script with
  | none => []
  | some code => calls crypto code ⟨witness, script⟩

theorem calls_append (crypto : Segwit.Crypto) (first rest : List Token) (state : State) :
    calls crypto (first ++ rest) state = calls crypto first state ++
      match Segwit.run crypto first state with
      | none => []
      | some next => calls crypto rest next := by
  induction first generalizing state with
  | nil => simp [calls, Segwit.run]
  | cons token first ih =>
    cases step : Segwit.exec crypto token state with
    | none => simp [calls, Segwit.run, step]
    | some next =>
      simp only [List.cons_append, calls, step, Segwit.run, Option.bind_some, ih]
      cases Segwit.run crypto first next <;> simp [List.append_assoc]

def gateCalls (before after : Bytes) (frame : Frame) : List Call :=
  [(before, frame.opening, frame.a), (before, frame.short, frame.b),
   (after, frame.opening, frame.b), (after, frame.short, frame.a)]

theorem first_gate_calls (crypto : Segwit.Crypto) (before after : Bytes) (limit : Nat)
    (frame : Frame) (rest : Stack) (checks : GateChecks crypto before after limit frame) :
    calls crypto (((firstGateCode limit).map Bytecode.liftOp).map Token.base)
      ⟨frame.stack ++ rest, before⟩ = [(before, frame.opening, frame.a), (before, frame.short, frame.b)] := by
  rcases checks with ⟨opening, size, short, _, _⟩
  have three : (ScriptNum.encode 3).length ≤ 4 := by decide +kernel
  simp [calls, atStep, firstGateCode, Segwit.exec, Bytecode.liftOp,
    Bytecode.execInstruction, Bytecode.execOp, Crypto.atContext, Frame.stack,
    opening, short, size, ScriptNum.decode_encode, three]

theorem gate_calls (crypto : Segwit.Crypto) (before after : Bytes) (limit : Nat)
    (frame : Frame) (rest : Stack) (checks : GateChecks crypto before after limit frame) :
    calls crypto (gateTokens limit after) ⟨frame.stack ++ rest, before⟩ = gateCalls before after frame := by
  rw [gateTokens, calls_append, first_gate_calls crypto before after limit frame rest checks,
    run_base, Generator.WitnessGates.first_gate crypto before after limit frame rest checks]
  rcases checks with ⟨_, _, _, opening, short⟩
  simp [calls, atStep, gateCalls, Segwit.exec, Bytecode.execInstruction, Bytecode.execOp,
    Crypto.atContext, Frame.stack, opening, short]

def gatesCalls (tail : Bytes) : List Nat → Bytes → List Frame → List Call
  | [], _, _ => []
  | _ :: rest, before, frame :: frames =>
      gateCalls before (afterContext rest tail) frame ++ gatesCalls tail rest (afterContext rest tail) frames
  | _, _, [] => []

theorem gates_calls {crypto : Segwit.Crypto} {tail before : Bytes} {lengths : List Nat} {frames : List Frame}
    (checks : GatesChecks crypto tail lengths before frames) (rest : Stack) :
    calls crypto (decorate (gatesCode lengths) tail) ⟨frames.flatMap Frame.stack ++ rest, before⟩ =
      gatesCalls tail lengths before frames := by
  induction checks with
  | nil before => rfl
  | @cons limit lengths before frame frames head remaining ih =>
    have code : decorate (gatesCode (limit :: lengths)) tail =
        gateTokens limit (afterContext lengths tail) ++ decorate (gatesCode lengths) tail := by
      simp only [gatesCode, List.flatMap_cons, decorate_append, decorate_gate, afterContext]
    rw [code, List.flatMap_cons, List.append_assoc, calls_append, gate_calls crypto _ _ _ _ _ head,
      Generator.WitnessGates.gate crypto _ _ _ _ _ head]
    simpa only [gatesCalls] using congrArg (gateCalls before (afterContext lengths tail) frame ++ ·) ih

theorem tail_calls {crypto : Segwit.Crypto} {before pub : Bytes} {lengths : List Nat} {frames : List Frame}
    (checks : GatesChecks crypto (encode (finalCode pub)) lengths before frames)
    (ordinary : Bytes)
    (verified : crypto.verify (finalContext lengths before (encode (finalCode pub))) ordinary pub = true) :
    calls crypto (decorate (tailCode lengths pub) [])
      ⟨frames.flatMap Frame.stack ++ [ordinary], before⟩ =
      gatesCalls (encode (finalCode pub)) lengths before frames ++
        [(finalContext lengths before (encode (finalCode pub)), ordinary, pub)] := by
  rw [tailCode, decorate_append, List.append_nil, calls_append, gates_calls checks [ordinary],
    Generator.WitnessGates.gates checks [ordinary]]
  simp [decorate_final, calls, atStep, Segwit.exec, Bytecode.execInstruction, verified]

/-- The actual successful full execution supplies this exact ordered tail
call list. The returned frames come from that same stack, not a new witness. -/
theorem accepted_calls (crypto : Segwit.Crypto)
    (keyLength : ∀ context signature pub, crypto.verify context signature pub = true → KeyLength pub)
    (pool : Bytecode.CommitmentPool) {first : Nat} (supported : first ∈ [55, 56, 57, 58])
    (pub : Bytes) (pubFits : pub.length ≤ 75) (witness : Stack)
    (accepted : Segwit.accepts crypto (fullBytes pool first pub) witness = true) :
    ∃ before frames ordinary,
      before = frames.flatMap Frame.stack ++ [ordinary] ∧
      GatesChecks crypto (encode (finalCode pub)) (limits first) (fullBytes pool first pub) frames ∧
      crypto.verify (finalContext (limits first) (fullBytes pool first pub) (encode (finalCode pub))) ordinary pub = true ∧
      gatesCalls (encode (finalCode pub)) (limits first) (fullBytes pool first pub) frames ++
        [(finalContext (limits first) (fullBytes pool first pub) (encode (finalCode pub)), ordinary, pub)] ⊆
          scriptCalls crypto (fullBytes pool first pub) witness := by
  obtain ⟨context, success⟩ := (accepts_iff crypto _ _).mp accepted
  have decoded := decode_full pool supported pub pubFits
  have executed := (execute_eq_run crypto witness decoded).symm.trans success
  obtain ⟨before, selected, tailRun⟩ := run_program_parts crypto _ witness _ pub _ executed
  obtain ⟨frames, ordinary, stackEq, checks, verified, _⟩ := run_tail_sound crypto keyLength _ pub tailRun
  refine ⟨before, frames, ordinary, stackEq, checks, verified, ?_⟩
  have prefixRun : Segwit.run crypto
      (decorate (loadedOps (Bytecode.poolBytes pool) selectionOps) (encode (tailCode (limits first) pub)))
      ⟨witness, fullBytes pool first pub⟩ = some ⟨before, fullBytes pool first pub⟩ := by
    rw [run_loaded_ops, selected]
    rfl
  simp only [scriptCalls, decoded, program, decorate_append, List.append_nil, calls_append, prefixRun]
  rw [stackEq, tail_calls checks ordinary verified]
  exact List.subset_append_right _ _

section Coverage
variable {Query : Type} {spec : OracleSpec Query}

theorem step_coverage (crypto : EffectfulScript.Crypto spec) (answer : (query : Query) → spec query)
    (token : Token) (state : State) (context signature pub : Bytes)
    (present : (context, signature, pub) ∈ atStep token state) :
    tableQueryLog (crypto.verify context signature pub) answer ⊆
      tableQueryLog (EffectfulScript.exec crypto token state) answer := by
  rcases state with ⟨stack, current⟩
  cases token with
  | separator _ => simp only [atStep, List.not_mem_nil] at present
  | base instruction =>
    cases instruction with
    | push _ => simp only [atStep, List.not_mem_nil] at present
    | op op =>
      cases op <;> try { simp only [atStep, List.not_mem_nil] at present }
      cases stack with
      | nil => simp only [atStep, List.not_mem_nil] at present
      | cons actualPub rest => cases rest with
        | nil => simp only [atStep, List.not_mem_nil] at present
        | cons actualSignature rest =>
          have same := List.mem_singleton.mp present
          cases same
          simp only [EffectfulScript.exec, EffectfulScript.execInstruction, EffectfulScript.execOp, tableQueryLog, runLog_map]
          exact List.Subset.refl _
  | check =>
    cases stack with
    | nil => simp only [atStep, List.not_mem_nil] at present
    | cons actualPub rest => cases rest with
      | nil => simp only [atStep, List.not_mem_nil] at present
      | cons actualSignature rest =>
        have same := List.mem_singleton.mp present
        cases same
        simp only [EffectfulScript.exec, tableQueryLog, runLog_map]
        exact List.Subset.refl _

theorem run_coverage (crypto : EffectfulScript.Crypto spec) (answer : (query : Query) → spec query)
    (code : List Token) (state : State) (context signature pub : Bytes)
    (present : (context, signature, pub) ∈ calls (crypto.eval answer) code state) :
    tableQueryLog (crypto.verify context signature pub) answer ⊆ tableQueryLog (EffectfulScript.run crypto code state) answer := by
  induction code generalizing state with
  | nil => simp only [calls, List.not_mem_nil] at present
  | cons token rest ih =>
    simp only [EffectfulScript.run, tableQueryLog_bind, EffectfulScript.exec_eval]
    rcases List.mem_append.mp present with head | tail
    · intro entry member
      exact List.mem_append_left _ (step_coverage crypto answer token state context signature pub head member)
    · cases next : Segwit.exec (crypto.eval answer) token state with
      | none => simp only [next, List.not_mem_nil] at tail
      | some output =>
        intro entry member
        exact List.mem_append_right _ (ih output (by simpa only [next] using tail) member)

theorem script_coverage (crypto : EffectfulScript.Crypto spec) (answer : (query : Query) → spec query)
    (script : Bytes) (witness : Stack) (context signature pub : Bytes)
    (present : (context, signature, pub) ∈ scriptCalls (crypto.eval answer) script witness) :
    tableQueryLog (crypto.verify context signature pub) answer ⊆
      tableQueryLog (EffectfulScript.accepts crypto script witness) answer := by
  have logged : tableQueryLog (EffectfulScript.accepts crypto script witness) answer =
      tableQueryLog (EffectfulScript.execute crypto script witness) answer := by
    simp only [EffectfulScript.accepts, tableQueryLog, runLog_map]
  rw [logged]
  cases decoded : Segwit.decode script with
  | none => simp only [scriptCalls, decoded, List.not_mem_nil] at present
  | some code =>
    simpa only [EffectfulScript.execute, decoded] using
      run_coverage crypto answer code ⟨witness, script⟩ context signature pub
        (by simpa only [scriptCalls, decoded] using present)
end Coverage

/-- Reachable stack/context bounds preserve the call list as well as the
final value. No agreement on out-of-domain hash inputs is required. -/
theorem calls_bounded_eq (left right : Segwit.Crypto) (allowed : Bytes → Prop)
    (hashBound : ∀ mode input, (left.hash mode input).length ≤ 520)
    (hashSame : ∀ mode input, input.length ≤ 520 → left.hash mode input = right.hash mode input)
    (verifySame : ∀ context, allowed context → ∀ signature pub,
      left.verify context signature pub = right.verify context signature pub)
    (code : List Token) (literals : ∀ token ∈ code, LiteralBounded token)
    (contexts : ∀ token ∈ code, BoundedScript.ContextValid allowed token)
    (state : State) (contextValid : allowed state.context) (bounded : ItemsBounded state.stack) :
    calls left code state = calls right code state := by
  induction code generalizing state with
  | nil => rfl
  | cons token rest ih =>
    have same := BoundedScript.exec_eq left right allowed hashSame verifySame token state contextValid bounded
    cases step : Segwit.exec left token state with
    | none => simp only [calls, ← same, step]
    | some next =>
      have nextBound := (exec_resources left hashBound (literals token (by simp)) bounded step).1
      have nextContext := BoundedScript.exec_context allowed left (contexts token (by simp)) contextValid step
      simp only [calls, ← same, step]
      exact congrArg (atStep token state ++ ·)
        (ih (fun t h => literals t (by simp [h])) (fun t h => contexts t (by simp [h])) next nextContext nextBound)

theorem scriptCalls_bounded_eq (left right : Segwit.Crypto)
    (hashBound : ∀ mode input, (left.hash mode input).length ≤ 520)
    (hashSame : ∀ mode input, input.length ≤ 520 → left.hash mode input = right.hash mode input)
    (script : Bytes)
    (verifySame : ∀ context, context.length ≤ script.length → ∀ signature pub,
      left.verify context signature pub = right.verify context signature pub)
    (witness : Stack) (bounded : ItemsBounded witness) :
    scriptCalls left script witness = scriptCalls right script witness := by
  cases decoded : Segwit.decode script with
  | none => simp only [scriptCalls, decoded]
  | some code =>
    simp only [scriptCalls, decoded]
    obtain ⟨_, literals, contexts⟩ := DecodedScriptBounds.decoded decoded
    exact calls_bounded_eq left right (fun context => context.length ≤ script.length)
      hashBound hashSame verifySame code literals contexts ⟨witness, script⟩ le_rfl bounded

end PQSBImprove.Security.ScriptVerifyCalls
