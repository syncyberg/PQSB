/- Interpreter congruence requires agreement only on reachable bounded stack
items and separator contexts. This closes the gap between a finite-domain
query program and the unrestricted reference interpreter without evaluating
out-of-domain hash calls for free. -/
import PQSBImprove.Segwit.Resources

namespace PQSBImprove.Security.BoundedScript
open Selection Segwit Resources

/-- The only instruction that replaces the signature context is a separator. -/
def ContextValid (allowed : Bytes → Prop) : Token → Prop
  | .separator suffix => allowed suffix
  | _ => True

section Agreement
variable (left right : Crypto) (allowed : Bytes → Prop)
    (hashSame : ∀ mode input, input.length ≤ 520 → left.hash mode input = right.hash mode input)
    (verifySame : ∀ context, allowed context → ∀ signature pub,
      left.verify context signature pub = right.verify context signature pub)

include hashSame verifySame in
theorem execOp_eq (context : Bytes) (contextValid : allowed context)
    (op : Op) (stack : Stack) (bounded : ItemsBounded stack) :
    Bytecode.execOp (left.atContext context) op stack =
      Bytecode.execOp (right.atContext context) op stack := by
  cases op with
  | hash mode =>
    cases stack with
    | nil => rfl
    | cons input rest =>
      simp only [Bytecode.execOp, Crypto.atContext,
        hashSame mode input (bounded input (by simp))]
  | check =>
    cases stack with
    | nil => rfl
    | cons pub rest =>
      cases rest with
      | nil => rfl
      | cons signature tail =>
        exact congrArg (fun checked : Bool => if checked then some tail else none)
          (verifySame context contextValid signature pub)
  | _ =>
    cases stack with
    | nil => rfl
    | cons first rest =>
      cases rest with
      | nil => rfl
      | cons second tail => cases tail <;> rfl

include hashSame verifySame in
theorem exec_eq (token : Token) (state : State)
    (contextValid : allowed state.context) (bounded : ItemsBounded state.stack) :
    exec left token state = exec right token state := by
  rcases state with ⟨stack, context⟩
  cases token with
  | separator suffix => rfl
  | base instruction =>
    cases instruction with
    | push bytes => rfl
    | op op =>
      simp only [exec, Bytecode.execInstruction,
        execOp_eq left right allowed hashSame verifySame context contextValid op stack bounded]
  | check =>
    cases stack with
    | nil => rfl
    | cons pub rest =>
      cases rest with
      | nil => rfl
      | cons signature tail =>
        simp only [exec, verifySame context contextValid]

/-- Successful execution preserves the permitted signature-context family. -/
theorem exec_context (crypto : Crypto) {token : Token} (valid : ContextValid allowed token)
    {input output : State} (contextValid : allowed input.context)
    (accepted : exec crypto token input = some output) : allowed output.context := by
  rcases input with ⟨stack, context⟩
  cases token with
  | separator suffix =>
    simp only [exec, Option.some.injEq] at accepted
    subst output
    exact valid
  | base instruction =>
    cases step : Bytecode.execInstruction (crypto.atContext context) instruction stack with
    | none => simp [exec, step] at accepted
    | some next =>
      have eq : output = ⟨next, context⟩ := by simpa [exec, step] using accepted.symm
      subst output
      exact contextValid
  | check =>
    cases stack with
    | nil => simp [exec] at accepted
    | cons pub rest =>
      cases rest with
      | nil => simp [exec] at accepted
      | cons signature tail =>
        simp only [exec, Option.some.injEq] at accepted
        subst output
        exact contextValid

include hashSame verifySame in
/-- Equality includes rejection and the complete returned state. Only the
reference hash output bound is used to propagate the stack invariant. -/
theorem run_eq (hashBound : ∀ mode input, (left.hash mode input).length ≤ 520)
    (code : List Token) (literals : ∀ token ∈ code, LiteralBounded token)
    (contexts : ∀ token ∈ code, ContextValid allowed token)
    (state : State) (contextValid : allowed state.context) (bounded : ItemsBounded state.stack) :
    run left code state = run right code state := by
  induction code generalizing state with
  | nil => rfl
  | cons token rest ih =>
    have same := exec_eq left right allowed hashSame verifySame token state contextValid bounded
    cases step : exec left token state with
    | none => simp only [run, ← same, step, Option.bind_none]
    | some next =>
      have nextBound := (exec_resources left hashBound (literals token (by simp)) bounded step).1
      have nextContext := exec_context allowed left (contexts token (by simp)) contextValid step
      simpa only [run, ← same, step, Option.bind_some] using
        ih (fun t h => literals t (by simp [h])) (fun t h => contexts t (by simp [h]))
          next nextContext nextBound

end Agreement

/-- Every separator emitted by the encoder contains a suffix no longer than
the encoded program followed by its supplied tail. -/
theorem decorate_context_length (code : List Instruction) (tail : Bytes) :
    ∀ token ∈ decorate code tail,
      ContextValid (fun suffix => suffix.length ≤ (encode code ++ tail).length) token := by
  induction code with
  | nil => simp [decorate]
  | cons instruction rest ih =>
    intro token member
    simp only [decorate, List.mem_cons] at member
    rcases member with rfl | member
    · cases instruction with
      | separator =>
        change (encode rest ++ tail).length ≤ (encodeInstruction .separator ++ encode rest ++ tail).length
        simp
      | op op => cases op <;> trivial
      | data bytes | check => trivial
    · have smaller := ih token member
      cases token with
      | base _ | check => trivial
      | separator suffix =>
        change suffix.length ≤ (encode rest ++ tail).length at smaller
        change suffix.length ≤ (encodeInstruction instruction ++ encode rest ++ tail).length
        simp only [List.length_append] at *
        omega

/-- Reusable byte-level congruence for any encodable program. -/
theorem execute_encoded_eq (left right : Crypto)
    (hashBound : ∀ mode input, (left.hash mode input).length ≤ 520)
    (hashSame : ∀ mode input, input.length ≤ 520 → left.hash mode input = right.hash mode input)
    (code : List Instruction) (encodable : ∀ instruction ∈ code, Encodable instruction)
    (verifySame : ∀ context, context.length ≤ (encode code).length → ∀ signature pub,
      left.verify context signature pub = right.verify context signature pub)
    (witness : Stack) (bounded : ItemsBounded witness) :
    execute left (encode code) witness = execute right (encode code) witness := by
  rw [execute_eq_run left witness (decode_encoded code encodable),
    execute_eq_run right witness (decode_encoded code encodable)]
  exact run_eq left right (fun context => context.length ≤ (encode code).length)
    hashSame verifySame hashBound (decorate code []) (decorate_literals code [] encodable)
    (by simpa only [List.append_nil] using decorate_context_length code [])
    ⟨witness, encode code⟩ (by rfl) bounded

end PQSBImprove.Security.BoundedScript
