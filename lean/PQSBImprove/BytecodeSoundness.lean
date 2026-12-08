/- Soundness of the executable prefix interpreter with an instantiated codec. -/
module
public import PQSBImprove.Bytecode

@[expose] public section
namespace PQSBImprove.Bytecode
open Selection

theorem execOp_sound (crypto : Crypto)
    (keyLength : ∀ signature pub, crypto.verify signature pub = true → KeyLength pub)
    {op : Op} {input output : Stack} (accepted : execOp crypto op input = some output) :
    Step ScriptNum.codec crypto.hash (signatureSemantics crypto keyLength) op input output := by
  cases op with
  | push n =>
    simp only [execOp, Option.some.injEq] at accepted
    subst output
    exact .push n input
  | roll =>
    rcases input with _ | ⟨arg, s⟩
    · simp [execOp] at accepted
    simp only [execOp] at accepted
    split at accepted
    · rename_i valid
      obtain ⟨x, rest, removed, rfl⟩ := fixedRoll_iff.mp accepted
      exact .roll valid.1 valid.2 removed
    · contradiction
  | pick =>
    rcases input with _ | ⟨arg, s⟩
    · simp [execOp] at accepted
    simp only [execOp] at accepted
    split at accepted
    · rename_i valid
      cases got : s[(ScriptNum.decode arg).toNat]? with
      | none => simp [got] at accepted
      | some x =>
        simp only [got, Option.map_some, Option.some.injEq] at accepted
        subst output
        exact .pick valid.1 valid.2 got
    · contradiction
  | dup2 =>
    rcases input with _ | ⟨x, input⟩
    · simp [execOp] at accepted
    rcases input with _ | ⟨y, s⟩
    · simp [execOp] at accepted
    simp only [execOp, Option.some.injEq] at accepted
    subst output
    exact .dup2 x y s
  | dup3 =>
    rcases input with _ | ⟨x, input⟩
    · simp [execOp] at accepted
    rcases input with _ | ⟨y, input⟩
    · simp [execOp] at accepted
    rcases input with _ | ⟨z, s⟩
    · simp [execOp] at accepted
    simp only [execOp, Option.some.injEq] at accepted
    subst output
    exact .dup3 x y z s
  | sub =>
    rcases input with _ | ⟨x, input⟩
    · simp [execOp] at accepted
    rcases input with _ | ⟨y, s⟩
    · simp [execOp] at accepted
    simp only [execOp] at accepted
    split at accepted
    · rename_i valid
      have eq := Option.some.inj accepted
      subst output
      exact .sub s valid.1 valid.2
    · contradiction
  | abs =>
    rcases input with _ | ⟨x, s⟩
    · simp [execOp] at accepted
    simp only [execOp] at accepted
    split at accepted
    · rename_i valid
      have eq := Option.some.inj accepted
      subst output
      exact .abs s valid
    · contradiction
  | hash mode =>
    rcases input with _ | ⟨x, s⟩
    · simp [execOp] at accepted
    simp only [execOp, Option.some.injEq] at accepted
    subst output
    exact .hash mode x s
  | equal =>
    rcases input with _ | ⟨x, input⟩
    · simp [execOp] at accepted
    rcases input with _ | ⟨y, s⟩
    · simp [execOp] at accepted
    simp only [execOp] at accepted
    split at accepted
    · rename_i equal
      subst y
      have eq := Option.some.inj accepted
      subst output
      exact .equal x s
    · contradiction
  | over =>
    rcases input with _ | ⟨x, input⟩
    · simp [execOp] at accepted
    rcases input with _ | ⟨y, s⟩
    · simp [execOp] at accepted
    simp only [execOp, Option.some.injEq] at accepted
    subst output
    exact .over x y s
  | size =>
    rcases input with _ | ⟨x, s⟩
    · simp [execOp] at accepted
    simp only [execOp, Option.some.injEq] at accepted
    subst output
    exact .size x s
  | check =>
    rcases input with _ | ⟨pub, input⟩
    · simp [execOp] at accepted
    rcases input with _ | ⟨signature, s⟩
    · simp [execOp] at accepted
    simp only [execOp] at accepted
    split at accepted
    · rename_i valid
      have eq := Option.some.inj accepted
      subst output
      exact .check s valid
    · contradiction
  | drop2 =>
    rcases input with _ | ⟨x, input⟩
    · simp [execOp] at accepted
    rcases input with _ | ⟨y, s⟩
    · simp [execOp] at accepted
    simp only [execOp, Option.some.injEq] at accepted
    subst output
    exact .drop2 x y s

theorem run_lift_sound (crypto : Crypto)
    (keyLength : ∀ signature pub, crypto.verify signature pub = true → KeyLength pub)
    {ops : List Op} {input output : Stack}
    (accepted : run crypto (ops.map liftOp) input = some output) :
    Eval ScriptNum.codec crypto.hash (signatureSemantics crypto keyLength) ops input output := by
  induction ops generalizing input with
  | nil =>
    simp only [List.map_nil, run, Option.some.injEq] at accepted
    subst output
    exact .nil input
  | cons op ops ih =>
    cases head : execOp crypto op input with
    | none => simp [run, execInstruction_lift, head] at accepted
    | some middle =>
      have tail : run crypto (ops.map liftOp) middle = some output := by
        simpa [run, execInstruction_lift, head] using accepted
      exact .cons (execOp_sound crypto keyLength head) (ih tail)

end PQSBImprove.Bytecode
