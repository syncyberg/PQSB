/- Executable straight-line Script with exact CODESEPARATOR suffix contexts.
Transaction digest construction and cryptographic verification remain parameters. -/
module
public import PQSBImprove.CommitmentLoading

@[expose] public section
namespace PQSBImprove.Segwit
open Selection

structure Crypto where
  hash : Bool → Bytes → Bytes
  /-- The first argument is the script suffix after the last executed separator,
  or the entire script before any separator. It is not a precomputed digest. -/
  verify : Bytes → Bytes → Bytes → Bool

def Crypto.atContext (crypto : Crypto) (context : Bytes) : Bytecode.Crypto :=
  ⟨crypto.hash, crypto.verify context⟩

structure State where
  stack : Stack
  context : Bytes
  deriving DecidableEq, Repr

inductive Token
  | base (instruction : Bytecode.Instruction)
  | separator (suffix : Bytes)
  | check
  deriving DecidableEq, Repr

/-- Separators are recognized only at instruction boundaries. A byte 0xab
inside pushed data is consumed by the existing direct-push parser. -/
def decodeOne : Bytes → Option (Token × Bytes)
  | [] => none
  | byte :: rest =>
      if byte = 0xab then some (.separator rest, rest)
      else if byte = 0xac then some (.check, rest)
      else (Bytecode.decodeOne (byte :: rest)).map fun (op, tail) => (.base op, tail)

def decodeFuel : Nat → Bytes → Option (List Token)
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, bytes@(_ :: _) => do
      let (instruction, rest) ← decodeOne bytes
      let instructions ← decodeFuel fuel rest
      pure (instruction :: instructions)

def decode (bytes : Bytes) : Option (List Token) := decodeFuel bytes.length bytes

def exec (crypto : Crypto) : Token → State → Option State
  | .base instruction, ⟨stack, context⟩ =>
      (Bytecode.execInstruction (crypto.atContext context) instruction stack).map
        fun output => ⟨output, context⟩
  | .separator suffix, state => some ⟨state.stack, suffix⟩
  | .check, ⟨pub :: signature :: rest, context⟩ =>
      some ⟨(if crypto.verify context signature pub then [1] else []) :: rest, context⟩
  | .check, _ => none

def run (crypto : Crypto) : List Token → State → Option State
  | [], state => some state
  | op :: ops, state => (exec crypto op state).bind (run crypto ops)

def execute (crypto : Crypto) (bytes : Bytes) (witness : Stack) : Option State :=
  (decode bytes).bind fun code => run crypto code ⟨witness, bytes⟩

/-- The generated script ends in CHECKSIG, whose success value is exactly [1].
This check also rejects any extra stack items. -/
def accepts (crypto : Crypto) (bytes : Bytes) (witness : Stack) : Bool :=
  match execute crypto bytes witness with
  | none => false
  | some state => decide (state.stack = [[1]])

theorem run_append (crypto : Crypto) (first rest : List Token) (state : State) :
    run crypto (first ++ rest) state = (run crypto first state).bind (run crypto rest) := by
  induction first generalizing state with
  | nil => rfl
  | cons op ops ih => simp [run, ih, Option.bind_assoc]

theorem run_base (crypto : Crypto) (code : List Bytecode.Instruction) (stack : Stack) (context : Bytes) :
    run crypto (code.map Token.base) ⟨stack, context⟩ =
      (Bytecode.run (crypto.atContext context) code stack).map fun output => ⟨output, context⟩ := by
  induction code generalizing stack with
  | nil => rfl
  | cons op ops ih =>
    cases step : Bytecode.execInstruction (crypto.atContext context) op stack <;>
      simp [run, exec, Bytecode.run, step, ih]

theorem execute_eq_run (crypto : Crypto) (witness : Stack) {bytes : Bytes} {code : List Token}
    (decoded : decode bytes = some code) :
    execute crypto bytes witness = run crypto code ⟨witness, bytes⟩ := by
  unfold execute
  rw [decoded]
  rfl

theorem accepts_iff (crypto : Crypto) (bytes : Bytes) (witness : Stack) :
    accepts crypto bytes witness = true ↔
      ∃ context, execute crypto bytes witness = some ⟨[[1]], context⟩ := by
  cases result : execute crypto bytes witness with
  | none => simp [accepts, result]
  | some state =>
    rcases state with ⟨stack, context⟩
    simp [accepts, result]

end PQSBImprove.Segwit
