/- Executable byte decoding and stack operations for the certified prefix.
Hashing and signature checks are explicit parameters, not claimed verified here. -/
module
public import PQSBImprove.ScriptNum
public import PQSBImprove.Selection.SourceCertificate

@[expose] public section
namespace PQSBImprove.Bytecode
open Selection

structure Crypto where
  hash : Bool → Bytes → Bytes
  verify : Bytes → Bytes → Bool

def signatureSemantics (crypto : Crypto)
    (keyLength : ∀ signature pub, crypto.verify signature pub = true → KeyLength pub) :
    SignatureSemantics :=
  ⟨fun signature pub => crypto.verify signature pub = true, keyLength _ _⟩

inductive Instruction
  | push (bytes : Bytes)
  | op (opcode : Op)
  deriving DecidableEq, Repr

def liftOp : Op → Instruction
  | .push n => .push (ScriptNum.encode n)
  | op => .op op

/-- Decode only the opcode subset used by the fixed prefix. Unsupported bytes
fail explicitly. Direct data pushes are checked for truncation. -/
def decodeOne : Bytes → Option (Instruction × Bytes)
  | [] => none
  | byte :: rest =>
      let n := byte.toNat
      if n = 0 then some (.push [], rest)
      else if n ≤ 75 then
        if n ≤ rest.length then some (.push (rest.take n), rest.drop n) else none
      else if 81 ≤ n ∧ n ≤ 96 then some (.push (ScriptNum.encode (n - 80)), rest)
      else
        let op := match n with
          | 0x7a => some Op.roll | 0x79 => some Op.pick
          | 0x6e => some Op.dup2 | 0x6f => some Op.dup3
          | 0x94 => some Op.sub | 0x90 => some Op.abs
          | 0xa9 => some (Op.hash true) | 0xa6 => some (Op.hash false)
          | 0x88 => some Op.equal | 0x78 => some Op.over
          | 0x82 => some Op.size | 0xad => some Op.check | 0x6d => some Op.drop2
          | _ => none
        op.map fun op => (.op op, rest)

def decodeFuel : Nat → Bytes → Option (List Instruction)
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, bytes@(_ :: _) => do
      let (instruction, rest) ← decodeOne bytes
      let instructions ← decodeFuel fuel rest
      pure (instruction :: instructions)

def decode (bytes : Bytes) : Option (List Instruction) := decodeFuel bytes.length bytes

def execOp (crypto : Crypto) : Op → Stack → Option Stack
  | .push n, s => some (ScriptNum.encode n :: s)
  | .roll, arg :: s =>
      if arg.length ≤ 4 ∧ 0 ≤ ScriptNum.decode arg then fixedRoll (ScriptNum.decode arg).toNat s else none
  | .pick, arg :: s =>
      if arg.length ≤ 4 ∧ 0 ≤ ScriptNum.decode arg then
        s[(ScriptNum.decode arg).toNat]?.map (fun x => x :: s) else none
  | .dup2, x :: y :: s => some (x :: y :: x :: y :: s)
  | .dup3, x :: y :: z :: s => some (x :: y :: z :: x :: y :: z :: s)
  | .sub, x :: y :: s =>
      if x.length ≤ 4 ∧ y.length ≤ 4 then some (ScriptNum.encode (ScriptNum.decode y - ScriptNum.decode x) :: s)
      else none
  | .abs, x :: s =>
      if x.length ≤ 4 then some (ScriptNum.encode (ScriptNum.decode x).natAbs :: s) else none
  | .hash mode, x :: s => some (crypto.hash mode x :: s)
  | .equal, x :: y :: s => if x = y then some s else none
  | .over, x :: y :: s => some (y :: x :: y :: s)
  | .size, x :: s => some (ScriptNum.encode x.length :: x :: s)
  | .check, pub :: signature :: s => if crypto.verify signature pub then some s else none
  | .drop2, _ :: _ :: s => some s
  | _, _ => none

def execInstruction (crypto : Crypto) : Instruction → Stack → Option Stack
  | .push bytes, s => some (bytes :: s)
  | .op op, s => execOp crypto op s

def run (crypto : Crypto) : List Instruction → Stack → Option Stack
  | [], s => some s
  | instruction :: rest, s => (execInstruction crypto instruction s).bind (run crypto rest)

def execute (crypto : Crypto) (bytes : Bytes) (stack : Stack) : Option Stack :=
  (decode bytes).bind fun instructions => run crypto instructions stack

theorem execute_eq_run (crypto : Crypto) (stack : Stack) {bytes : Bytes}
    {instructions : List Instruction} (decoded : decode bytes = some instructions) :
    execute crypto bytes stack = run crypto instructions stack := by
  unfold execute
  rw [decoded]
  rfl

theorem execInstruction_lift (crypto : Crypto) (op : Op) (s : Stack) :
    execInstruction crypto (liftOp op) s = execOp crypto op s := by
  cases op <;> rfl

end PQSBImprove.Bytecode
