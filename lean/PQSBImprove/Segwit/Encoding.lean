/- Composition of byte parsing, including separators' exact remaining suffixes. -/
module
public import PQSBImprove.Segwit.Interpreter

@[expose] public section
namespace PQSBImprove.Segwit
open Selection

inductive Instruction
  | op (opcode : Op)
  | data (bytes : Bytes)
  | separator
  | check
  deriving DecidableEq, Repr

def encodeInstruction : Instruction → Bytes
  | .op op => encodeOp op
  | .data bytes => UInt8.ofNat bytes.length :: bytes
  | .separator => [0xab]
  | .check => [0xac]

def encode (program : List Instruction) : Bytes := program.flatMap encodeInstruction

def Encodable : Instruction → Prop
  | .op op => Bytecode.Encodable op
  | .data bytes => bytes.length ≤ 75
  | _ => True

instance (op : Instruction) : Decidable (Encodable op) := by
  cases op <;> unfold Encodable <;> infer_instance

def decorateOne : Instruction → Bytes → Token
  | .op op, _ => .base (Bytecode.liftOp op)
  | .data bytes, _ => .base (.push bytes)
  | .separator, suffix => .separator suffix
  | .check, _ => .check

def decorate : List Instruction → Bytes → List Token
  | [], _ => []
  | op :: ops, tail => decorateOne op (encode ops ++ tail) :: decorate ops tail

theorem decodeOne_base {bytes rest : Bytes} {op : Bytecode.Instruction}
    (decoded : Bytecode.decodeOne bytes = some (op, rest)) :
    decodeOne bytes = some (.base op, rest) := by
  cases bytes with
  | nil => simp [Bytecode.decodeOne] at decoded
  | cons byte bytes =>
    by_cases separator : byte = 0xab
    · subst byte; simp [Bytecode.decodeOne] at decoded
    by_cases check : byte = 0xac
    · subst byte; simp [Bytecode.decodeOne] at decoded
    simp [decodeOne, separator, check, decoded]

theorem decodeOne_data (bytes tail : Bytes) (size : bytes.length ≤ 75) :
    Bytecode.decodeOne (UInt8.ofNat bytes.length :: (bytes ++ tail)) =
      some (.push bytes, tail) := by
  have bounded : bytes.length < 256 := by omega
  have take : (bytes ++ tail).take bytes.length = bytes := List.take_left
  have drop : (bytes ++ tail).drop bytes.length = tail := List.drop_left
  by_cases empty : bytes = []
  · subst bytes; simp [Bytecode.decodeOne]
  have positive : bytes.length ≠ 0 := by simpa using empty
  simp [Bytecode.decodeOne, UInt8.toNat_ofNat', Nat.mod_eq_of_lt bounded,
    positive, size, take, drop]

theorem decodeOne_encoded (op : Instruction) (valid : Encodable op) (tail : Bytes) :
    decodeOne (encodeInstruction op ++ tail) = some (decorateOne op tail, tail) := by
  cases op with
  | op op => exact decodeOne_base (Bytecode.decodeOne_encoded op valid tail)
  | data bytes => exact decodeOne_base (decodeOne_data bytes tail valid)
  | separator => simp [encodeInstruction, decodeOne, decorateOne]
  | check => simp [encodeInstruction, decodeOne, decorateOne]

theorem decodeFuel_step {bytes rest : Bytes} {op : Token}
    (first : decodeOne bytes = some (op, rest)) (fuel : Nat) :
    decodeFuel (fuel + 1) bytes = (decodeFuel fuel rest).map (op :: ·) := by
  cases bytes with
  | nil => simp [decodeOne] at first
  | cons byte bytes => simp [decodeFuel, first, Option.map_eq_bind]

theorem decodeFuel_encoded (program : List Instruction)
    (valid : ∀ op ∈ program, Encodable op) (fuel : Nat) (tail : Bytes) :
    decodeFuel (program.length + fuel) (encode program ++ tail) =
      (decodeFuel fuel tail).map (fun rest => decorate program tail ++ rest) := by
  induction program with
  | nil => simp [encode, decorate]
  | cons op ops ih =>
    have first := decodeOne_encoded op (valid op (by simp)) (encode ops ++ tail)
    have remaining : ∀ op ∈ ops, Encodable op := fun op h => valid op (by simp [h])
    simp only [List.length_cons, Nat.succ_add]
    change decodeFuel (ops.length + fuel + 1) ((encodeInstruction op ++ encode ops) ++ tail) = _
    rw [List.append_assoc, decodeFuel_step first, ih remaining]
    cases decodeFuel fuel tail <;> simp [decorate]

theorem encoded_length (program : List Instruction) : program.length ≤ (encode program).length := by
  induction program with
  | nil => simp [encode]
  | cons op ops ih =>
    have positive : 0 < (encodeInstruction op).length := by
      cases op with
      | op op =>
        have h := Bytecode.encoded_length [op]
        simpa [encodeInstruction, Nat.succ_le_iff] using h
      | data bytes => simp [encodeInstruction]
      | separator => simp [encodeInstruction]
      | check => simp [encodeInstruction]
    change (op :: ops).length ≤ (encodeInstruction op ++ encode ops).length
    simp only [List.length_cons, List.length_append]
    omega

theorem decode_encoded (program : List Instruction) (valid : ∀ op ∈ program, Encodable op) :
    decode (encode program) = some (decorate program []) := by
  have fuel : (encode program).length = program.length + ((encode program).length - program.length) := by
    have := encoded_length program
    omega
  unfold decode
  rw [fuel]
  simpa [decodeFuel] using decodeFuel_encoded program valid ((encode program).length - program.length) []

theorem encode_append (first rest : List Instruction) :
    encode (first ++ rest) = encode first ++ encode rest := by simp [encode]

theorem decorate_append (first rest : List Instruction) (tail : Bytes) :
    decorate (first ++ rest) tail = decorate first (encode rest ++ tail) ++ decorate rest tail := by
  induction first with
  | nil => rfl
  | cons op ops ih => simp [decorate, ih, encode_append, List.append_assoc]

theorem decorate_ops (ops : List Op) (tail : Bytes) :
    decorate (ops.map Instruction.op) tail = (ops.map Bytecode.liftOp).map Token.base := by
  induction ops with
  | nil => rfl
  | cons op ops ih => simp [decorate, decorateOne, ih]

theorem decorate_data (items : Stack) (tail : Bytes) :
    decorate (items.map Instruction.data) tail = (items.map Bytecode.Instruction.push).map Token.base := by
  induction items with
  | nil => rfl
  | cons item items ih => simp [decorate, decorateOne, ih]

end PQSBImprove.Segwit
