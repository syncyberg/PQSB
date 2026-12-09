/- Source-shaped byte boundaries and opcode accounting for script.py.
Payload bytes are skipped, including PUSHDATA length headers, before the
opcode counter is updated. The fixed generator uses only direct pushes;
its count is derived from the literal encoded script. Malformed scans
return none here; no equivalence of native exception text or CPython
execution is asserted. -/
module
public import PQSBImprove.Generator.Refinement
public import PQSBImprove.Segwit.Resources

@[expose] public section
namespace PQSBImprove.Generator.SourceScriptScan
open Selection Segwit

def little : Bytes → Nat
  | [] => 0
  | byte :: rest => byte.toNat + 256 * little rest

/-- The source advances over a header and its entire payload. The checked
PUSHDATA1 index and the truncating larger length slices agree on every
successful scan; all failed source scans are represented by none. -/
def next : Bytes → Option (UInt8 × Bytes)
  | [] => none
  | byte :: rest =>
      let width := if byte.toNat = 76 then 1 else if byte.toNat = 77 then 2 else if byte.toNat = 78 then 4 else 0
      let count := if 1 ≤ byte.toNat ∧ byte.toNat ≤ 75 then byte.toNat
        else if width = 0 then 0 else width + little (rest.take width)
      if count ≤ rest.length then some (byte, rest.drop count) else none

def scanFuel : Nat → Bytes → Option (List UInt8)
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, bytes@(_ :: _) => do
      let (byte, rest) ← next bytes
      let tail ← scanFuel fuel rest
      pure (byte :: tail)

def scan (bytes : Bytes) : Option (List UInt8) := scanFuel bytes.length bytes

/-- Exact source count_ops state, including the previous small integer
used by CHECKMULTISIG and CHECKMULTISIGVERIFY. -/
def countHeaders : Option Nat → List UInt8 → Nat
  | _, [] => 0
  | last, byte :: rest =>
      (if 96 < byte.toNat then 1 else 0) +
      (if byte = 174 ∨ byte = 175 then last.getD 20 else 0) +
      countHeaders (if 81 ≤ byte.toNat ∧ byte.toNat ≤ 96 then some (byte.toNat - 80) else none) rest

def countOps (bytes : Bytes) : Option Nat := (scan bytes).map (countHeaders none)

def header (instruction : Instruction) : UInt8 := (encodeInstruction instruction).headD 0

theorem next_data (bytes tail : Bytes) (small : bytes.length ≤ 75) :
    next (UInt8.ofNat bytes.length :: (bytes ++ tail)) = some (UInt8.ofNat bytes.length, tail) := by
  have bounded : bytes.length < 256 := by omega
  by_cases empty : bytes = []
  · subst bytes; simp [next]
  have positive : 1 ≤ bytes.length := by have := List.length_pos_iff.mpr empty; omega
  simp [next, UInt8.toNat_ofNat', Nat.mod_eq_of_lt bounded,
    positive, small]

theorem next_encoded (instruction : Instruction) (valid : Encodable instruction) (tail : Bytes) :
    next (encodeInstruction instruction ++ tail) = some (header instruction, tail) := by
  cases instruction with
  | data bytes => exact next_data bytes tail valid
  | separator | check => simp [encodeInstruction, header, next]
  | op op =>
      cases op with
      | push n =>
          change n < 256 at valid
          by_cases zero : n = 0
          · subst n; simp [header, encodeInstruction, encodeOp, encodeLiteral, next]
          by_cases short : n ≤ 16
          · have bounded : 80 + n < 256 := by omega
            simp [header, encodeInstruction, encodeOp, encodeLiteral, zero, short, next,
              UInt8.toNat_ofNat', Nat.mod_eq_of_lt bounded,
              show ¬ 80 + n ≤ 75 by omega,
              show 80 + n ≠ 76 by omega, show 80 + n ≠ 77 by omega, show 80 + n ≠ 78 by omega]
          · by_cases small : n < 128 <;>
              simp [header, encodeInstruction, encodeOp, encodeLiteral, zero, short, small, next]
      | hash mode => cases mode <;> simp [header, encodeInstruction, encodeOp, next]
      | _ => simp [header, encodeInstruction, encodeOp, next]

theorem scanFuel_step {bytes rest : Bytes} {byte : UInt8}
    (first : next bytes = some (byte, rest)) (fuel : Nat) :
    scanFuel (fuel + 1) bytes = (scanFuel fuel rest).map (byte :: ·) := by
  cases bytes with
  | nil => cases first
  | cons head tail => simp [scanFuel, first, Option.map_eq_bind]

theorem scanFuel_encoded (code : List Instruction) (valid : ∀ instruction ∈ code, Encodable instruction)
    (fuel : Nat) (tail : Bytes) :
    scanFuel (code.length + fuel) (encode code ++ tail) =
      (scanFuel fuel tail).map (fun rest => code.map header ++ rest) := by
  induction code with
  | nil => simp [encode]
  | cons instruction code ih =>
      have first := next_encoded instruction (valid _ (by simp)) (encode code ++ tail)
      have remaining : ∀ instruction ∈ code, Encodable instruction := fun instruction member =>
        valid instruction (by simp [member])
      simp only [List.length_cons, Nat.succ_add]
      change scanFuel (code.length + fuel + 1) ((encodeInstruction instruction ++ encode code) ++ tail) = _
      rw [List.append_assoc, scanFuel_step first, ih remaining]
      cases scanFuel fuel tail <;> simp

theorem scan_encoded (code : List Instruction) (valid : ∀ instruction ∈ code, Encodable instruction) :
    scan (encode code) = some (code.map header) := by
  have fuel : (encode code).length = code.length + ((encode code).length - code.length) := by
    have := Segwit.encoded_length code; omega
  unfold scan
  rw [fuel]
  simpa [scanFuel] using scanFuel_encoded code valid ((encode code).length - code.length) []

theorem header_not_multisig (instruction : Instruction) (valid : Encodable instruction) :
    header instruction ≠ 174 ∧ header instruction ≠ 175 := by
  cases instruction with
  | data bytes =>
      change bytes.length ≤ 75 at valid
      have bounded : bytes.length < 256 := by omega
      constructor <;> intro same <;> have numeric := congrArg UInt8.toNat same <;>
        simp only [header, encodeInstruction, List.headD_cons, UInt8.toNat_ofNat', Nat.mod_eq_of_lt bounded] at numeric <;> norm_num at numeric <;> omega
  | separator | check => decide
  | op op =>
      cases op with
      | push n =>
          simp only [header, encodeInstruction, encodeOp, encodeLiteral]
          split <;> (try split) <;> (try split) <;> simp only [List.headD_cons]
          all_goals try decide
          have bounded : 80 + n < 256 := by omega
          constructor <;> intro same <;> have numeric := congrArg UInt8.toNat same <;>
            simp only [UInt8.toNat_ofNat', Nat.mod_eq_of_lt bounded] at numeric <;> norm_num at numeric <;> omega
      | hash mode => cases mode <;> decide
      | _ => decide

theorem header_cost (instruction : Instruction) :
    (if 96 < (header instruction).toNat then 1 else 0) = Resources.encodedOpcodeCost instruction := by
  have nonempty : encodeInstruction instruction ≠ [] := by
    have length := Segwit.encoded_length [instruction]
    simp only [encode, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_singleton] at length
    intro empty
    rw [empty] at length
    contradiction
  unfold header Resources.encodedOpcodeCost
  cases encoded : encodeInstruction instruction with
  | nil => exact (nonempty encoded).elim
  | cons byte rest => rfl

theorem count_encoded (code : List Instruction) (valid : ∀ instruction ∈ code, Encodable instruction)
    (last : Option Nat) :
    countHeaders last (code.map header) = Resources.opcodeCount code := by
  induction code generalizing last with
  | nil => rfl
  | cons instruction code ih =>
      have noMulti := header_not_multisig instruction (valid _ (by simp))
      simp only [List.map_cons, countHeaders, noMulti.1, noMulti.2, or_self, ↓reduceIte, Nat.add_zero]
      rw [header_cost, Resources.encodedOpcodeCost_eq instruction (valid _ (by simp)),
        ih (fun item member => valid _ (by simp [member]))]
      rfl

theorem countOps_encoded (code : List Instruction) (valid : ∀ instruction ∈ code, Encodable instruction) :
    countOps (encode code) = some (Resources.opcodeCount code) := by
  rw [countOps, scan_encoded code valid, Option.map_some, count_encoded code valid]

theorem countOps_full (pool : Bytecode.CommitmentPool) {first : Nat}
    (supported : first ∈ [55, 56, 57, 58]) (pub : Bytes) (small : pub.length ≤ 75) :
    countOps (fullBytes pool first pub) = some 201 := by
  rw [fullBytes, countOps_encoded _ (program_encodable _ (Bytecode.poolBytes_digest pool)
    _ (limits_small supported) pub small), Resources.program_cost]

end PQSBImprove.Generator.SourceScriptScan
