/- Test-only BIP143 runner. SHA256d values are supplied by an external oracle. -/
import PQSBImprove.Sighash.BIP143

open PQSBImprove.Selection PQSBImprove.Sighash

def hexBytes (input : String) : Except String Bytes := do
  let chars := input.toList.toArray
  if chars.size % 2 != 0 then throw "odd hex length"
  let digit (c : Char) : Except String Nat :=
    if '0' ≤ c ∧ c ≤ '9' then pure (c.toNat - '0'.toNat)
    else if 'a' ≤ c ∧ c ≤ 'f' then pure (c.toNat - 'a'.toNat + 10)
    else throw "invalid hex"
  let mut result := []
  for i in [:chars.size / 2] do
    let hi ← digit chars[2 * i]!
    let lo ← digit chars[2 * i + 1]!
    result := UInt8.ofNat (16 * hi + lo) :: result
  return result.reverse

def bytesHex (bytes : Bytes) : String :=
  String.ofList (bytes.flatMap fun b =>
    let digits := "0123456789abcdef".toList.toArray
    [digits[b.toNat / 16]!, digits[b.toNat % 16]!])

def number (input : String) (width : Nat) : Except String Nat := do
  let some n := input.toNat? | throw "invalid integer"
  if n < 2 ^ width then return n else throw "integer out of range"

def digest32 (input : String) : Except String (Fin 32 → UInt8) := do
  let bytes ← hexBytes input
  if bytes.length != 32 then throw "expected 32-byte digest"
  return fun i => bytes[i.val]!

def readInputs (input : String) : Except String (List Input) := do
  if input = "-" then return []
  (input.splitOn ";").mapM fun item => do
    match item.splitOn ":" with
    | [txid, index, sequence] =>
      return ⟨⟨← digest32 txid, UInt32.ofNat (← number index 32)⟩,
        UInt32.ofNat (← number sequence 32)⟩
    | _ => throw "invalid input"

def readOutputs (input : String) : Except String (List Output) := do
  if input = "-" then return []
  (input.splitOn ";").mapM fun item => do
    match item.splitOn ":" with
    | [value, script] => return ⟨UInt64.ofNat (← number value 64), ← hexBytes script⟩
    | _ => throw "invalid output"

def readHashOracle (input : String) : Except String Hash256 := do
  let entries ← if input = "-" then pure [] else (input.splitOn ";").mapM fun item => do
    match item.splitOn ":" with
    | [bytes, digest] => return (← hexBytes bytes, ← digest32 digest)
    | _ => throw "invalid hash entry"
  return fun bytes =>
    match entries.find? (fun entry => entry.1 == bytes) with
    | some entry => entry.2
    | none => fun _ => 0xa5

def handle (line : String) : Except String String := do
  match line.splitOn " " with
  | ["compact", input] => return bytesHex (compactSize (← number input 64))
  | ["le", width, input] =>
      let some count := width.toNat? | throw "invalid width"
      return bytesHex (littleEndian count (← number input 64))
  | ["preimage", version, locktime, index, amount, mode, script, inputs, outputs, hashes] =>
      let tx : Transaction := ⟨UInt32.ofNat (← number version 32), ← readInputs inputs,
        ← readOutputs outputs, UInt32.ofNat (← number locktime 32)⟩
      let some i := index.toNat? | throw "invalid index"
      if valid : i < tx.inputs.length then
        let context : Context := ⟨tx, ⟨i, valid⟩, UInt64.ofNat (← number amount 64)⟩
        let scriptCode ← hexBytes script
        let hashType := UInt8.ofNat (← number mode 8)
        let hash ← readHashOracle hashes
        let result := preimage hash context scriptCode hashType
        return bytesHex result
      else return "none"
  | _ => throw "invalid command"

def main : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let line := line.dropEnd 1 |>.toString
    match handle line with
    | .ok result => stdout.putStrLn result
    | .error error => throw (IO.userError error)
