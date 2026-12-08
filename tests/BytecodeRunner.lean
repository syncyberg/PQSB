/- Test-only runner. Its synthetic hash and signature functions are not cryptography. -/
import PQSBImprove.Bytecode

open PQSBImprove PQSBImprove.Selection PQSBImprove.Bytecode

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

def testCrypto : Crypto :=
  { hash := fun _ bytes => List.replicate 20 (bytes.headD 0)
    verify := fun _ pub => decide (pub.length = 33 ∨ pub.length = 65) }

def handle (line : String) : Except String String := do
  match line.splitOn " " with
  | ["num", data] =>
    let bytes ← hexBytes data
    return s!"{ScriptNum.decode bytes}|{bytesHex (ScriptNum.encode (ScriptNum.decode bytes))}|{(ScriptNum.read false bytes).isSome}|{(ScriptNum.read true bytes).isSome}"
  | ["enc", value] =>
    let some n := value.toInt? | throw "invalid integer"
    return bytesHex (ScriptNum.encode n)
  | ["exec", script, stack] =>
    let bytes ← hexBytes script
    let items ← if stack = "-" then pure [] else (stack.splitOn ",").mapM hexBytes
    return match execute testCrypto bytes items with
      | none => "none"
      | some result => "some:" ++ String.intercalate "," (result.map bytesHex)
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
