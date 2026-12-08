/- Test-only interface to the concrete hash reference algorithms. -/
import PQSBImprove.Hash.Algorithms

open PQSBImprove PQSBImprove.Selection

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

def hex (bytes : Bytes) : String :=
  String.ofList <| bytes.flatMap fun byte =>
    ["0123456789abcdef".toList[byte.toNat / 16]!, "0123456789abcdef".toList[byte.toNat % 16]!]

def handle (line : String) : Except String String := do
  match line.splitOn " " with
  | ["all", input] =>
    let bytes ← hexBytes input
    return String.intercalate "|"
      [hex (List.ofFn (Hash.sha256 bytes)), hex (List.ofFn (Hash.hash256 bytes)),
       hex (List.ofFn (Hash.ripemd160 bytes)), hex (List.ofFn (Hash.hash160 bytes))]
  | ["pad", input] =>
    let bytes ← hexBytes input
    return hex (Hash.pad false bytes) ++ "|" ++ hex (Hash.pad true bytes)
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
