/- Test-only runner for concrete secp256k1 decoding and ECDSA arithmetic. -/
import PQSBImprove.Curve.Soundness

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

def resultText : Option Curve.Coordinates → String
  | none => "none"
  | some point => s!"{point.x}|{point.y}"

def readNat (input : String) : Except String Nat :=
  match input.toNat? with
  | some value => pure value
  | none => throw "invalid natural number"

def pointBytes (input : String) : Except String (Option Curve.Point) := do
  if input = "-" then return some 0
  return (Encoding.parsePublicKey (← hexBytes input)).bind Curve.decodePoint

/-- The fixed message is supplied by the test. Hashing and transaction
serialization are outside this arithmetic and byte-frontend comparison. -/
def messageBackend (message : Nat) : Encoding.Backend :=
  { hash := fun _ _ _ => 0
    verify := fun _ signature key =>
      match Curve.decodePoint key with
      | none => false
      | some point => Curve.verify point message signature.r signature.s }

def handle (line : String) : Except String String := do
  match line.splitOn " " with
  | ["key", input] => return resultText (Curve.decodeBytes (← hexBytes input))
  | ["direct", header, x, y] =>
      let some value := header.toNat? | throw "invalid header"
      if value > 255 then throw "header out of range"
      let yBytes ← if y = "-" then pure none else Option.some <$> hexBytes y
      let key : Encoding.PublicKey :=
        ⟨UInt8.ofNat value, ← hexBytes x, yBytes⟩
      return resultText (Curve.decodeCoordinates key)
  | ["scalar", key, message, r, s] =>
      let point ← pointBytes key
      let message : ZMod Encoding.scalarOrder := ← readNat message
      let r : ZMod Encoding.scalarOrder := ← readNat r
      let s : ZMod Encoding.scalarOrder := ← readNat s
      return match point with
        | none => "false|false"
        | some point => s!"{Curve.verify point message r s}|{Curve.verify point message r (ECDSA.normalizeS s)}"
  | ["signature", key, message, signature] =>
      let backend := messageBackend (← readNat message)
      return s!"{backend.verifyBytes [] (← hexBytes signature) (← hexBytes key)}"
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
