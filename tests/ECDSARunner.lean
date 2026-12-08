/- Test-only additive groups and synthetic hashes. Neither model is secp256k1. -/
import PQSBImprove.Segwit.ECDSASoundness

open PQSBImprove PQSBImprove.Selection PQSBImprove.Encoding

instance : Fact (Nat.Prime 11) := ⟨by decide⟩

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

def readStack (input : String) : Except String Stack :=
  if input = "-" then pure [] else (input.splitOn ",").mapM hexBytes

def readNat (input : String) : Except String Nat :=
  match input.toNat? with
  | some value => pure value
  | none => throw "invalid natural number"

def toyX (point : ZMod 11) : ZMod 11 := (min point.val (11 - point.val) : Nat)

def testTransaction : Sighash.Context :=
  { tx := { version := 2
            inputs := [{ previous := { txid := fun _ => 0, index := 0 }, sequence := 0xfffffffd }]
            outputs := [{ value := 99000, script := [0x51] }]
            locktime := 0 }
    inputIndex := ⟨0, by decide⟩
    amount := 100000 }

/-- A deliberately synthetic interpretation. Header 3 exercises decoder failure;
header 2 decodes its bytes to an additive scalar, including the zero point. -/
def testEnvironment (message : UInt8) : ECDSA.Environment (ZMod scalarOrder) :=
  { generator := 1
    xcoord := fun _ => (2 ^ 248 : Nat)
    decodeKey := fun key => if key.header = 3 then none else some (unsigned key.x)
    hash160 := fun _ _ _ => 0x30
    hash256 := fun _ i => if i.val = 31 then message else 0
    transaction := testTransaction }

def handle (line : String) : Except String String := do
  match line.splitOn " " with
  | ["toy", key, message, r, s] =>
      let key : ZMod 11 := ← readNat key
      let message : ZMod 11 := ← readNat message
      let r : ZMod 11 := ← readNat r
      let s : ZMod 11 := ← readNat s
      return s!"{ECDSA.verify 1 toyX key message r s}|{ECDSA.verify 1 toyX key message r (ECDSA.normalizeS s)}"
  | ["full", message, script, witness] =>
      let message ← readNat message
      if message > 255 then throw "message byte overflow"
      let environment := testEnvironment (UInt8.ofNat message)
      let script ← hexBytes script
      let witness ← readStack witness
      return match Segwit.execute environment.backend.crypto script witness with
        | none => "none"
        | some result => s!"{decide (result.stack = [[1]])}|{bytesHex result.context}"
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
