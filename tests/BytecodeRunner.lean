/- Test-only runner. Its synthetic hash and signature functions are not cryptography. -/
import PQSBImprove.Segwit.ParsedSoundness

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

def readStack (input : String) : Except String Stack :=
  if input = "-" then pure [] else (input.splitOn ",").mapM hexBytes

/-- Test-only allowlist checks every call's context, signature, and public key. -/
def contextualCrypto (input : String) : Except String Segwit.Crypto := do
  let entries ← if input = "-" then pure [] else (input.splitOn ";").mapM fun entry => do
    match entry.splitOn ":" with
    | [context, signature, pub] => return (← hexBytes context, ← hexBytes signature, ← hexBytes pub)
    | _ => throw "invalid verifier entry"
  return { hash := testCrypto.hash
           verify := fun context signature pub =>
             decide ((context, signature, pub) ∈ entries ∧ (pub.length = 33 ∨ pub.length = 65)) }

/-- Exercise the concrete frontend with the same test-only allowlist backend. -/
def parsedBackend (input : String) : Except String Encoding.Backend := do
  let crypto ← contextualCrypto input
  return { hash := fun _ bytes _ => bytes.headD 0
           verify := fun context signature key => crypto.verify context signature.bytes key.bytes }

/-- Observe operands, but delegate every state transition to the proved interpreter. -/
def executionTrace (crypto : Segwit.Crypto) : List Segwit.Token → Segwit.State → Option (List String × Segwit.State)
  | [], state => some ([], state)
  | op :: ops, state => do
      let event := match op, state.stack with
        | .base (.op (.hash mode)), opening :: selected :: _ =>
            [s!"h:{mode}:{bytesHex opening}:{bytesHex selected}"]
        | .base (.op .check), pub :: signature :: _ => [s!"v:{bytesHex signature}:{bytesHex pub}"]
        | .check, pub :: signature :: _ => [s!"c:{bytesHex signature}:{bytesHex pub}"]
        | _, _ => []
      let next ← Segwit.exec crypto op state
      let (events, final) ← executionTrace crypto ops next
      return (event ++ events, final)

def runScript (crypto : Segwit.Crypto) (script stack : String) : Except String String := do
  let bytes ← hexBytes script
  let items ← readStack stack
  return match Segwit.execute crypto bytes items with
    | none => "none"
    | some result =>
      s!"{decide (result.stack = [[1]])}|{String.intercalate "," (result.stack.map bytesHex)}|{bytesHex result.context}"

def handle (line : String) : Except String String := do
  match line.splitOn " " with
  | ["der", data] =>
    let bytes ← hexBytes data
    return match Encoding.parseSignature bytes with
      | none => "none"
      | some signature =>
        s!"{signature.r}|{signature.s}|{signature.hashType.toNat}|{signature.rBytes.length}|{signature.sBytes.length}|{bytesHex signature.bytes}|{decide signature.InRange}"
  | ["key", data] =>
    let bytes ← hexBytes data
    return match Encoding.parsePublicKey bytes with
      | none => "none"
      | some key => s!"{key.header.toNat}|{bytesHex key.x}|{key.y.map bytesHex |>.getD "-"}|{bytesHex key.bytes}"
  | ["num", data] =>
    let bytes ← hexBytes data
    return s!"{ScriptNum.decode bytes}|{bytesHex (ScriptNum.encode (ScriptNum.decode bytes))}|{(ScriptNum.read false bytes).isSome}|{(ScriptNum.read true bytes).isSome}"
  | ["enc", value] =>
    let some n := value.toInt? | throw "invalid integer"
    return bytesHex (ScriptNum.encode n)
  | ["exec", script, stack] =>
    let bytes ← hexBytes script
    let items ← readStack stack
    return match execute testCrypto bytes items with
      | none => "none"
      | some result => "some:" ++ String.intercalate "," (result.map bytesHex)
  | ["fullencode", pool, limit, pub] =>
    let some first := limit.toNat? | throw "invalid limit"
    return bytesHex (Segwit.encode (Segwit.program (← readStack pool) (Segwit.limits first) (← hexBytes pub)))
  | ["fullrun", script, stack, allowed] => runScript (← contextualCrypto allowed) script stack
  | ["parsedrun", script, stack, allowed] => runScript (← parsedBackend allowed).crypto script stack
  | ["trace", script, stack, allowed] =>
    let crypto ← contextualCrypto allowed
    let bytes ← hexBytes script
    let items ← readStack stack
    return match (Segwit.decode bytes).bind (fun code => executionTrace crypto code ⟨items, bytes⟩) with
      | none => "none"
      | some (events, final) => s!"{decide (final.stack = [[1]])}|{String.intercalate ";" events}"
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
