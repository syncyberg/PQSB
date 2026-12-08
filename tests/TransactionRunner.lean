/- Test-only wire decoder and UTXO-context runner. -/
import PQSBImprove.Transaction.Spend
import PQSBImprove.Hash.Algorithms

open PQSBImprove PQSBImprove.Selection

def hexBytes (input : String) : Except String Bytes := do
  if input = "-" then return []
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
  if bytes.isEmpty then "-" else
    String.ofList (bytes.flatMap fun b =>
      let digits := "0123456789abcdef".toList.toArray
      [digits[b.toNat / 16]!, digits[b.toNat % 16]!])

def natural (input : String) : Except String Nat :=
  match input.toNat? with
  | none => .error "invalid natural"
  | some value => .ok value

def witnessText (wire : List Bytes) : String :=
  if wire.isEmpty then "_" else String.intercalate "," (wire.map hex)

def summary (tx : Transaction.RawTransaction) : String :=
  let inputs := tx.inputs.map fun i =>
    s!"{hex (List.ofFn i.previous.txid)}#{i.previous.index.toNat}#{i.sequence.toNat}#{hex i.scriptSig}"
  let outputs := tx.outputs.map fun o => s!"{o.value.toNat}#{hex o.script}"
  s!"{hex tx.bytes}|{tx.version.toNat}|{tx.locktime.toNat}|{tx.hasWitness}|{String.intercalate ";" inputs}|{String.intercalate ";" outputs}|{String.intercalate ";" (tx.witnesses.map witnessText)}"

def coin (input : String) : Except String Transaction.Coin := do
  match input.splitOn ":" with
  | [hash, index, amount, script] =>
    let txid ← hexBytes hash
    if txid.length != 32 then throw "invalid txid"
    let index ← natural index
    let amount ← natural amount
    if index ≥ 2 ^ 32 || amount ≥ 2 ^ 64 then throw "coin integer overflow"
    return ⟨⟨fun i => txid[i.val]?.getD 0, UInt32.ofNat index⟩,
      ⟨UInt64.ofNat amount, ← hexBytes script⟩⟩
  | _ => throw "invalid coin"

def handle (line : String) : Except String String := do
  match line.splitOn " " with
  | ["decode", raw] =>
    return match Transaction.decode (← hexBytes raw) with
      | none => "none"
      | some tx => summary tx
  | ["prepare", raw, index, entries] =>
    let raw ← hexBytes raw
    let index ← natural index
    let coins ← if entries = "-" then pure [] else (entries.splitOn ",").mapM coin
    return match Transaction.prepare raw index coins with
      | none => "none"
      | some prepared =>
        let input := prepared.context.input
        s!"{prepared.context.inputIndex.val}|{prepared.context.amount.toNat}|{hex input.previous.bytes}|{input.sequence.toNat}|{hex prepared.input.scriptSig}|{hex prepared.output.script}|{witnessText prepared.wire}"
  | ["native", raw, index, entries] =>
    let raw ← hexBytes raw
    let index ← natural index
    let coins ← if entries = "-" then pure [] else (entries.splitOn ",").mapM coin
    return match Transaction.prepare raw index coins with
      | none => "false"
      | some prepared =>
        s!"{Transaction.verifyNative Hash.sha256
          (Curve.environment Hash.scriptHash Hash.hash256 prepared.context).backend.crypto
          prepared.input.scriptSig prepared.output.script prepared.wire}"
  | _ => throw "invalid command"

def main : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let stderr ← IO.getStderr
  let mut completed := 0
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let line := line.dropEnd 1 |>.toString
    match handle line with
    | .ok result => stdout.putStrLn result
    | .error error => throw (IO.userError error)
    completed := completed + 1
    if completed % 100 = 0 then stderr.putStrLn s!"Completed {completed} transaction requests"
