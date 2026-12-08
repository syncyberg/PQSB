/- Canonical legacy/witness transaction decoding for spendable transactions.
All parsed data is retained, and successful validation reconstructs the exact
input bytes. This module does not assert Core implementation equivalence. -/
module
public import PQSBImprove.Transaction.Serialization

@[expose] public section
namespace PQSBImprove.Transaction
open Selection Sighash

def readInput : Reader Input := fun raw => do
  let (txid, rest) ← readHash raw
  let (index, rest) ← read32 rest
  let (script, rest) ← readScript rest
  let (sequence, rest) ← read32 rest
  return (⟨⟨txid, index⟩, script, sequence⟩, rest)

def readOutput : Reader Sighash.Output := fun raw => do
  let (value, rest) ← read64 raw
  let (script, rest) ← readScript rest
  return (⟨value, script⟩, rest)

def readBody (version : UInt32) (hasWitness : Bool) : Reader RawTransaction := fun raw => do
  let (inputs, rest) ← readVector readInput raw
  let (outputs, rest) ← readVector readOutput rest
  let (witnesses, rest) ← if hasWitness then readList (readVector readScript) inputs.length rest
    else some (List.replicate inputs.length [], rest)
  let (locktime, rest) ← read32 rest
  return (⟨version, inputs, outputs, witnesses, locktime, hasWitness⟩, rest)

/-- Witness serialization is selected by the exact 0x00,0x01 marker/flag.
Unknown flag bits fail. Empty-input legacy records are excluded by WellFormed,
since they cannot be the transaction spending a selected input. -/
def parse : Reader RawTransaction := fun raw => do
  let (version, payload) ← read32 raw
  match payload with
  | [] => none
  | head :: tail =>
      if head = 0 then
        match tail with
        | flag :: rest => if flag = 1 then readBody version true rest else none
        | [] => none
      else readBody version false payload

/-- The final executable canonicalization check retains all scriptSig and
witness bytes, rejects superfluous witness records and trailing bytes, and
ensures that the independent serializer reconstructs the supplied wire record.
It is an implemented check, not an assumed parser-correctness premise. -/
def decode (raw : Bytes) : Option RawTransaction := do
  let (tx, rest) ← parse raw
  if rest = [] ∧ tx.WellFormed ∧ tx.bytes = raw then some tx else none

theorem decode_eq_some_iff (raw : Bytes) (tx : RawTransaction) :
    decode raw = some tx ↔ parse raw = some (tx, []) ∧ tx.WellFormed ∧ tx.bytes = raw := by
  unfold decode
  cases parsed : parse raw with
  | none => simp
  | some pair =>
    rcases pair with ⟨found, rest⟩
    simp only [bind, Option.bind]
    by_cases valid : rest = [] ∧ found.WellFormed ∧ found.bytes = raw
    · obtain ⟨rfl, wellFormed, reconstructed⟩ := valid
      simp only [wellFormed, reconstructed, and_self, ite_true, Option.some.injEq,
        Prod.mk.injEq, and_true]
      constructor
      · rintro rfl
        exact ⟨rfl, wellFormed, reconstructed⟩
      · rintro ⟨rfl, _, _⟩
        rfl
    · simp only [valid, ite_false]
      constructor
      · intro impossible
        contradiction
      · rintro ⟨same, wellFormed, reconstructed⟩
        cases Option.some.inj same
        exact (valid ⟨rfl, wellFormed, reconstructed⟩).elim

theorem decode_sound {raw : Bytes} {tx : RawTransaction} (decoded : decode raw = some tx) :
    tx.WellFormed ∧ tx.bytes = raw :=
  ((decode_eq_some_iff raw tx).mp decoded).2

theorem decode_consumes_all {raw : Bytes} {tx : RawTransaction} (decoded : decode raw = some tx) :
    parse raw = some (tx, []) := ((decode_eq_some_iff raw tx).mp decoded).1

theorem encode_decode {raw : Bytes} {tx : RawTransaction} (decoded : decode raw = some tx) :
    tx.bytes = raw := (decode_sound decoded).2

theorem decoded_bytes_unique {left right : Bytes} {tx : RawTransaction}
    (first : decode left = some tx) (second : decode right = some tx) : left = right :=
  (encode_decode first).symm.trans (encode_decode second)

theorem decoded_witness_count {raw : Bytes} {tx : RawTransaction}
    (decoded : decode raw = some tx) : tx.witnesses.length = tx.inputs.length :=
  (decode_sound decoded).1.2.2.2.2.2.1

theorem decoded_context_input {raw : Bytes} {tx : RawTransaction}
    (_decoded : decode raw = some tx) (index : Nat) (bounded : index < tx.inputs.length) :
    tx.toSighash.inputs[index]'(by simpa using bounded) = tx.inputs[index].toSighash :=
  tx.toSighash_input index bounded

theorem decoded_witnessAt {raw : Bytes} {tx : RawTransaction}
    (decoded : decode raw = some tx) (index : Nat) (bounded : index < tx.inputs.length) :
    tx.witnessAt index = tx.witnesses[index]'(by rw [decoded_witness_count decoded]; exact bounded) :=
  tx.witnessAt_eq (decode_sound decoded).1 index bounded

theorem readInput_append (input : Input) (rest : Bytes) (fits : input.scriptSig.length < 2 ^ 64) :
    readInput (input.bytes ++ rest) = some (input, rest) := by
  simp only [readInput, Input.bytes, Sighash.Outpoint.bytes, List.append_assoc,
    readHash_append, bind, Option.bind, pure, read32_append, readScript_append _ _ fits]

theorem readOutput_append (output : Sighash.Output) (rest : Bytes)
    (fits : output.script.length < 2 ^ 64) :
    readOutput (output.bytes ++ rest) = some (output, rest) := by
  simp only [readOutput, Sighash.Output.bytes, List.append_assoc,
    read64_append, bind, Option.bind, pure, readScript_append _ _ fits]

theorem readBody_append (tx : RawTransaction) (valid : tx.WellFormed) (rest : Bytes) :
    readBody tx.version tx.hasWitness (tx.bodyBytes ++ rest) = some (tx, rest) := by
  obtain ⟨nonempty, inputCount, outputCount, inputScripts, outputScripts, witnessCount,
    witnesses, witnessFlag⟩ := valid
  have inputComplete := readVector_append readInput Input.bytes tx.inputs inputCount
    (fun input member tail => readInput_append input tail (inputScripts input member))
  have outputComplete := readVector_append readOutput Sighash.Output.bytes tx.outputs outputCount
    (fun output member tail => readOutput_append output tail (outputScripts output member))
  have witnessComplete := readList_append (readVector readScript) witnessBytes tx.witnesses
    (fun witness member tail => readVector_append readScript serializedScript witness
      (witnesses witness member).1
      (fun item itemMember remaining => readScript_append item remaining ((witnesses witness member).2 item itemMember)) tail)
  simp only [List.append_assoc] at inputComplete outputComplete
  simp only [readBody, RawTransaction.bodyBytes, vectorBytes, List.append_assoc,
    inputComplete, bind, Option.bind, pure, outputComplete]
  cases flag : tx.hasWitness
  · have emptyWitnesses : tx.witnesses = List.replicate tx.inputs.length [] := by
      apply List.eq_replicate_iff.mpr
      refine ⟨witnessCount, ?_⟩
      intro witness member
      by_contra nonemptyWitness
      have bad := witnessFlag.mpr ⟨witness, member, nonemptyWitness⟩
      simp [flag] at bad
    simp only [Bool.false_eq_true, ite_false, List.nil_append, read32_append, ← emptyWitnesses]
    cases tx
    simp_all
  · simp only [ite_true, ← witnessCount]
    rw [witnessComplete]
    simp only [read32_append]
    cases tx
    simp_all

theorem compactSize_nonzero_head (value : Nat) (positive : 0 < value) :
    ∃ head tail, compactSize value = head :: tail ∧ head ≠ (0 : UInt8) := by
  unfold compactSize
  split
  next small =>
    refine ⟨UInt8.ofNat value, [], rfl, ?_⟩
    intro zero
    have eq := congrArg UInt8.toNat zero
    simp only [UInt8.toNat_ofNat', UInt8.toNat_zero,
      Nat.mod_eq_of_lt (show value < 256 by omega)] at eq
    omega
  next =>
    split
    · exact ⟨253, _, rfl, by decide⟩
    · split
      · exact ⟨254, _, rfl, by decide⟩
      · exact ⟨255, _, rfl, by decide⟩

theorem parse_append (tx : RawTransaction) (valid : tx.WellFormed) (rest : Bytes) :
    parse (tx.bytes ++ rest) = some (tx, rest) := by
  simp only [parse, RawTransaction.bytes, List.append_assoc, read32_append, bind, Option.bind]
  cases flag : tx.hasWitness
  · obtain ⟨head, tail, countBytes, headNonzero⟩ :=
      compactSize_nonzero_head tx.inputs.length (List.length_pos_iff.mpr valid.1)
    simp only [Bool.false_eq_true, ite_false, List.nil_append]
    have starts : ∃ remaining, tx.bodyBytes ++ rest = head :: remaining := by
      refine ⟨tail ++ tx.inputs.flatMap Input.bytes ++ vectorBytes Sighash.Output.bytes tx.outputs ++
        (if tx.hasWitness then tx.witnesses.flatMap witnessBytes else []) ++
        littleEndian 4 tx.locktime.toNat ++ rest, ?_⟩
      simp [RawTransaction.bodyBytes, vectorBytes, countBytes, List.append_assoc]
    obtain ⟨remaining, starts⟩ := starts
    have body := readBody_append tx valid rest
    rw [starts] at body ⊢
    simpa only [flag, headNonzero, reduceCtorEq, ite_false] using body
  · simpa only [flag, ite_true, List.cons_append, List.nil_append, ite_true] using
      readBody_append tx valid rest

/-- Every structurally well-formed nonempty-input transaction is recovered
from its canonical serialization, including all witnesses and scriptSig bytes. -/
theorem decode_bytes (tx : RawTransaction) (valid : tx.WellFormed) :
    decode tx.bytes = some tx := by
  apply (decode_eq_some_iff tx.bytes tx).mpr
  exact ⟨by simpa using parse_append tx valid [], valid, rfl⟩

theorem decode_iff_serialization (raw : Bytes) (tx : RawTransaction) :
    decode raw = some tx ↔ tx.WellFormed ∧ tx.bytes = raw := by
  constructor
  · exact decode_sound
  · rintro ⟨valid, rfl⟩
    exact decode_bytes tx valid

theorem serialization_injective {left right : RawTransaction}
    (leftValid : left.WellFormed) (rightValid : right.WellFormed)
    (same : left.bytes = right.bytes) : left = right := by
  have decoded := congrArg decode same
  rw [decode_bytes left leftValid, decode_bytes right rightValid] at decoded
  exact Option.some.inj decoded

end PQSBImprove.Transaction
