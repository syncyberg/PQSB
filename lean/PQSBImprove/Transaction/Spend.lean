/- Derive the signature context and native witness from spending transaction
bytes and a UTXO snapshot, rather than taking an independent BIP143 context. -/
module
public import PQSBImprove.Transaction.Context
public import PQSBImprove.Transaction.Decode
public import PQSBImprove.Transaction.Witness

@[expose] public section
namespace PQSBImprove.Transaction
open Selection Sighash

structure Prepared (raw : Bytes) (index : Nat) (coins : UtxoSet) where
  tx : RawTransaction
  decoded : decode raw = some tx
  resolved : Resolved tx.toSighash index coins
  wireLimit : raw.length ≤ 4000000

def prepare (raw : Bytes) (index : Nat) (coins : UtxoSet) : Option (Prepared raw index coins) :=
  if bounded : raw.length ≤ 4000000 then
    match decoded : decode raw with
    | none => none
    | some tx =>
      match resolve tx.toSighash index coins with
      | none => none
      | some resolved => some ⟨tx, decoded, resolved, bounded⟩
  else none

def Prepared.context {raw : Bytes} {index : Nat} {coins : UtxoSet}
    (prepared : Prepared raw index coins) : Sighash.Context := prepared.resolved.context

def Prepared.input {raw : Bytes} {index : Nat} {coins : UtxoSet}
    (prepared : Prepared raw index coins) : Input :=
  prepared.tx.inputs[index]'(by simpa using prepared.resolved.inputBound)

def Prepared.wire {raw : Bytes} {index : Nat} {coins : UtxoSet}
    (prepared : Prepared raw index coins) : List Bytes := prepared.tx.witnessAt index

def Prepared.output {raw : Bytes} {index : Nat} {coins : UtxoSet}
    (prepared : Prepared raw index coins) : Sighash.Output := prepared.resolved.coin.output

theorem Prepared.reconstructs {raw : Bytes} {index : Nat} {coins : UtxoSet}
    (prepared : Prepared raw index coins) : prepared.tx.bytes = raw := encode_decode prepared.decoded

theorem Prepared.wellFormed {raw : Bytes} {index : Nat} {coins : UtxoSet}
    (prepared : Prepared raw index coins) : prepared.tx.WellFormed := (decode_sound prepared.decoded).1

@[simp] theorem Prepared.context_amount {raw : Bytes} {index : Nat} {coins : UtxoSet}
    (prepared : Prepared raw index coins) : prepared.context.amount = prepared.output.value := rfl

theorem Prepared.context_input {raw : Bytes} {index : Nat} {coins : UtxoSet}
    (prepared : Prepared raw index coins) : prepared.context.input = prepared.input.toSighash := by
  exact prepared.tx.toSighash_input index (by simpa using prepared.resolved.inputBound)

theorem Prepared.input_outpoint {raw : Bytes} {index : Nat} {coins : UtxoSet}
    (prepared : Prepared raw index coins) : prepared.input.previous = prepared.resolved.coin.outpoint := by
  have same := prepared.resolved.context_outpoint
  change prepared.context.input.previous = _ at same
  rw [prepared.context_input] at same
  exact same

theorem Prepared.wire_at_input {raw : Bytes} {index : Nat} {coins : UtxoSet}
    (prepared : Prepared raw index coins) :
    prepared.wire = prepared.tx.witnesses[index]'(by
      rw [decoded_witness_count prepared.decoded]
      simpa using prepared.resolved.inputBound) :=
  decoded_witnessAt prepared.decoded index (by simpa using prepared.resolved.inputBound)

/-- Validate a spend of the expected fixed construction. The actual witness
script is executed; equality to the expected script is not silently assumed. -/
def verifyPQSB (sha256 : Hash256) (hash160 : Bool → Bytes → Fin 20 → UInt8) (hash256 : Hash256)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub raw : Bytes) (index : Nat) (coins : UtxoSet) : Bool :=
  match prepare raw index coins with
  | none => false
  | some prepared =>
    decide (prepared.output.script = p2wsh sha256 (Segwit.fullBytes pool first pub)) &&
      verifyNative sha256 (Curve.environment hash160 hash256 prepared.context).backend.crypto
        prepared.input.scriptSig prepared.output.script prepared.wire

theorem verifyPQSB_prepared
    (sha256 : Hash256) (hash160 : Bool → Bytes → Fin 20 → UInt8) (hash256 : Hash256)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub raw : Bytes) (index : Nat) (coins : UtxoSet)
    (accepted : verifyPQSB sha256 hash160 hash256 pool first pub raw index coins = true) :
    ∃ prepared : Prepared raw index coins, prepare raw index coins = some prepared ∧
      prepared.output.script = p2wsh sha256 (Segwit.fullBytes pool first pub) ∧
      verifyNative sha256 (Curve.environment hash160 hash256 prepared.context).backend.crypto
        prepared.input.scriptSig (p2wsh sha256 (Segwit.fullBytes pool first pub)) prepared.wire = true := by
  unfold verifyPQSB at accepted
  cases found : prepare raw index coins with
  | none => simp [found] at accepted
  | some prepared =>
    rw [found] at accepted
    simp only [Bool.and_eq_true, decide_eq_true_eq] at accepted
    obtain ⟨lockingEq, ran⟩ := accepted
    rw [lockingEq] at ran
    exact ⟨prepared, rfl, lockingEq, ran⟩

end PQSBImprove.Transaction
