/- Ordered wire transaction fields and their BIP143 projection. -/
module
public import PQSBImprove.Transaction.Reader
public import PQSBImprove.Sighash.Bounds

@[expose] public section
namespace PQSBImprove.Transaction
open Selection Sighash

structure Input where
  previous : Sighash.Outpoint
  scriptSig : Bytes
  sequence : UInt32

def Input.toSighash (input : Input) : Sighash.Input :=
  ⟨input.previous, input.sequence⟩

def Input.bytes (input : Input) : Bytes :=
  input.previous.bytes ++ serializedScript input.scriptSig ++ littleEndian 4 input.sequence.toNat

def vectorBytes (encode : α → Bytes) (values : List α) : Bytes :=
  compactSize values.length ++ values.flatMap encode

def witnessBytes (witness : List Bytes) : Bytes := vectorBytes serializedScript witness

structure RawTransaction where
  version : UInt32
  inputs : List Input
  outputs : List Sighash.Output
  witnesses : List (List Bytes)
  locktime : UInt32
  hasWitness : Bool

def RawTransaction.toSighash (tx : RawTransaction) : Sighash.Transaction :=
  ⟨tx.version, tx.inputs.map Input.toSighash, tx.outputs, tx.locktime⟩

def RawTransaction.bodyBytes (tx : RawTransaction) : Bytes :=
  vectorBytes Input.bytes tx.inputs ++ vectorBytes Sighash.Output.bytes tx.outputs ++
  (if tx.hasWitness then tx.witnesses.flatMap witnessBytes else []) ++
  littleEndian 4 tx.locktime.toNat

def RawTransaction.bytes (tx : RawTransaction) : Bytes :=
  littleEndian 4 tx.version.toNat ++ (if tx.hasWitness then [0, 1] else []) ++ tx.bodyBytes

/-- Structural wire constraints only. Monetary validity, UTXO existence,
locktime rules, and other consensus checks are separate. Inputs are nonempty
because this decoder targets spendable transactions with an input index. -/
def RawTransaction.WellFormed (tx : RawTransaction) : Prop :=
  tx.inputs ≠ [] ∧ tx.inputs.length < 2 ^ 64 ∧ tx.outputs.length < 2 ^ 64 ∧
  (∀ input ∈ tx.inputs, input.scriptSig.length < 2 ^ 64) ∧
  (∀ output ∈ tx.outputs, output.script.length < 2 ^ 64) ∧
  tx.witnesses.length = tx.inputs.length ∧
  (∀ witness ∈ tx.witnesses,
    witness.length < 2 ^ 64 ∧ ∀ item ∈ witness, item.length < 2 ^ 64) ∧
  (tx.hasWitness = true ↔ ∃ witness ∈ tx.witnesses, witness ≠ [])

instance (tx : RawTransaction) : Decidable tx.WellFormed := by
  unfold RawTransaction.WellFormed
  infer_instance

@[simp] theorem RawTransaction.toSighash_inputs_length (tx : RawTransaction) :
    tx.toSighash.inputs.length = tx.inputs.length := by simp [RawTransaction.toSighash]

@[simp] theorem RawTransaction.toSighash_input (tx : RawTransaction) (index : Nat)
    (bounded : index < tx.inputs.length) :
    tx.toSighash.inputs[index]'(by simpa using bounded) =
      tx.inputs[index].toSighash := by simp [RawTransaction.toSighash]

@[simp] theorem RawTransaction.toSighash_outputs (tx : RawTransaction) :
    tx.toSighash.outputs = tx.outputs := rfl

def RawTransaction.witnessAt (tx : RawTransaction) (index : Nat) : List Bytes :=
  tx.witnesses[index]?.getD []

theorem RawTransaction.witnessAt_eq (tx : RawTransaction) (valid : tx.WellFormed)
    (index : Nat) (bounded : index < tx.inputs.length) :
    tx.witnessAt index = tx.witnesses[index]'(by rw [valid.2.2.2.2.2.1]; exact bounded) := by
  simp [RawTransaction.witnessAt,
    show index < tx.witnesses.length by rw [valid.2.2.2.2.2.1]; exact bounded]

theorem RawTransaction.legacy_witnesses (tx : RawTransaction) (valid : tx.WellFormed)
    (legacy : tx.hasWitness = false) : ∀ witness ∈ tx.witnesses, witness = [] := by
  intro witness member
  by_contra nonempty
  have flag := valid.2.2.2.2.2.2.2.mpr ⟨witness, member, nonempty⟩
  simp [legacy] at flag

theorem RawTransaction.toSighash_serializable (tx : RawTransaction) (valid : tx.WellFormed) :
    tx.toSighash.Serializable := valid.2.2.2.2.1

end PQSBImprove.Transaction
