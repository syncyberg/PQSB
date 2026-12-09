/- Independent source-shaped model of implementation-app/qsb2/tx.py 12–16,
26–51. Source inputs own their witnesses; the serializer derives marker/flag
from the enabled switch and actual nonempty witness lists. Integer packing
checks signed/unsigned widths before encoding. Display-order transaction
IDs are represented after bytes.fromhex, whose runtime parsing is separate.
This is mathematical serialization semantics, not CPython/struct extraction. -/
import PQSBImprove.Transaction.Decode

namespace PQSBImprove.Transaction.SourceSerialization
open Selection Sighash

def Unsigned (width : Nat) (value : Int) : Prop := 0 ≤ value ∧ value < (2 : Int) ^ (8 * width)
def Signed (width : Nat) (value : Int) : Prop :=
  -(2 : Int) ^ (8 * width - 1) ≤ value ∧ value < (2 : Int) ^ (8 * width - 1)

instance (width : Nat) (value : Int) : Decidable (Unsigned width value) := inferInstanceAs (Decidable (_ ∧ _))
instance (width : Nat) (value : Int) : Decidable (Signed width value) := inferInstanceAs (Decidable (_ ∧ _))

/-- Two's-complement low bytes, used only after the source width guard. -/
def residue (width : Nat) (value : Int) : Nat := (value % (2 : Int) ^ (8 * width)).toNat

def packUnsigned (width : Nat) (value : Int) : Option Bytes :=
  if Unsigned width value then some (littleEndian width (residue width value)) else none

def packSigned (width : Nat) (value : Int) : Option Bytes :=
  if Signed width value then some (littleEndian width (residue width value)) else none

/-- The source one-byte/H/I/Q branch order, including uint64 overflow. -/
def varint (value : Nat) : Option Bytes :=
  if value < 253 then some [UInt8.ofNat value]
  else if value ≤ 65535 then some (253 :: littleEndian 2 value)
  else if value ≤ 4294967295 then some (254 :: littleEndian 4 value)
  else if value < 2 ^ 64 then some (255 :: littleEndian 8 value) else none

def byteString (value : Bytes) : Option Bytes := do
  let count ← varint value.length
  pure (count ++ value)

def vector (encode : A → Option Bytes) (values : List A) : Option Bytes := do
  let count ← varint values.length
  let entries ← values.mapM encode
  pure (count ++ entries.flatten)

structure Input where
  /-- Decoded source txid bytes in display order, before source reversal. -/
  txid : Bytes
  vout : Int
  sequence : Int
  scriptSig : Bytes
  witness : List Bytes

structure Output where
  value : Int
  script : Bytes

structure Tx where
  version : Int
  inputs : List Input
  outputs : List Output
  locktime : Int

def Input.serialize (input : Input) : Option Bytes := do
  let index ← packUnsigned 4 input.vout
  let script ← byteString input.scriptSig
  let sequence ← packUnsigned 4 input.sequence
  pure (input.txid.reverse ++ index ++ script ++ sequence)

def Output.serialize (output : Output) : Option Bytes := do
  let value ← packSigned 8 output.value
  let script ← byteString output.script
  pure (value ++ script)

def witnessFlag (enabled : Bool) (tx : Tx) : Bool :=
  enabled && tx.inputs.any (fun input => !input.witness.isEmpty)

/-- The literal source order: signed version, optional marker/flag, input
vector, output vector, per-input witness vectors, unsigned locktime. -/
def serialize (enabled : Bool) (tx : Tx) : Option Bytes := do
  let version ← packSigned 4 tx.version
  let inputs ← vector Input.serialize tx.inputs
  let outputs ← vector Output.serialize tx.outputs
  let witnesses ← if witnessFlag enabled tx then
      (tx.inputs.mapM fun input => vector byteString input.witness).map List.flatten
    else pure []
  let locktime ← packUnsigned 4 tx.locktime
  pure (version ++ (if witnessFlag enabled tx then [0, 1] else []) ++
    inputs ++ outputs ++ witnesses ++ locktime)

def word32 (value : Int) : UInt32 := UInt32.ofNat (residue 4 value)
def word64 (value : Int) : UInt64 := UInt64.ofNat (residue 8 value)

def Input.toRaw (input : Input) : Transaction.Input :=
  ⟨⟨(fun index => input.txid.reverse[index.val]?.getD 0), word32 input.vout⟩,
    input.scriptSig, word32 input.sequence⟩

def Output.toRaw (output : Output) : Sighash.Output := ⟨word64 output.value, output.script⟩

/-- Suppressing witnesses clears the decoded wire witnesses, while leaving
the original object's attached lists unchanged. -/
def toRaw (enabled : Bool) (tx : Tx) : RawTransaction :=
  ⟨word32 tx.version, tx.inputs.map Input.toRaw, tx.outputs.map Output.toRaw,
    if witnessFlag enabled tx then tx.inputs.map Input.witness else List.replicate tx.inputs.length [],
    word32 tx.locktime, witnessFlag enabled tx⟩

def Input.Fits (input : Input) : Prop :=
  input.txid.length = 32 ∧ Unsigned 4 input.vout ∧ Unsigned 4 input.sequence ∧
    input.scriptSig.length < 2 ^ 64

def Output.Fits (output : Output) : Prop := Signed 8 output.value ∧ output.script.length < 2 ^ 64

def WitnessFits (witness : List Bytes) : Prop :=
  witness.length < 2 ^ 64 ∧ ∀ item ∈ witness, item.length < 2 ^ 64

/-- These are representation/packing conditions, not monetary or ledger
validity. Witness sizes matter only when the source actually emits them. -/
def Fits (enabled : Bool) (tx : Tx) : Prop :=
  Signed 4 tx.version ∧ Unsigned 4 tx.locktime ∧ tx.inputs.length < 2 ^ 64 ∧
    tx.outputs.length < 2 ^ 64 ∧ (∀ input ∈ tx.inputs, input.Fits) ∧
    (∀ output ∈ tx.outputs, output.Fits) ∧
    (witnessFlag enabled tx = true → ∀ input ∈ tx.inputs, WitnessFits input.witness)

theorem residue_lt (width : Nat) (value : Int) : residue width value < 2 ^ (8 * width) := by
  have positive : (0 : Int) < 2 ^ (8 * width) := by positivity
  have upper := Int.emod_lt_of_pos value positive
  unfold residue
  exact_mod_cast (show (value % (2 : Int) ^ (8 * width)).toNat < ((2 : Int) ^ (8 * width)).toNat from
    (Int.toNat_lt_toNat positive).mpr upper)

@[simp] theorem word32_value (value : Int) : (word32 value).toNat = residue 4 value := by
  simp only [word32, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (residue_lt 4 value)]

@[simp] theorem word64_value (value : Int) : (word64 value).toNat = residue 8 value := by
  simp only [word64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (residue_lt 8 value)]

theorem varint_eq (value : Nat) (bounded : value < 2 ^ 64) : varint value = some (compactSize value) := by
  unfold varint compactSize
  by_cases small : value < 253
  · simp only [small, ite_true]
  · simp only [small, ite_false]
    by_cases medium : value ≤ 65535
    · simp only [medium, ite_true, show value < 65536 by omega]
    · simp only [medium, ite_false, show ¬value < 65536 by omega]
      by_cases large : value ≤ 4294967295
      · simp only [large, ite_true, show value < 4294967296 by omega]
      · simp only [large, ite_false, show ¬value < 4294967296 by omega, bounded, ite_true]

theorem varint_overflow (value : Nat) (large : 2 ^ 64 ≤ value) : varint value = none := by
  simp only [varint, show ¬value < 253 by omega, show ¬value ≤ 65535 by omega,
    show ¬value ≤ 4294967295 by omega, show ¬value < 2 ^ 64 by omega, ite_false]

theorem byteString_eq (value : Bytes) (bounded : value.length < 2 ^ 64) :
    byteString value = some (serializedScript value) := by
  simp only [byteString, varint_eq _ bounded, bind, Option.bind, pure, serializedScript]

private theorem mapM_eq {A B : Type*} (f : A → Option B) (g : A → B) (values : List A)
    (same : ∀ value ∈ values, f value = some (g value)) : values.mapM f = some (values.map g) := by
  induction values with
  | nil => rfl
  | cons head rest ih =>
      simp only [List.mapM_cons, same head (by simp), bind, Option.bind,
        ih (fun value member => same value (by simp [member])), pure, List.map_cons]

theorem vector_eq (encode : A → Option Bytes) (pureEncode : A → Bytes) (values : List A)
    (bounded : values.length < 2 ^ 64) (same : ∀ value ∈ values, encode value = some (pureEncode value)) :
    vector encode values = some (vectorBytes pureEncode values) := by
  simp only [vector, varint_eq _ bounded, mapM_eq encode pureEncode values same,
    bind, Option.bind, pure, vectorBytes, List.flatMap_def]

theorem input_txid (input : Input) (length : input.txid.length = 32) :
    List.ofFn input.toRaw.previous.txid = input.txid.reverse := by
  apply List.ext_getElem (by simp [length])
  intro index left right
  simp only [List.getElem_ofFn, Input.toRaw]
  exact List.getElem?_eq_getElem right ▸ rfl

theorem input_eq (input : Input) (fits : input.Fits) :
    input.serialize = some input.toRaw.bytes := by
  have txid := input_txid input fits.1
  dsimp only [Input.toRaw] at txid
  simp only [Input.serialize, packUnsigned, ite_eq_left fits.2.1, ite_eq_left fits.2.2.1,
    byteString_eq _ fits.2.2.2, bind, Option.bind, pure,
    Transaction.Input.bytes, Outpoint.bytes, Input.toRaw, word32_value, txid]

theorem output_eq (output : Output) (fits : output.Fits) :
    output.serialize = some output.toRaw.bytes := by
  simp only [Output.serialize, packSigned, ite_eq_left fits.1, byteString_eq _ fits.2,
    bind, Option.bind, pure, Sighash.Output.bytes, Output.toRaw, word64_value]

/-- The actual input-attached witness iteration has exactly the reference
wire field order, with no manually supplied witness array or flag. -/
theorem serialize_eq (enabled : Bool) (tx : Tx) (fits : Fits enabled tx) :
    serialize enabled tx = some (toRaw enabled tx).bytes := by
  obtain ⟨version, locktime, inputs, outputs, inputFits, outputFits, witnessFits⟩ := fits
  have inputBytes := vector_eq Input.serialize (fun input => input.toRaw.bytes) tx.inputs inputs
    (fun input member => input_eq input (inputFits input member))
  have outputBytes := vector_eq Output.serialize (fun output => output.toRaw.bytes) tx.outputs outputs
    (fun output member => output_eq output (outputFits output member))
  have witnesses (flag : witnessFlag enabled tx = true) :
      (tx.inputs.mapM fun input => vector byteString input.witness) =
        some (tx.inputs.map fun input => witnessBytes input.witness) := by
    apply mapM_eq
    intro input member
    exact vector_eq byteString serializedScript input.witness (witnessFits flag input member).1
      (fun item itemMember => byteString_eq item ((witnessFits flag input member).2 item itemMember))
  cases flag : witnessFlag enabled tx <;>
    simp only [serialize, packSigned, ite_eq_left version, packUnsigned, ite_eq_left locktime,
      inputBytes, outputBytes, flag, Bool.false_eq_true, ite_false, ite_true,
      bind, Option.bind, pure, witnesses, Option.map_some, toRaw, RawTransaction.bytes,
      RawTransaction.bodyBytes, vectorBytes, word32_value, List.length_map,
      List.flatMap_def, List.map_map, Function.comp_def, List.append_assoc]

/-- The flag is derived from actual attached nonempty witness lists; it
cannot become a superfluous marker merely because witness mode is enabled. -/
theorem witnessFlag_iff (enabled : Bool) (tx : Tx) :
    witnessFlag enabled tx = true ↔ enabled = true ∧ ∃ input ∈ tx.inputs, input.witness ≠ [] := by
  simp [witnessFlag, List.any_eq_true]

/-- Source width/length domains and a spendable input list derive all
canonical wire-reader obligations, including witness count and marker use. -/
theorem wellFormed (enabled : Bool) (tx : Tx) (fits : Fits enabled tx) (nonempty : tx.inputs ≠ []) :
    (toRaw enabled tx).WellFormed := by
  obtain ⟨version, locktime, inputs, outputs, inputFits, outputFits, witnessFits⟩ := fits
  refine ⟨by intro empty; apply nonempty; exact List.map_eq_nil_iff.mp empty,
    by simpa only [toRaw, List.length_map] using inputs,
    by simpa only [toRaw, List.length_map] using outputs, ?_, ?_, ?_, ?_, ?_⟩
  · intro input member
    change input ∈ tx.inputs.map Input.toRaw at member
    obtain ⟨original, present, same⟩ := List.mem_map.mp member
    rw [← same]
    exact (inputFits original present).2.2.2
  · intro output member
    change output ∈ tx.outputs.map Output.toRaw at member
    obtain ⟨original, present, same⟩ := List.mem_map.mp member
    rw [← same]
    exact (outputFits original present).2
  · cases flag : witnessFlag enabled tx <;> simp [toRaw, flag]
  · cases flag : witnessFlag enabled tx
    · simp only [toRaw, flag, Bool.false_eq_true, ite_false]
      intro witness member
      have empty : witness = [] := (List.mem_replicate.mp member).2
      subst witness
      simp
    · simp only [toRaw, flag, ite_true]
      intro witness member
      obtain ⟨original, present, same⟩ := List.mem_map.mp member
      rw [← same]
      exact witnessFits flag original present
  · cases flag : witnessFlag enabled tx
    · simp only [toRaw, flag, Bool.false_eq_true, ite_false, false_iff, not_exists, not_and]
      intro witness member
      exact not_not.mpr (List.mem_replicate.mp member).2
    · obtain ⟨input, member, present⟩ := ((witnessFlag_iff enabled tx).mp flag).2
      simp only [toRaw, flag, ite_true, true_iff]
      exact ⟨input.witness, List.mem_map.mpr ⟨input, member, rfl⟩, present⟩

/-- Parsing the literal successful source serialization recovers the exact
mapped transaction, including every scriptSig and input-owned witness. -/
theorem decode_source (enabled : Bool) (tx : Tx) (fits : Fits enabled tx) (nonempty : tx.inputs ≠ [])
    {bytes : Bytes} (serialized : serialize enabled tx = some bytes) :
    decode bytes = some (toRaw enabled tx) := by
  have same := Option.some.inj ((serialize_eq enabled tx fits).symm.trans serialized)
  rw [← same]
  exact decode_bytes _ (wellFormed enabled tx fits nonempty)

@[simp] theorem disabled_flag (tx : Tx) : witnessFlag false tx = false := rfl

@[simp] theorem disabled_witnesses (tx : Tx) :
    (toRaw false tx).witnesses = List.replicate tx.inputs.length [] := rfl

end PQSBImprove.Transaction.SourceSerialization
