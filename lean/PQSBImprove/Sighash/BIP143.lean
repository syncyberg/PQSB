/- BIP143 witness-v0 preimages with every original hash-type byte retained.
SHA256d is an explicit fixed-width parameter; this module does not verify SHA. -/
module
public import PQSBImprove.Sighash.Serialization

@[expose] public section
namespace PQSBImprove.Sighash
open Selection

abbrev Hash256 := Bytes → Fin 32 → UInt8

structure Outpoint where
  /-- The transaction hash in its serialized wire order. -/
  txid : Fin 32 → UInt8
  index : UInt32

structure Input where
  previous : Outpoint
  sequence : UInt32

structure Output where
  /-- Raw 64-bit serialization; monetary validity is a separate consensus check. -/
  value : UInt64
  script : Bytes

structure Transaction where
  /-- Raw 32-bit representation of the signed transaction version. -/
  version : UInt32
  inputs : List Input
  outputs : List Output
  locktime : UInt32

structure Context where
  tx : Transaction
  inputIndex : Fin tx.inputs.length
  amount : UInt64

def Outpoint.bytes (outpoint : Outpoint) : Bytes :=
  List.ofFn outpoint.txid ++ littleEndian 4 outpoint.index.toNat

def Output.bytes (output : Output) : Bytes :=
  littleEndian 8 output.value.toNat ++ serializedScript output.script

def Context.input (context : Context) : Input := context.tx.inputs[context.inputIndex]

def baseMode (hashType : UInt8) : Nat := (hashType &&& 0x1f).toNat
def anyoneCanPay (hashType : UInt8) : Bool := (hashType &&& 0x80) != 0

def zeroHash : Fin 32 → UInt8 := fun _ => 0

def prevoutsHash (hash : Hash256) (tx : Transaction) (hashType : UInt8) : Fin 32 → UInt8 :=
  if anyoneCanPay hashType then zeroHash
  else hash (tx.inputs.flatMap fun input => input.previous.bytes)

def sequenceHash (hash : Hash256) (tx : Transaction) (hashType : UInt8) : Fin 32 → UInt8 :=
  if anyoneCanPay hashType || baseMode hashType == 2 || baseMode hashType == 3 then zeroHash
  else hash (tx.inputs.flatMap fun input => littleEndian 4 input.sequence.toNat)

def outputsHash (hash : Hash256) (context : Context) (hashType : UInt8) : Fin 32 → UInt8 :=
  if baseMode hashType = 2 then zeroHash
  else if baseMode hashType = 3 then
    match context.tx.outputs[context.inputIndex.val]? with
    | some output => hash output.bytes
    | none => zeroHash
  else hash (context.tx.outputs.flatMap Output.bytes)

/-- The ten BIP143 fields, with scriptCode already chosen by executed
CODESEPARATORs. No FindAndDelete or removal of later separators is performed. -/
def preimageFields (hash : Hash256) (context : Context) (scriptCode : Bytes)
    (hashType : UInt8) : List Bytes :=
  [littleEndian 4 context.tx.version.toNat,
   List.ofFn (prevoutsHash hash context.tx hashType),
   List.ofFn (sequenceHash hash context.tx hashType),
   context.input.previous.bytes,
   serializedScript scriptCode,
   littleEndian 8 context.amount.toNat,
   littleEndian 4 context.input.sequence.toNat,
   List.ofFn (outputsHash hash context hashType),
   littleEndian 4 context.tx.locktime.toNat,
   littleEndian 4 hashType.toNat]

def preimage (hash : Hash256) (context : Context) (scriptCode : Bytes) (hashType : UInt8) : Bytes :=
  (preimageFields hash context scriptCode hashType).flatten

def digest (hash : Hash256) (context : Context) (scriptCode : Bytes) (hashType : UInt8) : Fin 32 → UInt8 :=
  hash (preimage hash context scriptCode hashType)

def digestBytes (hash : Hash256) (context : Context) (scriptCode : Bytes) (hashType : UInt8) : Bytes :=
  List.ofFn (digest hash context scriptCode hashType)

@[simp] theorem Outpoint.bytes_length (outpoint : Outpoint) : outpoint.bytes.length = 36 := by
  simp [Outpoint.bytes]

@[simp] theorem Output.bytes_length (output : Output) :
    output.bytes.length = 8 + compactWidth output.script.length + output.script.length := by
  simp [Output.bytes, serializedScript, Nat.add_assoc]

theorem prevouts_anyoneCanPay (hash : Hash256) (tx : Transaction) (hashType : UInt8)
    (flag : anyoneCanPay hashType = true) : prevoutsHash hash tx hashType = zeroHash := by
  simp [prevoutsHash, flag]

theorem prevouts_all (hash : Hash256) (tx : Transaction) (hashType : UInt8)
    (flag : anyoneCanPay hashType = false) :
    prevoutsHash hash tx hashType = hash (tx.inputs.flatMap fun input => input.previous.bytes) := by
  simp [prevoutsHash, flag]

theorem sequence_disabled (hash : Hash256) (tx : Transaction) (hashType : UInt8)
    (flag : anyoneCanPay hashType = true ∨ baseMode hashType = 2 ∨ baseMode hashType = 3) :
    sequenceHash hash tx hashType = zeroHash := by
  rcases flag with flag | flag | flag <;> simp [sequenceHash, flag]

theorem sequence_all (hash : Hash256) (tx : Transaction) (hashType : UInt8)
    (flag : anyoneCanPay hashType = false) (notNone : baseMode hashType ≠ 2) (notSingle : baseMode hashType ≠ 3) :
    sequenceHash hash tx hashType = hash (tx.inputs.flatMap fun input => littleEndian 4 input.sequence.toNat) := by
  simp [sequenceHash, flag, notNone, notSingle]

theorem outputs_none (hash : Hash256) (context : Context) (hashType : UInt8)
    (mode : baseMode hashType = 2) : outputsHash hash context hashType = zeroHash := by
  simp [outputsHash, mode]

theorem outputs_single (hash : Hash256) (context : Context) (hashType : UInt8) (output : Output)
    (mode : baseMode hashType = 3) (selected : context.tx.outputs[context.inputIndex.val]? = some output) :
    outputsHash hash context hashType = hash output.bytes := by
  simp [outputsHash, mode, selected]

/-- Witness-v0 SINGLE with no corresponding output uses the zero component;
it does not return the legacy constant-one digest. -/
theorem outputs_single_missing (hash : Hash256) (context : Context) (hashType : UInt8)
    (mode : baseMode hashType = 3) (missing : context.tx.outputs.length ≤ context.inputIndex.val) :
    outputsHash hash context hashType = zeroHash := by
  have selected : context.tx.outputs[context.inputIndex.val]? = none := by simp [missing]
  simp [outputsHash, mode, selected]

/-- Undefined base modes follow ALL's output selection. Their original byte
still remains in the final field, so the message need not equal SIGHASH_ALL. -/
theorem outputs_all (hash : Hash256) (context : Context) (hashType : UInt8)
    (notNone : baseMode hashType ≠ 2) (notSingle : baseMode hashType ≠ 3) :
    outputsHash hash context hashType = hash (context.tx.outputs.flatMap Output.bytes) := by
  simp [outputsHash, notNone, notSingle]

theorem preimage_length (hash : Hash256) (context : Context) (scriptCode : Bytes) (hashType : UInt8) :
    (preimage hash context scriptCode hashType).length = 156 + compactWidth scriptCode.length + scriptCode.length := by
  simp [preimage, preimageFields, serializedScript, Nat.add_assoc]
  omega

/-- Drop the four fixed fields before scriptCode. The exact caller-supplied
script suffix is retained, including every later separator and pushed byte. -/
theorem preimage_drop_prefix (hash : Hash256) (context : Context) (scriptCode : Bytes) (hashType : UInt8) :
    (preimage hash context scriptCode hashType).drop 104 =
      serializedScript scriptCode ++ littleEndian 8 context.amount.toNat ++
      littleEndian 4 context.input.sequence.toNat ++ List.ofFn (outputsHash hash context hashType) ++
      littleEndian 4 context.tx.locktime.toNat ++ littleEndian 4 hashType.toNat := by
  simp [preimage, preimageFields, Outpoint.bytes, List.drop_append, List.append_assoc]

theorem preimage_script (hash : Hash256) (context : Context) (scriptCode : Bytes) (hashType : UInt8) :
    ((preimage hash context scriptCode hashType).drop (104 + compactWidth scriptCode.length)).take scriptCode.length =
      scriptCode := by
  rw [← List.drop_drop, preimage_drop_prefix]
  simp [serializedScript, List.append_assoc]

/-- Recover the input value from the fixed eight-byte field for every mode. -/
theorem preimage_amount (hash : Hash256) (context : Context) (scriptCode : Bytes) (hashType : UInt8) :
    readLittleEndian (((preimage hash context scriptCode hashType).drop
      (104 + compactWidth scriptCode.length + scriptCode.length)).take 8) = context.amount.toNat := by
  have fits : context.amount.toNat < 256 ^ 8 := by
    have bound := context.amount.toNat_lt
    norm_num at *
    exact bound
  have recover := readLittleEndian_encode 8 context.amount.toNat fits
  have dropped : (compactSize scriptCode.length).drop (compactWidth scriptCode.length + scriptCode.length) = [] := by
    apply List.drop_eq_nil_of_le
    simp
  rw [Nat.add_assoc, ← List.drop_drop, preimage_drop_prefix]
  simp [serializedScript, List.drop_append, List.append_assoc, dropped, recover]

/-- Recover the entire original hash-type byte from the four-byte final field,
including bits that do not affect component selection. -/
theorem preimage_hashType (hash : Hash256) (context : Context) (scriptCode : Bytes) (hashType : UInt8) :
    readLittleEndian (((preimage hash context scriptCode hashType).reverse.take 4).reverse) = hashType.toNat := by
  have fits : hashType.toNat < 256 ^ 4 := by
    have bound := hashType.toNat_lt
    norm_num at *
    omega
  have recover := readLittleEndian_encode 4 hashType.toNat fits
  simpa [preimage, preimageFields, List.reverse_append, List.take_append, List.append_assoc] using recover

theorem hashType_of_preimage_eq {hash hash' : Hash256} {context context' : Context}
    {scriptCode scriptCode' : Bytes} {hashType hashType' : UInt8}
    (same : preimage hash context scriptCode hashType = preimage hash' context' scriptCode' hashType') :
    hashType = hashType' := by
  have encoded := congrArg (fun bytes : Bytes => readLittleEndian ((bytes.reverse.take 4).reverse)) same
  rw [preimage_hashType, preimage_hashType] at encoded
  exact UInt8.toNat_inj.mp encoded

@[simp] theorem digestBytes_length (hash : Hash256) (context : Context) (scriptCode : Bytes) (hashType : UInt8) :
    (digestBytes hash context scriptCode hashType).length = 32 := by
  simp [digestBytes]

end PQSBImprove.Sighash
