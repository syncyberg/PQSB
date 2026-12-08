/- Fixed-width integers and CompactSize for witness-v0 transaction messages. -/
module
public import PQSBImprove.Encoding.BigEndian

@[expose] public section
namespace PQSBImprove.Sighash
open Selection

/-- Serialize the low `width` bytes, least significant byte first. -/
def littleEndian : Nat → Nat → Bytes
  | 0, _ => []
  | width + 1, value => UInt8.ofNat value :: littleEndian width (value / 256)

def readLittleEndian : Bytes → Nat
  | [] => 0
  | byte :: rest => byte.toNat + 256 * readLittleEndian rest

@[simp] theorem littleEndian_length (width value : Nat) :
    (littleEndian width value).length = width := by
  induction width generalizing value with
  | zero => rfl
  | succ width ih => simp [littleEndian, ih]

/-- The numeric interpretation is exact whenever the value fits its field. -/
theorem readLittleEndian_encode (width value : Nat) (fits : value < 256 ^ width) :
    readLittleEndian (littleEndian width value) = value := by
  induction width generalizing value with
  | zero =>
    simp only [pow_zero] at fits
    have : value = 0 := by omega
    simp [littleEndian, readLittleEndian, this]
  | succ width ih =>
    have quotient : value / 256 < 256 ^ width := by
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 256)).2
      simpa [pow_succ] using fits
    simp only [littleEndian, readLittleEndian, ih _ quotient, UInt8.toNat_ofNat']
    omega

theorem littleEndian_injective {width a b : Nat} (ha : a < 256 ^ width) (hb : b < 256 ^ width)
    (same : littleEndian width a = littleEndian width b) : a = b := by
  have := congrArg readLittleEndian same
  simpa [readLittleEndian_encode width a ha, readLittleEndian_encode width b hb] using this

/-- Bitcoin CompactSize. Exact interpretation requires `value < 2^64`.
The serializer does not validate transaction or consensus resource limits. -/
def compactSize (value : Nat) : Bytes :=
  if value < 253 then [UInt8.ofNat value]
  else if value < 65536 then 253 :: littleEndian 2 value
  else if value < 4294967296 then 254 :: littleEndian 4 value
  else 255 :: littleEndian 8 value

def compactWidth (value : Nat) : Nat :=
  if value < 253 then 1 else if value < 65536 then 3 else if value < 4294967296 then 5 else 9

@[simp] theorem compactSize_length (value : Nat) : (compactSize value).length = compactWidth value := by
  unfold compactSize compactWidth
  split <;> simp_all
  split <;> simp_all
  split <;> simp_all

/-- Decode a serialized CompactSize prefix, retaining the remaining bytes.
This helper is used to prove serialization recovery, not as a transaction parser. -/
def readCompactSize : Bytes → Option (Nat × Bytes)
  | [] => none
  | byte :: rest =>
      if byte.toNat < 253 then some (byte.toNat, rest)
      else
        let width := if byte = 253 then 2 else if byte = 254 then 4 else 8
        if width ≤ rest.length then
          some (readLittleEndian (rest.take width), rest.drop width)
        else none

theorem readCompactSize_append (value : Nat) (rest : Bytes) (fits : value < 2 ^ 64) :
    readCompactSize (compactSize value ++ rest) = some (value, rest) := by
  unfold compactSize
  split
  next small =>
    have byte : (UInt8.ofNat value).toNat = value := by
      simp [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega : value < 256)]
    simp [readCompactSize, byte, small]
  next =>
    split
    next small =>
      have recover := readLittleEndian_encode 2 value (by norm_num; exact small)
      simp [readCompactSize, recover]
    next =>
      split
      next small =>
        have recover := readLittleEndian_encode 4 value (by norm_num; exact small)
        simp [readCompactSize, recover]
      next =>
        have recover := readLittleEndian_encode 8 value (by norm_num at *; exact fits)
        simp [readCompactSize, recover]

theorem compactSize_injective {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (same : compactSize a = compactSize b) : a = b := by
  have recovered := congrArg readCompactSize same
  have left := readCompactSize_append a [] ha
  have right := readCompactSize_append b [] hb
  simp only [List.append_nil] at left right
  rw [left, right] at recovered
  exact congrArg Prod.fst (Option.some.inj recovered)

def serializedScript (script : Bytes) : Bytes := compactSize script.length ++ script

theorem serializedScript_recover (script : Bytes) (fits : script.length < 2 ^ 64) :
    readCompactSize (serializedScript script) = some (script.length, script) :=
  readCompactSize_append script.length script fits

end PQSBImprove.Sighash
