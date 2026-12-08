/- Numeric serialization used by the pinned qsb2/ecc.py witness builder.
The independent source-shaped integer encoder emits the shortest unsigned
big-endian payload and conditionally prefixes its sign byte. Its parser and
numeric correspondence are proved below. Coordinate compression retains an
explicit valid-coordinate input; Python integers, scalar multiplication,
RFC6979 and native runtime extraction are not asserted by this module. -/
module
public import PQSBImprove.Generator.ReferenceKeys
public import PQSBImprove.Curve.DecodeProofs

@[expose] public section
namespace PQSBImprove.Generator.SourceSerialization
open Selection Encoding ReferenceKeys

/-- `max 1 ((bit_length + 7) // 8)` in the source's integer serializer. -/
def unsignedWidth (value : Nat) : Nat := max 1 ((Nat.size value + 7) / 8)

theorem unsignedWidth_pos (value : Nat) : 0 < unsignedWidth value := by
  unfold unsignedWidth
  omega

theorem unsignedWidth_fits (value : Nat) : value < 256 ^ unsignedWidth value := by
  rw [pow256, ← Nat.size_le]
  unfold unsignedWidth
  omega

theorem unsignedWidth_minimal (value : Nat) (long : 1 < unsignedWidth value) :
    256 ^ (unsignedWidth value - 1) ≤ value := by
  rw [pow256, ← Nat.lt_size]
  unfold unsignedWidth at *
  omega

def unsignedBytes (value : Nat) : Bytes := bigEndian (unsignedWidth value) value

/-- Source `der_int`: add a zero only when the first byte's sign bit is set. -/
def integer (value : Nat) : Bytes :=
  let bytes := unsignedBytes value
  if 128 ≤ (bytes.headD 0).toNat then 0 :: bytes else bytes

theorem unsignedBytes_nonempty (value : Nat) : unsignedBytes value ≠ [] := by
  have positive := unsignedWidth_pos value
  intro empty
  have length := bigEndian_length (unsignedWidth value) value
  change (unsignedBytes value).length = unsignedWidth value at length
  rw [empty] at length
  simp only [List.length_nil] at length
  omega

theorem unsignedBytes_value (value : Nat) : unsigned (unsignedBytes value) = value :=
  bigEndian_value _ _ (unsignedWidth_fits value)

theorem unsignedBytes_head_nonzero {value : Nat} {head : UInt8} {tail : Bytes}
    (bytes : unsignedBytes value = head :: tail) (long : tail ≠ []) : head ≠ 0 := by
  have width : unsignedWidth value = tail.length + 1 := by
    have length := congrArg List.length bytes
    simpa only [unsignedBytes, bigEndian_length, List.length_cons] using length
  have lower := unsignedWidth_minimal value (by rw [width]; have := List.length_pos_iff.mpr long; omega)
  have parsed := unsignedBytes_value value
  rw [bytes, unsigned] at parsed
  intro zero
  rw [zero, UInt8.toNat_zero, zero_mul, zero_add] at parsed
  have upper := unsigned_lt tail
  rw [width] at lower
  simp only [Nat.add_sub_cancel] at lower
  omega

theorem integer_value (value : Nat) : unsigned (integer value) = value := by
  dsimp only [integer]
  split
  · simp only [unsigned, UInt8.toNat_zero, zero_mul, zero_add, unsignedBytes_value]
  · exact unsignedBytes_value value

theorem integer_canonical (value : Nat) : canonical (integer value) = true := by
  have nonempty := unsignedBytes_nonempty value
  cases bytes : unsignedBytes value with
  | nil => exact False.elim (nonempty bytes)
  | cons head tail =>
    simp only [integer, bytes, List.headD_cons]
    split
    next high => simp only [canonical, UInt8.toNat_zero, Nat.zero_lt_succ, decide_true,
      Bool.true_and, decide_eq_true_eq]; exact Or.inr high
    next low =>
      cases tail with
      | nil => simp [canonical, show head.toNat < 128 by omega]
      | cons next tail =>
        have headNonzero := unsignedBytes_head_nonzero bytes (by simp)
        simp [canonical, show head.toNat < 128 by omega, headNonzero]

theorem integer_length (value : Nat) : (integer value).length = PQSB.derLen value := by
  have length := canonical_derLen (integer_canonical value)
  rw [integer_value] at length
  exact length.symm

/-- Exact integer/body/header order of ecc.der, including its hash-type byte. -/
def signature (r s : Nat) (hashType : UInt8 := 1) : Signature :=
  ⟨integer r, integer s, hashType⟩

theorem signature_values (r s : Nat) (hashType : UInt8) :
    (signature r s hashType).r = r ∧ (signature r s hashType).s = s :=
  ⟨integer_value r, integer_value s⟩

theorem signature_bytes_length (r s : Nat) (hashType : UInt8) :
    (signature r s hashType).bytes.length = PQSB.derLen r + PQSB.derLen s + 7 := by
  rw [ReferenceKeys.signature_length]
  simp only [signature, integer_length]

theorem signature_parsed {r s : Nat} (rPositive : 0 < r) (sPositive : 0 < s)
    (rBound : r < scalarOrder) (sBound : s < scalarOrder) (hashType : UInt8) :
    parseSignature (signature r s hashType).bytes = some (signature r s hashType) := by
  have rMax := PQSB.derLen_le_33 (show scalarOrder ≤ 2 ^ 256 by decide +kernel) r rPositive rBound
  have sMax := PQSB.derLen_le_33 (show scalarOrder ≤ 2 ^ 256 by decide +kernel) s sPositive sBound
  apply ReferenceKeys.parseSignature_bytes _ (integer_canonical r) (integer_canonical s)
  · simp only [signature, integer_length]
    have := PQSB.derLen_pos r
    have := PQSB.derLen_pos s
    omega
  · simpa only [signature, integer_length] using (show PQSB.derLen r + PQSB.derLen s + 7 ≤ 73 by omega)

theorem signature_inRange {r s : Nat} (rPositive : 0 < r) (sPositive : 0 < s)
    (rBound : r < scalarOrder) (sBound : s < scalarOrder) (hashType : UInt8) :
    (signature r s hashType).InRange := by
  unfold Signature.InRange
  rw [(signature_values r s hashType).1, (signature_values r s hashType).2]
  exact ⟨rPositive, rBound, sPositive, sBound⟩

/-- Source `compress`: one parity byte and exactly 32 big-endian x bytes. -/
def compressed (point : Curve.Coordinates) : PublicKey :=
  ⟨UInt8.ofNat (2 + point.y % 2), bigEndian 32 point.x, none⟩

theorem compressed_header (point : Curve.Coordinates) :
    (compressed point).header = 2 ∨ (compressed point).header = 3 := by
  have parity := Nat.mod_lt point.y (by decide : 0 < 2)
  rcases (show point.y % 2 = 0 ∨ point.y % 2 = 1 by omega) with even | odd
  · left; simp [compressed, even]
  · right; simp [compressed, odd]

theorem compressed_length (point : Curve.Coordinates) : (compressed point).bytes.length = 33 := by
  simp [compressed, PublicKey.bytes]

theorem compressed_parsed (point : Curve.Coordinates) :
    parsePublicKey (compressed point).bytes = some (compressed point) := by
  have header := compressed_header point
  simp only [PublicKey.bytes, compressed, Option.toList_none, List.flatten_nil,
    List.append_nil, parsePublicKey, bigEndian_length]
  simp only [compressed] at header
  rw [ite_eq_left header]
  rfl

theorem compressed_matches (point : Curve.Coordinates) (valid : point.Valid) :
    point.Matches (compressed point) := by
  refine ⟨⟨bigEndian_length _ _, compressed_header point⟩, ?_, ?_⟩
  · exact (bigEndian_value 32 point.x (valid.1.trans_le (by decide +kernel))).symm
  · change point.y % 2 = (UInt8.ofNat (2 + point.y % 2)).toNat % 2
    have bounded : 2 + point.y % 2 < 2 ^ 8 := by omega
    rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt bounded]
    omega

theorem compressed_decoded (point : Curve.Coordinates) (valid : point.Valid) :
    Curve.decodePoint (compressed point) =
      some (Curve.ofCoordinates point.x point.y valid.2.2) :=
  Curve.decodePoint_complete valid (compressed_matches point valid)

end PQSBImprove.Generator.SourceSerialization
