/- Successful ordinary RFC6979/ECDSA signing to the exact source-shaped DER
and compressed-public-key bytes. The point, its valid coordinates, scalar
ranges and parser facts are derived rather than supplied. Verification uses
the same concrete secp256k1 point and message, with a BIP143 specialization.

These are finite successful executions of the Lean HMAC/SHA/signing model.
The source scalar-multiplication algorithm, native Python/hashlib extraction,
and termination of an unbounded RFC6979 loop are not asserted here. -/
import PQSBImprove.Generator.RFC6979
import PQSBImprove.Generator.SourceSerialization
import PQSBImprove.Generator.IncrementalSigningHash

namespace PQSBImprove.Generator.OrdinarySignature
open Selection Encoding Curve

/-- Extract canonical integer representatives from the computed affine
point. Infinity has no compressed public-key encoding. -/
def affine (point : Curve.Point) : Option Curve.Coordinates :=
  match point with
  | .zero => none
  | .some x y _ => some ⟨x.val, y.val⟩

def publicPoint (secret : Nat) : Curve.Point :=
  (secret : ZMod scalarOrder) • Curve.generator

def publicKey (secret : Nat) : Option PublicKey :=
  (affine (publicPoint secret)).map SourceSerialization.compressed

theorem publicPoint_ne_zero {secret : Nat} (range : 0 < secret ∧ secret < scalarOrder) :
    publicPoint secret ≠ 0 := by
  intro zero
  apply ECDSA.cast_ne_zero_of_range range
  apply Curve.generator_smul_bijective.1
  exact zero.trans (zero_smul (ZMod scalarOrder) Curve.generator).symm

theorem affine_sound {point : Curve.Point} {encoded : Curve.Coordinates}
    (found : affine point = some encoded) :
    ∃ valid : encoded.Valid, Curve.ofCoordinates encoded.x encoded.y valid.2.2 = point := by
  cases point with
  | zero => contradiction
  | some x y valid =>
    cases found
    have equation : y.val ^ 2 % fieldPrime = (x.val ^ 3 + 7) % fieldPrime :=
      (ZMod.natCast_eq_natCast_iff' _ _ fieldPrime).mp (by
        simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat, ZMod.natCast_zmod_val] using
          (Curve.nonsingular_iff x y).mp valid)
    refine ⟨⟨x.val_lt, y.val_lt, equation⟩, ?_⟩
    simp only [Curve.ofCoordinates, ZMod.natCast_zmod_val]

theorem affine_present {point : Curve.Point} (nonzero : point ≠ 0) :
    ∃ encoded, affine point = some encoded := by
  cases point with
  | zero => exact False.elim (nonzero rfl)
  | some x y valid => exact ⟨⟨x.val, y.val⟩, rfl⟩

/-- The secret range alone supplies the public point and all compressed
encoding premises. No public-key decoding hypothesis is required. -/
theorem publicKey_present {secret : Nat} (range : 0 < secret ∧ secret < scalarOrder) :
    ∃ encoded key, affine (publicPoint secret) = some encoded ∧ encoded.Valid ∧
      key = SourceSerialization.compressed encoded ∧ publicKey secret = some key ∧
      parsePublicKey key.bytes = some key ∧ Curve.decodePoint key = some (publicPoint secret) ∧
      key.bytes.length = 33 := by
  obtain ⟨encoded, found⟩ := affine_present (publicPoint_ne_zero range)
  obtain ⟨valid, exactPoint⟩ := affine_sound found
  refine ⟨encoded, SourceSerialization.compressed encoded, found, valid, rfl, ?_,
    SourceSerialization.compressed_parsed encoded, ?_, SourceSerialization.compressed_length encoded⟩
  · simp only [publicKey, found, Option.map_some]
  · rw [SourceSerialization.compressed_decoded encoded valid, exactPoint]

/-- Literal source order: successful ordinary scalar signing, DER encoding
with its hash-type byte, and compressed encoding of the same secret key. -/
def sign (fuel secret message : Nat) (hashType : UInt8 := 1) : Option (Bytes × Bytes) := do
  let scalars ← RFC6979.concreteSign fuel secret message
  let key ← publicKey secret
  pure ((SourceSerialization.signature scalars.1 scalars.2 hashType).bytes, key.bytes)

/-- Serialization introduces no extra failure after successful scalar
signing for a valid secret. The returned key is the computed point's exact
compressed encoding. -/
theorem sign_of_scalars {fuel secret message r s : Nat} (hashType : UInt8)
    (range : 0 < secret ∧ secret < scalarOrder)
    (returned : RFC6979.concreteSign fuel secret message = some (r, s)) :
    ∃ encoded, affine (publicPoint secret) = some encoded ∧ encoded.Valid ∧
      sign fuel secret message hashType = some
        ((SourceSerialization.signature r s hashType).bytes, (SourceSerialization.compressed encoded).bytes) := by
  obtain ⟨encoded, key, point, valid, rfl, keyEq, _, _, _⟩ := publicKey_present range
  refine ⟨encoded, point, valid, ?_⟩
  unfold sign
  rw [returned, keyEq]
  rfl

/-- Every returned byte pair is the exact source encoder applied to the
successful scalar pair and the public point computed from that secret. -/
theorem sign_explicit {fuel secret message : Nat} {hashType : UInt8} {signature pub : Bytes}
    (range : 0 < secret ∧ secret < scalarOrder)
    (returned : sign fuel secret message hashType = some (signature, pub)) :
    ∃ r s encoded key,
      RFC6979.concreteSign fuel secret message = some (r, s) ∧
      affine (publicPoint secret) = some encoded ∧ encoded.Valid ∧
      key = SourceSerialization.compressed encoded ∧ publicKey secret = some key ∧
      signature = (SourceSerialization.signature r s hashType).bytes ∧ pub = key.bytes ∧
      parsePublicKey pub = some key ∧ Curve.decodePoint key = some (publicPoint secret) ∧ pub.length = 33 := by
  obtain ⟨encoded, key, point, valid, compressed, keyEq, parsed, decoded, length⟩ := publicKey_present range
  unfold sign at returned
  cases scalarEq : RFC6979.concreteSign fuel secret message with
  | none =>
    rw [scalarEq] at returned
    change none = some (signature, pub) at returned
    contradiction
  | some scalars =>
    rcases scalars with ⟨r, s⟩
    rw [scalarEq, keyEq] at returned
    have pairEq : ((SourceSerialization.signature r s hashType).bytes, key.bytes) = (signature, pub) := Option.some.inj returned
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj pairEq
    exact ⟨r, s, encoded, key, rfl, point, valid, compressed, keyEq, rfl, rfl, parsed, decoded, length⟩

/-- Strict parsers, scalar bounds and concrete ECDSA acceptance all follow
from the successful signing result. The message is retained exactly. -/
theorem sign_correct {fuel secret message : Nat} {hashType : UInt8} {signature pub : Bytes}
    (range : 0 < secret ∧ secret < scalarOrder)
    (returned : sign fuel secret message hashType = some (signature, pub)) :
    ∃ parsed key, parseSignature signature = some parsed ∧ parsePublicKey pub = some key ∧
      parsed.InRange ∧ parsed.hashType = hashType ∧
      Curve.decodePoint key = some (publicPoint secret) ∧
      Curve.verify (publicPoint secret) message parsed.r parsed.s = true ∧ pub.length = 33 := by
  obtain ⟨r, s, encoded, key, scalarEq, _, _, _, _, rfl, rfl, parsed, decoded, length⟩ := sign_explicit range returned
  obtain ⟨rPositive, rBound, sPositive, sBound, verified⟩ := RFC6979.concreteSign_correct fuel secret message range scalarEq
  refine ⟨SourceSerialization.signature r s hashType, key,
    SourceSerialization.signature_parsed rPositive sPositive rBound sBound hashType, parsed,
    SourceSerialization.signature_inRange rPositive sPositive rBound sBound hashType, rfl, decoded, ?_, length⟩
  rw [(SourceSerialization.signature_values r s hashType).1, (SourceSerialization.signature_values r s hashType).2]
  exact verified

/-- The successful ordinary signature and public key fit the exact strict
DER envelope and compressed-key sizes used by the script witness. -/
theorem sign_lengths {fuel secret message : Nat} {hashType : UInt8} {signature pub : Bytes}
    (range : 0 < secret ∧ secret < scalarOrder)
    (returned : sign fuel secret message hashType = some (signature, pub)) :
    9 ≤ signature.length ∧ signature.length ≤ 73 ∧ pub.length = 33 := by
  obtain ⟨r, s, encoded, key, scalarEq, _, _, _, _, rfl, rfl, _, _, length⟩ := sign_explicit range returned
  obtain ⟨rPositive, rBound, sPositive, sBound, _⟩ := RFC6979.concreteSign_correct fuel secret message range scalarEq
  rw [SourceSerialization.signature_bytes_length]
  have rLower := PQSB.derLen_pos r
  have sLower := PQSB.derLen_pos s
  have rUpper := PQSB.derLen_le_33 (show scalarOrder ≤ 2 ^ 256 by decide +kernel) r rPositive rBound
  have sUpper := PQSB.derLen_le_33 (show scalarOrder ≤ 2 ^ 256 by decide +kernel) s sPositive sBound
  exact ⟨by omega, by omega, length⟩

/-- Bind ordinary signing to the exact BIP143 digest used by the concrete
byte verifier. This theorem also allows a fixed hash implementation as an
explicit parameter, without any randomness assumption. -/
def signTransaction (hash : Sighash.Hash256) (context : Sighash.Context) (script : Bytes)
    (fuel secret : Nat) (hashType : UInt8 := 1) : Option (Bytes × Bytes) :=
  sign fuel secret (unsigned (Sighash.digestBytes hash context script hashType)) hashType

theorem transaction_verified (hash160 : Bool → Bytes → Fin 20 → UInt8)
    (hash : Sighash.Hash256) (context : Sighash.Context) (script : Bytes)
    {fuel secret : Nat} {hashType : UInt8} {signature pub : Bytes}
    (range : 0 < secret ∧ secret < scalarOrder)
    (returned : signTransaction hash context script fuel secret hashType = some (signature, pub)) :
    (Curve.environment hash160 hash context).backend.verifyBytes script signature pub = true := by
  obtain ⟨parsed, key, signatureParsed, keyParsed, bounded, typeEq, decoded, checked, _⟩ := sign_correct range returned
  apply ((Curve.environment hash160 hash context).backend.verify_iff script signature pub).mpr
  refine ⟨parsed, key, signatureParsed, keyParsed, bounded, ?_⟩
  change (Curve.environment hash160 hash context).verify script parsed key = true
  simp only [ECDSA.Environment.verify, Curve.environment, decoded]
  change Curve.verify (publicPoint secret)
    ((Curve.environment hash160 hash context).message script parsed.hashType) parsed.r parsed.s = true
  rw [typeEq]
  exact checked

/-- Concrete SHA256d and the actual checked point decoder are fixed here. -/
theorem concrete_transaction_verified (context : Sighash.Context) (script : Bytes)
    {fuel secret : Nat} {hashType : UInt8} {signature pub : Bytes}
    (range : 0 < secret ∧ secret < scalarOrder)
    (returned : signTransaction Hash.hash256 context script fuel secret hashType = some (signature, pub)) :
    (Curve.environment Hash.scriptHash Hash.hash256 context).backend.verifyBytes script signature pub = true :=
  transaction_verified Hash.scriptHash Hash.hash256 context script range returned

/-- The prefix-copy compression implementation signs exactly the same
SIGHASH_ALL digest as the verifier after sequence/locktime mutation. -/
theorem incremental_verified (context : Sighash.Context) (sequence locktime : UInt32) (script : Bytes)
    {fuel secret : Nat} {signature pub : Bytes}
    (range : 0 < secret ∧ secret < scalarOrder)
    (returned : sign fuel secret (unsigned (List.ofFn (IncrementalSigningHash.digest context sequence locktime script))) 1 =
      some (signature, pub)) :
    (Curve.environment Hash.scriptHash Hash.hash256 (context.withNonce sequence locktime)).backend.verifyBytes script signature pub = true := by
  apply concrete_transaction_verified (context.withNonce sequence locktime) script range
  simpa only [signTransaction, Sighash.digestBytes, Sighash.digest, IncrementalSigningHash.digest_eq] using returned

end PQSBImprove.Generator.OrdinarySignature
