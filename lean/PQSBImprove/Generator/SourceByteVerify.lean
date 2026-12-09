/- Exact source DER, compressed point decoding and integer verification,
composed with the reference byte ECDSA backend. The equality is for arbitrary
signature bytes and the actual 33-byte compressed-key domain, including
rejection. Hash-type bytes remain unrestricted. Hash algorithms are shared
parameters; Python indexing/arithmetic/VM execution is not asserted here. -/
import PQSBImprove.Generator.SourceDER
import PQSBImprove.Curve.SourceCompressedDecode
import PQSBImprove.Curve.SourceIntegerVerify

namespace PQSBImprove.Generator.SourceByteVerify
open Selection Encoding Curve

/-- Source parse_der numeric output and decompress feed the literal integer
verifier. The message callback uses the exact returned hash-type byte. -/
def verify (message : UInt8 → Nat) (signature pub : Bytes) : Bool :=
  match SourceDER.parseDER signature with
  | none => false
  | some (r, s, hashType) =>
      SourceIntegerVerify.verify (SourceCompressedDecode.decompress pub)
        (message hashType : Int) (r : Int) (s : Int)

theorem range_iff (signature : Signature) :
    SourceIntegerVerify.InRange (signature.r : Int) (signature.s : Int) ↔ signature.InRange := by
  unfold SourceIntegerVerify.InRange Signature.InRange
  omega

theorem parsed (message : UInt8 → Nat) {signature pub : Bytes} {decoded : Signature}
    (returned : SourceDER.parse signature = some decoded) :
    verify message signature pub = SourceIntegerVerify.verify (SourceCompressedDecode.decompress pub)
      (message decoded.hashType : Int) (decoded.r : Int) (decoded.s : Int) := by
  simp only [verify, SourceDER.parseDER, returned, Option.map_some]

/-- Successful source integer verification exposes the same point and
bounded canonical signature; the parser limit is derived from this range. -/
theorem verify_iff (message : UInt8 → Nat) (signature pub : Bytes) :
    verify message signature pub = true ↔ ∃ decoded value,
      SourceDER.parse signature = some decoded ∧
      SourceCompressedDecode.decompress pub = some value ∧ decoded.InRange ∧
      Curve.verify (SourceIntegerMul.point (some value))
        (message decoded.hashType : ZMod scalarOrder) decoded.r decoded.s = true := by
  cases parsedSig : SourceDER.parse signature with
  | none => simp [verify, SourceDER.parseDER, parsedSig]
  | some decoded =>
      rw [parsed message parsedSig]
      cases parsedKey : SourceCompressedDecode.decompress pub with
      | none => simp [SourceIntegerVerify.verify]
      | some value =>
          have valid := (SourceCompressedDecode.decompress_sound parsedKey).2.choose_spec.2.2.2.2.1
          rw [SourceIntegerVerify.verify_eq _ _ _ _ valid]
          simp only [range_iff, Int.cast_natCast]
          by_cases range : decoded.InRange <;> simp [range]

/-- The concrete reference transaction verifier equals the source parser,
compressed lift and integer arithmetic pipeline on every signature byte list.
The source's absent DER cap is discharged by the actual scalar guard. -/
theorem environment_eq (hash160 : Bool → Bytes → Fin 20 → UInt8)
    (hash256 : Sighash.Hash256) (transaction : Sighash.Context)
    (context signature pub : Bytes) (compressed : pub.length = 33) :
    verify ((Curve.environment hash160 hash256 transaction).messageNat context) signature pub =
      (Curve.environment hash160 hash256 transaction).backend.verifyBytes context signature pub := by
  apply Bool.eq_iff_iff.mpr
  rw [verify_iff, Backend.verify_iff]
  constructor
  · rintro ⟨decoded, value, parsedSig, parsedKey, range, accepted⟩
    obtain ⟨_, key, keyParsed, _, _, _, _, point⟩ := SourceCompressedDecode.decompress_sound parsedKey
    refine ⟨decoded, key, SourceDER.reference_of_range parsedSig range, keyParsed, range, ?_⟩
    simpa only [ECDSA.Environment.backend, Curve.environment, ECDSA.Environment.verify,
      point, Option.bind_some, ECDSA.Environment.message, Curve.verify] using accepted
  · rintro ⟨decoded, key, parsedSig, keyParsed, range, accepted⟩
    have pointEq := SourceCompressedDecode.decompress_point pub compressed
    rw [keyParsed, Option.bind_some] at pointEq
    cases parsedKey : SourceCompressedDecode.decompress pub with
    | none =>
        rw [parsedKey, Option.map_none] at pointEq
        simp only [ECDSA.Environment.backend, Curve.environment, ECDSA.Environment.verify,
          ← pointEq] at accepted
        contradiction
    | some value =>
        rw [parsedKey, Option.map_some] at pointEq
        refine ⟨decoded, value, SourceDER.source_of_reference parsedSig, rfl, range, ?_⟩
        simpa only [ECDSA.Environment.backend, Curve.environment, ECDSA.Environment.verify,
          ← pointEq, ECDSA.Environment.message, Curve.verify] using accepted

end PQSBImprove.Generator.SourceByteVerify
