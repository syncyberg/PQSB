/- Concrete secp256k1 verification and the remaining hash/transaction interfaces. -/
module
public import PQSBImprove.Curve.Cardinality
public import PQSBImprove.Curve.DecodeProofs
public import PQSBImprove.ECDSA.TransactionVerifier

@[expose] public section
namespace PQSBImprove.Curve
open Selection Encoding

theorem scalar_smul_eq (scalar : ZMod scalarOrder) (point : Point) :
    scalar • point = scalar.val • point := rfl

/-- Every point has a unique scalar representation under the standard generator.
This is an algebraic existence result, not a discrete-log algorithm. -/
theorem generator_smul_bijective :
    Function.Bijective (fun scalar : ZMod scalarOrder => scalar • generator) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · exact PQSB.smul_gen_injective generator_ne_zero
  · rw [ZMod.card, point_card_eq_scalarOrder]

/-- ECDSA over the concrete affine curve, using its proved scalar action. -/
def verify (point : Point) (message r s : ZMod scalarOrder) : Bool :=
  ECDSA.verify generator xcoord point message r s

theorem verify_iff_ecv (point : Point) (message r s : ZMod scalarOrder) :
    verify point message r s = true ↔ PQSB.ECV generator xcoord point message r s :=
  ECDSA.verify_iff_ECV generator xcoord point message r s

/-- High-S normalization is valid for the actual coordinate map. This theorem
does not alter the original signature bytes used by the DER length proofs. -/
theorem verify_normalizeS (point : Point) (message r s : ZMod scalarOrder) :
    verify point message r (ECDSA.normalizeS s) = verify point message r s :=
  ECDSA.verify_normalizeS generator xcoord xcoord_neg point message r s

/-- Only the hashes and transaction context remain caller-supplied. The group,
generator, coordinate map, and checked point decoder are fixed here. -/
def environment (hash160 : Bool → Bytes → Fin 20 → UInt8)
    (hash256 : Sighash.Hash256) (transaction : Sighash.Context) : ECDSA.Environment Point :=
  ⟨generator, xcoord, decodePoint, hash160, hash256, transaction⟩

theorem environment_verify_iff (hash160 : Bool → Bytes → Fin 20 → UInt8)
    (hash256 : Sighash.Hash256) (transaction : Sighash.Context)
    (context : Bytes) (signature : Signature) (key : PublicKey) :
    (environment hash160 hash256 transaction).verify context signature key = true ↔
      ∃ point, decodePoint key = some point ∧
        PQSB.ECV generator xcoord point
          ((environment hash160 hash256 transaction).message context signature.hashType)
          signature.r signature.s :=
  (environment hash160 hash256 transaction).verify_iff context signature key

theorem environment_verify_coordinates (hash160 : Bool → Bytes → Fin 20 → UInt8)
    (hash256 : Sighash.Hash256) (transaction : Sighash.Context)
    {context : Bytes} {signature : Signature} {key : PublicKey}
    (accepted : (environment hash160 hash256 transaction).verify context signature key = true) :
    ∃ point encoded, decodePoint key = some point ∧
      decodeCoordinates key = some encoded ∧ encoded.Valid ∧ encoded.Matches key ∧
      coordinates point = some ((encoded.x : Fp), (encoded.y : Fp)) ∧ point ≠ 0 ∧
      PQSB.ECV generator xcoord point
        ((environment hash160 hash256 transaction).message context signature.hashType)
        signature.r signature.s := by
  obtain ⟨point, decoded, ecv⟩ := (environment_verify_iff _ _ _ _ _ _).mp accepted
  obtain ⟨encoded, raw, valid, matching, coords, nonzero⟩ := decodePoint_sound decoded
  exact ⟨point, encoded, decoded, raw, valid, matching, coords, nonzero, ecv⟩

end PQSBImprove.Curve
