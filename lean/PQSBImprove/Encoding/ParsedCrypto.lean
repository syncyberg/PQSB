/- Concrete parsing and scalar bounds around the remaining cryptographic backend. -/
module
public import PQSBImprove.Encoding.DER

@[expose] public section
namespace PQSBImprove.Encoding
open Selection

-- Keep the upstream finite set symbolic; evaluating its secp256k1-sized range
-- is unnecessary. This changes elaborator reduction only, not kernel checking.
attribute [local irreducible] PQSB.pairsD

def scalarOrder : Nat := 0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141

def Signature.InRange (signature : Signature) : Prop :=
  0 < signature.r ∧ signature.r < scalarOrder ∧ 0 < signature.s ∧ signature.s < scalarOrder

instance (signature : Signature) : Decidable signature.InRange := by
  unfold Signature.InRange
  infer_instance

/-- The hash has a fixed-width result. The remaining verifier receives parsed
envelopes and bounded scalars, including the original unrestricted hash-type byte.
Curve decoding, transaction digest computation, and ECDSA remain unverified here. -/
structure Backend where
  hash : Bool → Bytes → Fin 20 → UInt8
  verify : Bytes → Signature → PublicKey → Bool

def Backend.verifyBytes (backend : Backend) (context signature pub : Bytes) : Bool :=
  match parseSignature signature, parsePublicKey pub with
  | some decoded, some key => if decoded.InRange then backend.verify context decoded key else false
  | _, _ => false

def Backend.crypto (backend : Backend) : Segwit.Crypto :=
  ⟨fun mode bytes => List.ofFn (backend.hash mode bytes), backend.verifyBytes⟩

def Verified (backend : Backend) (context signature pub : Bytes) : Prop :=
  ∃ decoded key, parseSignature signature = some decoded ∧ parsePublicKey pub = some key ∧
    decoded.InRange ∧ backend.verify context decoded key = true

theorem Backend.verify_iff (backend : Backend) (context signature pub : Bytes) :
    backend.verifyBytes context signature pub = true ↔ Verified backend context signature pub := by
  cases hs : parseSignature signature with
  | none => simp [Backend.verifyBytes, Verified, hs]
  | some decoded =>
    cases hk : parsePublicKey pub with
    | none => simp [Backend.verifyBytes, Verified, hs, hk]
    | some key => simp [Backend.verifyBytes, Verified, hs, hk]

theorem Backend.hash_size (backend : Backend) (mode : Bool) (bytes : Bytes) :
    Digest (backend.crypto.hash mode bytes) := by
  simp only [Backend.crypto, Digest, List.length_ofFn]

theorem Backend.key_length (backend : Backend) (context signature pub : Bytes)
    (valid : backend.crypto.verify context signature pub = true) : KeyLength pub := by
  obtain ⟨_, _, _, parsed, _, _⟩ := (backend.verify_iff context signature pub).mp valid
  exact parsePublicKey_length parsed

theorem Verified.der_length {backend : Backend} {context signature pub : Bytes}
    (valid : Verified backend context signature pub) :
    ∃ decoded, parseSignature signature = some decoded ∧ decoded.InRange ∧
      PQSB.derLen decoded.r + PQSB.derLen decoded.s + 7 = signature.length := by
  obtain ⟨decoded, key, parsed, _, bounded, _⟩ := valid
  exact ⟨decoded, parsed, bounded, parseSignature_derLen parsed⟩

theorem signature_in_pairs {bytes : Bytes} {signature : Signature} {limit : Nat}
    (parsed : parseSignature bytes = some signature) (bounded : signature.InRange)
    (size : bytes.length = limit) : (signature.r, signature.s) ∈ PQSB.pairsD scalarOrder limit := by
  exact PQSB.mem_pairsD.mpr ⟨⟨bounded.1, bounded.2.1⟩, ⟨bounded.2.2.1, bounded.2.2.2⟩,
    (parseSignature_derLen parsed).le.trans size.le⟩

end PQSBImprove.Encoding
