/- Concrete transaction messages and ECDSA operations around an explicit curve
interpretation. Hash algorithms and public-key point decoding remain parameters. -/
module
public import PQSBImprove.ECDSA.Verify
public import PQSBImprove.ECDSA.Primality
public import PQSBImprove.Sighash.Bounds

@[expose] public section
namespace PQSBImprove.ECDSA
open Selection Encoding

variable {E : Type*}

/-- The remaining semantic inputs. No field assumes that a verifier implies
ECV: verification is implemented below using the supplied group operations. -/
structure Environment (E : Type*) where
  generator : E
  xcoord : E → ZMod scalarOrder
  decodeKey : PublicKey → Option E
  hash160 : Bool → Bytes → Fin 20 → UInt8
  hash256 : Sighash.Hash256
  transaction : Sighash.Context

def Environment.messageNat (environment : Environment E) (context : Bytes) (hashType : UInt8) : Nat :=
  unsigned (Sighash.digestBytes environment.hash256 environment.transaction context hashType)

def Environment.message (environment : Environment E) (context : Bytes) (hashType : UInt8) : ZMod scalarOrder :=
  environment.messageNat context hashType

theorem Environment.messageNat_lt (environment : Environment E) (context : Bytes) (hashType : UInt8) :
    environment.messageNat context hashType < 2 ^ 256 := by
  have bound := unsigned_lt (Sighash.digestBytes environment.hash256 environment.transaction context hashType)
  simpa only [Environment.messageNat, Sighash.digestBytes_length, pow256, Nat.reduceMul] using bound

variable [AddCommGroup E] [Module (ZMod scalarOrder) E] [DecidableEq E]

def Environment.verify (environment : Environment E) (context : Bytes) (signature : Signature)
    (key : PublicKey) : Bool :=
  match environment.decodeKey key with
  | none => false
  | some point => ECDSA.verify environment.generator environment.xcoord point
      (environment.message context signature.hashType) signature.r signature.s

def Environment.backend (environment : Environment E) : Backend :=
  ⟨environment.hash160, environment.verify⟩

theorem Environment.verify_iff (environment : Environment E) (context : Bytes)
    (signature : Signature) (key : PublicKey) :
    environment.verify context signature key = true ↔
      ∃ point, environment.decodeKey key = some point ∧
        PQSB.ECV environment.generator environment.xcoord point
          (environment.message context signature.hashType) signature.r signature.s := by
  cases decoded : environment.decodeKey key with
  | none => simp [Environment.verify, decoded]
  | some point => simp [Environment.verify, decoded, verify_iff_ECV]

/-- The ordinary signature is parsed and uses its own hash-type byte in the
same transaction context as the gates. Decoding to a point is explicit. -/
def SpendSignature (environment : Environment E) (context signature pub : Bytes) : Prop :=
  ∃ parsed key point, parseSignature signature = some parsed ∧ parsePublicKey pub = some key ∧
    parsed.InRange ∧ environment.decodeKey key = some point ∧
    PQSB.ECV environment.generator environment.xcoord point
      (environment.message context parsed.hashType) parsed.r parsed.s

theorem spendSignature_of_verified (environment : Environment E) {context signature pub : Bytes}
    (accepted : Verified environment.backend context signature pub) :
    SpendSignature environment context signature pub := by
  obtain ⟨parsed, key, signatureParsed, keyParsed, bounded, checked⟩ := accepted
  obtain ⟨point, decoded, ecv⟩ := (environment.verify_iff context parsed key).mp checked
  exact ⟨parsed, key, point, signatureParsed, keyParsed, bounded, decoded, ecv⟩

end PQSBImprove.ECDSA
