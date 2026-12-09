/- Exact failure-aware `model.py.check` on compressed public keys. Empty
signatures return false; malformed DER and non-ALL types raise distinct
Fail outcomes. The final call retains z%N and integer min(s,N-s). Its
mathematical equality to the reference verifier does not identify failures
with false, include the 65-byte branch, or assert CPython execution. -/
import PQSBImprove.Generator.SourceByteVerify
import PQSBImprove.Generator.SourceIntegerSign

namespace PQSBImprove.Generator.SourceModelCheck
open Selection Encoding Curve

inductive Failure where
  | malformedDER
  | unsupportedHashType
  deriving DecidableEq, Repr

abbrev Result := Except Failure Bool

/-- Literal source normalization uses integer subtraction even when s is
outside its accepted range; it is not truncated natural subtraction. -/
def lowS (s : Int) : Int := min s ((scalarOrder : Int) - s)

theorem normalized_range (r s : Int) :
    SourceIntegerVerify.InRange r (lowS s) ↔ SourceIntegerVerify.InRange r s := by
  unfold SourceIntegerVerify.InRange lowS
  omega

/-- Source min and message reduction preserve all integer range rejection
branches, as well as actual curve verification on the accepted branch. -/
theorem normalized_verify (pub : Option (Int × Int)) (message r s : Int)
    (valid : SourceIntegerMul.Valid pub) :
    SourceIntegerVerify.verify pub (message % (scalarOrder : Int)) r (lowS s) =
      SourceIntegerVerify.verify pub message r s := by
  rw [SourceIntegerVerify.verify_eq _ _ _ _ valid,
    SourceIntegerVerify.verify_eq _ _ _ _ valid]
  simp only [normalized_range, ZMod.intCast_mod]
  by_cases range : SourceIntegerVerify.InRange r s
  · simp only [ite_eq_left range]
    unfold lowS
    by_cases lower : s ≤ (scalarOrder : Int) - s
    · rw [min_eq_left lower]
    · rw [min_eq_right (by omega : (scalarOrder : Int) - s ≤ s)]
      simp only [Int.cast_sub, Int.cast_natCast, ZMod.natCast_self, zero_sub,
        Curve.verify]
      exact ECDSA.verify_neg_s generator xcoord xcoord_neg _ _ _ _
  · simp only [ite_eq_right range]

/-- The source computes the transaction digest only after accepting ALL
and a decoded key. Here that pure digest is an input, with no legacy or
BIP143 equivalence assumption attached to the control-flow definition. -/
def check (message : Nat) (signature pub : Bytes) : Result :=
  if signature = [] then .ok false else
    match SourceDER.parseDER signature with
    | none => .error .malformedDER
    | some (r, s, hashType) =>
        if hashType ≠ 1 then .error .unsupportedHashType else
          .ok (SourceIntegerVerify.verify (SourceCompressedDecode.decompress pub)
            ((message : Int) % (scalarOrder : Int)) (r : Int) (lowS (s : Int)))

@[simp] theorem check_empty (message : Nat) (pub : Bytes) : check message [] pub = .ok false := rfl

theorem check_malformed (message : Nat) {signature pub : Bytes}
    (nonempty : signature ≠ []) (malformed : SourceDER.parse signature = none) :
    check message signature pub = .error .malformedDER := by
  simp only [check, ite_eq_right nonempty, SourceDER.parseDER, malformed, Option.map_none]

theorem check_unsupported (message : Nat) {signature pub : Bytes} {decoded : Signature}
    (parsed : SourceDER.parse signature = some decoded) (unsupported : decoded.hashType ≠ 1) :
    check message signature pub = .error .unsupportedHashType := by
  have nonempty : signature ≠ [] := by intro empty; rw [empty] at parsed; cases parsed
  simp only [check, ite_eq_right nonempty, SourceDER.parseDER, parsed, Option.map_some,
    ite_eq_left unsupported]

/-- Every successful ALL parse reaches an ordinary Bool result. Invalid
points and invalid scalar ranges return false rather than raising Fail. -/
theorem check_all (message : Nat) {signature pub : Bytes} {decoded : Signature}
    (parsed : SourceDER.parse signature = some decoded) (allType : decoded.hashType = 1) :
    check message signature pub = .ok (SourceByteVerify.verify (fun _ => message) signature pub) := by
  have nonempty : signature ≠ [] := by intro empty; rw [empty] at parsed; cases parsed
  rw [SourceByteVerify.parsed _ parsed]
  simp only [check, ite_eq_right nonempty, SourceDER.parseDER, parsed, Option.map_some,
    allType, ne_eq, not_true_eq_false, ↓reduceIte]
  apply congrArg Except.ok
  apply normalized_verify
  cases returned : SourceCompressedDecode.decompress pub with
  | none => intro value impossible; cases impossible
  | some value => exact (SourceCompressedDecode.decompress_sound returned).2.choose_spec.2.2.2.2.1

/-- Exact source/reference result on the ALL domain. The actual parsing
premise carries no scalar range requirement and hence retains range rejection. -/
theorem environment_all (hash160 : Bool → Bytes → Fin 20 → UInt8)
    (hash256 : Sighash.Hash256) (transaction : Sighash.Context)
    (context signature pub : Bytes) (compressed : pub.length = 33) {decoded : Signature}
    (parsed : SourceDER.parse signature = some decoded) (allType : decoded.hashType = 1) :
    check ((Curve.environment hash160 hash256 transaction).messageNat context 1) signature pub =
      .ok ((Curve.environment hash160 hash256 transaction).backend.verifyBytes context signature pub) := by
  rw [check_all _ parsed allType, ← SourceByteVerify.environment_eq _ _ _ _ _ _ compressed]
  apply congrArg Except.ok
  rw [SourceByteVerify.parsed _ parsed, SourceByteVerify.parsed _ parsed, allType]

/-- The total failure-aware comparison keeps both Fail branches distinct
from the reference Bool. No exception is silently identified with rejection. -/
theorem environment_result (hash160 : Bool → Bytes → Fin 20 → UInt8)
    (hash256 : Sighash.Hash256) (transaction : Sighash.Context)
    (context signature pub : Bytes) (compressed : pub.length = 33) :
    check ((Curve.environment hash160 hash256 transaction).messageNat context 1) signature pub =
      if signature = [] then .ok false else
        match SourceDER.parse signature with
        | none => .error .malformedDER
        | some decoded => if decoded.hashType ≠ 1 then .error .unsupportedHashType else
            .ok ((Curve.environment hash160 hash256 transaction).backend.verifyBytes context signature pub) := by
  by_cases empty : signature = []
  · subst signature; rfl
  · rw [ite_eq_right empty]
    cases parsed : SourceDER.parse signature with
    | none => exact check_malformed _ empty parsed
    | some decoded =>
        dsimp only
        by_cases unsupported : decoded.hashType ≠ 1
        · rw [ite_eq_left unsupported]
          exact check_unsupported _ parsed unsupported
        · rw [ite_eq_right unsupported]
          exact environment_all _ _ _ _ _ _ compressed parsed (by simpa using unsupported)

/-- Successful checking is exactly reference byte verification with the
same parsed ALL byte. This includes rejection of malformed compressed keys
and requires no caller-supplied parsed signature or scalar range. -/
theorem successful_iff (hash160 : Bool → Bytes → Fin 20 → UInt8)
    (hash256 : Sighash.Hash256) (transaction : Sighash.Context)
    (context signature pub : Bytes) (compressed : pub.length = 33) :
    check ((Curve.environment hash160 hash256 transaction).messageNat context 1) signature pub = .ok true ↔
      ∃ decoded, parseSignature signature = some decoded ∧ decoded.hashType = 1 ∧
        (Curve.environment hash160 hash256 transaction).backend.verifyBytes context signature pub = true := by
  constructor
  · intro accepted
    rw [environment_result _ _ _ _ _ _ compressed] at accepted
    by_cases empty : signature = []
    · rw [ite_eq_left empty] at accepted
      cases accepted
    · rw [ite_eq_right empty] at accepted
      cases parsed : SourceDER.parse signature with
      | none => rw [parsed] at accepted; cases accepted
      | some decoded =>
          rw [parsed] at accepted
          dsimp only at accepted
          by_cases unsupported : decoded.hashType ≠ 1
          · rw [ite_eq_left unsupported] at accepted
            cases accepted
          · rw [ite_eq_right unsupported] at accepted
            have verified := Except.ok.inj accepted
            obtain ⟨reference, key, referenceParsed, _, _, _⟩ :=
              (Backend.verify_iff _ _ _ _).mp verified
            have same := SourceDER.source_of_reference referenceParsed
            rw [parsed] at same
            cases Option.some.inj same
            exact ⟨decoded, referenceParsed, by simpa using unsupported, verified⟩
  · rintro ⟨decoded, parsed, allType, verified⟩
    rw [environment_all _ _ _ _ _ _ compressed (SourceDER.source_of_reference parsed) allType, verified]

/-- An actual successful integer/RFC signing call follows the model's ALL
path without an exception and returns true on the same concrete BIP143 digest. -/
theorem honest (context : Sighash.Context) (script : Bytes)
    {fuel secret : Nat} {signature pub : Bytes} (range : 0 < secret ∧ secret < scalarOrder)
    (returned : SourceIntegerSign.bytes fuel secret
      (unsigned (Sighash.digestBytes Hash.hash256 context script 1)) 1 = some (signature, pub)) :
    check (unsigned (Sighash.digestBytes Hash.hash256 context script 1)) signature pub = .ok true := by
  have ordinary : OrdinarySignature.sign fuel secret
      (unsigned (Sighash.digestBytes Hash.hash256 context script 1)) 1 = some (signature, pub) := by
    simpa only [SourceIntegerSign.bytes_eq] using returned
  obtain ⟨decoded, key, signatureParsed, _, _, allType, _, _, length⟩ :=
    OrdinarySignature.sign_correct range ordinary
  have sourceParsed := SourceDER.source_of_reference signatureParsed
  have compared := environment_all Hash.scriptHash Hash.hash256 context script signature pub
    length sourceParsed allType
  rw [SourceIntegerSign.transaction_verified context script range returned] at compared
  exact compared

end PQSBImprove.Generator.SourceModelCheck
