/- Strict DER signature bytes, retaining the unrestricted final sighash byte. -/
module
public import PQSBImprove.Encoding.PublicKey

@[expose] public section
namespace PQSBImprove.Encoding
open Selection

structure Signature where
  rBytes : Bytes
  sBytes : Bytes
  hashType : UInt8
  deriving DecidableEq, Repr

def Signature.r (signature : Signature) : Nat := unsigned signature.rBytes
def Signature.s (signature : Signature) : Nat := unsigned signature.sBytes

def integerBytes (payload : Bytes) : Bytes := [2, UInt8.ofNat payload.length] ++ payload

def Signature.bytes (signature : Signature) : Bytes :=
  [0x30, UInt8.ofNat (signature.rBytes.length + signature.sBytes.length + 4)] ++
    integerBytes signature.rBytes ++ integerBytes signature.sBytes ++ [signature.hashType]

def parseInteger : Bytes → Option (Bytes × Bytes)
  | marker :: size :: body =>
      if marker = 2 ∧ size.toNat ≤ body.length ∧ canonical (body.take size.toNat) = true then
        some (body.take size.toNat, body.drop size.toNat)
      else none
  | _ => none

/-- Strict byte syntax only. Zero/oversized scalars and high S are not rejected
here. The scalar verifier checks the range; no SIGHASH_ALL restriction is added. -/
def parseSignature (bytes : Bytes) : Option Signature := do
  match bytes with
  | marker :: size :: body =>
      if marker = 0x30 ∧ 9 ≤ bytes.length ∧ bytes.length ≤ 73 ∧ size.toNat + 3 = bytes.length then
        let (r, rest) ← parseInteger body
        let (s, last) ← parseInteger rest
        match last with
        | [hashType] => some ⟨r, s, hashType⟩
        | _ => none
      else none
  | _ => none

theorem parseInteger_sound {bytes payload rest : Bytes}
    (parsed : parseInteger bytes = some (payload, rest)) :
    bytes = integerBytes payload ++ rest ∧ canonical payload = true := by
  cases bytes with
  | nil => simp [parseInteger] at parsed
  | cons marker bytes =>
    cases bytes with
    | nil => simp [parseInteger] at parsed
    | cons size body =>
      simp only [parseInteger] at parsed
      split at parsed
      next valid =>
        obtain ⟨rfl, rfl⟩ := Option.some.inj parsed
        refine ⟨?_, valid.2.2⟩
        have length : (body.take size.toNat).length = size.toNat := by simp [Nat.min_eq_left valid.2.1]
        simp [integerBytes, valid.1, length]
      next => contradiction

theorem integerBytes_length (bytes : Bytes) : (integerBytes bytes).length = bytes.length + 2 := by
  simp only [integerBytes, List.length_append, List.length_cons, List.length_nil]
  omega

theorem parseSignature_sound {bytes : Bytes} {signature : Signature}
    (parsed : parseSignature bytes = some signature) :
    bytes = signature.bytes ∧ canonical signature.rBytes = true ∧ canonical signature.sBytes = true ∧
      bytes.length = signature.rBytes.length + signature.sBytes.length + 7 ∧
      9 ≤ bytes.length ∧ bytes.length ≤ 73 := by
  cases bytes with
  | nil => simp [parseSignature] at parsed
  | cons marker bytes =>
    cases bytes with
    | nil => simp [parseSignature] at parsed
    | cons size body =>
      simp only [parseSignature] at parsed
      split at parsed
      next valid =>
        cases first : parseInteger body with
        | none => simp [first] at parsed
        | some pair =>
          rcases pair with ⟨r, rest⟩
          cases second : parseInteger rest with
          | none => simp [first, second] at parsed
          | some pair =>
            rcases pair with ⟨s, last⟩
            cases last with
            | nil => simp [first, second] at parsed
            | cons hashType last =>
              cases last with
              | cons head tail => simp [first, second] at parsed
              | nil =>
                have signatureEq : signature = ⟨r, s, hashType⟩ := by simpa [first, second] using parsed.symm
                subst signature
                obtain ⟨bodyEq, rValid⟩ := parseInteger_sound first
                obtain ⟨restEq, sValid⟩ := parseInteger_sound second
                have length : (marker :: size :: body).length = r.length + s.length + 7 := by
                  rw [bodyEq, restEq]
                  simp [integerBytes_length, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
                have total : UInt8.ofNat (r.length + s.length + 4) = size := by
                  apply UInt8.toNat_inj.mp
                  have small : r.length + s.length + 4 < 256 := by omega
                  simp only [UInt8.toNat_ofNat', Nat.mod_eq_of_lt small]
                  omega
                refine ⟨?_, rValid, sValid, length, valid.2.1, valid.2.2.1⟩
                simp [Signature.bytes, total, valid.1, bodyEq, restEq, List.append_assoc]
      next => contradiction

theorem parseSignature_derLen {bytes : Bytes} {signature : Signature}
    (parsed : parseSignature bytes = some signature) :
    PQSB.derLen signature.r + PQSB.derLen signature.s + 7 = bytes.length := by
  obtain ⟨_, rValid, sValid, length, _⟩ := parseSignature_sound parsed
  rw [Signature.r, Signature.s, canonical_derLen rValid, canonical_derLen sValid, length]

end PQSBImprove.Encoding
