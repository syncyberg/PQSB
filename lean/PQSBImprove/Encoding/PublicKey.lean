/- SEC public-key envelopes: fixed coordinate widths and hybrid parity.
Curve membership and coordinate interpretation remain backend obligations. -/
module
public import PQSBImprove.Encoding.BigEndian

@[expose] public section
namespace PQSBImprove.Encoding
open Selection

structure PublicKey where
  header : UInt8
  x : Bytes
  y : Option Bytes
  deriving DecidableEq, Repr

def PublicKey.bytes (key : PublicKey) : Bytes := key.header :: (key.x ++ key.y.toList.flatten)

def parsePublicKey : Bytes → Option PublicKey
  | [] => none
  | header :: body =>
      if header = 2 ∨ header = 3 then
        if body.length = 32 then some ⟨header, body, none⟩ else none
      else if header = 4 ∨ header = 6 ∨ header = 7 then
        if body.length = 64 ∧ (header = 4 ∨ (body.getLastD 0).toNat % 2 = header.toNat % 2) then
          some ⟨header, body.take 32, some (body.drop 32)⟩
        else none
      else none

def PublicKey.WellFormed (key : PublicKey) : Prop :=
  key.x.length = 32 ∧ match key.y with
    | none => key.header = 2 ∨ key.header = 3
    | some y => y.length = 32 ∧ (key.header = 4 ∨ key.header = 6 ∨ key.header = 7) ∧
        (key.header = 4 ∨ (y.getLastD 0).toNat % 2 = key.header.toNat % 2)

theorem parsePublicKey_bytes {bytes : Bytes} {key : PublicKey}
    (parsed : parsePublicKey bytes = some key) : key.bytes = bytes := by
  cases bytes with
  | nil => simp [parsePublicKey] at parsed
  | cons header body =>
    simp only [parsePublicKey] at parsed
    split at parsed
    · split at parsed
      · cases parsed; simp [PublicKey.bytes]
      · contradiction
    · split at parsed
      · split at parsed
        · cases parsed; simp [PublicKey.bytes]
        · contradiction
      · contradiction

/-- Every successfully parsed envelope has exactly 33 or 65 bytes. This is
derived from the parser rather than supplied as a verifier hypothesis. -/
theorem parsePublicKey_length {bytes : Bytes} {key : PublicKey}
    (parsed : parsePublicKey bytes = some key) : KeyLength bytes := by
  cases bytes with
  | nil => simp [parsePublicKey] at parsed
  | cons header body =>
    simp only [parsePublicKey] at parsed
    split at parsed
    · split at parsed
      next size => exact Or.inl (by simp [size])
      next => contradiction
    · split at parsed
      · split at parsed
        next size => exact Or.inr (by simp [size.1])
        next => contradiction
      · contradiction

theorem parsePublicKey_coordinates {bytes : Bytes} {key : PublicKey}
    (parsed : parsePublicKey bytes = some key) :
    key.x.length = 32 ∧ (key.y = none ∨ ∃ y, key.y = some y ∧ y.length = 32) := by
  cases bytes with
  | nil => simp [parsePublicKey] at parsed
  | cons header body =>
    simp only [parsePublicKey] at parsed
    split at parsed
    · split at parsed
      next size => cases parsed; exact ⟨size, Or.inl rfl⟩
      next => contradiction
    · split at parsed
      · split at parsed
        next size => cases parsed; simp [size.1]
        next => contradiction
      · contradiction

theorem parsePublicKey_wellFormed {bytes : Bytes} {key : PublicKey}
    (parsed : parsePublicKey bytes = some key) : key.WellFormed := by
  cases bytes with
  | nil => simp [parsePublicKey] at parsed
  | cons header body =>
    simp only [parsePublicKey] at parsed
    split at parsed
    next compressed =>
      split at parsed
      next size => cases parsed; exact ⟨size, compressed⟩
      next => contradiction
    next =>
      split at parsed
      next full =>
        split at parsed
        next size =>
          cases parsed
          have last : (body.drop 32).getLastD 0 = body.getLastD 0 := by
            simp [List.getLastD_eq_getLast?, List.getLast?_drop, size.1]
          refine ⟨by simp [size.1], by simp [size.1], full, ?_⟩
          change header = 4 ∨ ((body.drop 32).getLastD 0).toNat % 2 = header.toNat % 2
          rw [last]
          exact size.2
        next => contradiction
      next => contradiction

end PQSBImprove.Encoding
