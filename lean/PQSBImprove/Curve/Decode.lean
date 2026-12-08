/- Executable secp256k1 public-key coordinate decoding with checked field
ranges, curve equation, and encoding parity. No curve-order premise is used. -/
module
public import PQSBImprove.Curve.Field
public import PQSBImprove.Encoding.PublicKey

@[expose] public section
namespace PQSBImprove.Curve
open Selection Encoding

structure Coordinates where
  x : Nat
  y : Nat
  deriving DecidableEq, Repr

def Coordinates.Valid (point : Coordinates) : Prop :=
  point.x < fieldPrime ∧ point.y < fieldPrime ∧
    point.y ^ 2 % fieldPrime = (point.x ^ 3 + 7) % fieldPrime

instance (point : Coordinates) : Decidable point.Valid := by
  unfold Coordinates.Valid
  infer_instance

instance (key : PublicKey) : Decidable key.WellFormed := by
  unfold PublicKey.WellFormed
  cases key.y <;> infer_instance

/-- Exact coordinate interpretation: out-of-range encodings are not accepted
by reducing them modulo the field. Hybrid encodings retain their parity rule. -/
def Coordinates.Matches (point : Coordinates) (key : PublicKey) : Prop :=
  key.WellFormed ∧ point.x = unsigned key.x ∧
    match key.y with
    | none => point.y % 2 = key.header.toNat % 2
    | some bytes => point.y = unsigned bytes ∧
        (key.header = 4 ∨ point.y % 2 = key.header.toNat % 2)

instance (point : Coordinates) (key : PublicKey) : Decidable (point.Matches key) := by
  unfold Coordinates.Matches
  cases key.y <;> infer_instance

/-- Exponentiation is an efficient executable candidate construction. Its
result must still pass the explicit square/range/parity checks below. -/
def compressedY (x : Nat) (header : UInt8) : Nat :=
  let root := Nat.powMod (x ^ 3 + 7) ((fieldPrime + 1) / 4) fieldPrime
  if root % 2 = header.toNat % 2 then root else fieldPrime - root

def candidateCoordinates (key : PublicKey) : Coordinates :=
  let x := unsigned key.x
  ⟨x, match key.y with
      | none => compressedY x key.header
      | some bytes => unsigned bytes⟩

def decodeCoordinates (key : PublicKey) : Option Coordinates :=
  let point := candidateCoordinates key
  if point.Valid ∧ point.Matches key then some point else none

def decodeBytes (bytes : Bytes) : Option Coordinates :=
  (parsePublicKey bytes).bind decodeCoordinates

theorem decodeCoordinates_sound {key : PublicKey} {point : Coordinates}
    (decoded : decodeCoordinates key = some point) : point.Valid ∧ point.Matches key := by
  simp only [decodeCoordinates] at decoded
  split at decoded
  next checked =>
    have same := Option.some.inj decoded
    exact same ▸ checked
  next => contradiction

theorem decodeCoordinates_candidate {key : PublicKey} {point : Coordinates}
    (decoded : decodeCoordinates key = some point) : point = candidateCoordinates key := by
  simp only [decodeCoordinates] at decoded
  split at decoded
  · exact (Option.some.inj decoded).symm
  · contradiction

theorem decodeCoordinates_iff (key : PublicKey) (point : Coordinates) :
    decodeCoordinates key = some point ↔
      point = candidateCoordinates key ∧ point.Valid ∧ point.Matches key := by
  constructor
  · intro decoded
    exact ⟨decodeCoordinates_candidate decoded, decodeCoordinates_sound decoded⟩
  · rintro ⟨rfl, valid, matching⟩
    simp [decodeCoordinates, valid, matching]

theorem decodeCoordinates_full_iff {key : PublicKey} {bytes : Bytes}
    (full : key.y = some bytes) (point : Coordinates) :
    decodeCoordinates key = some point ↔ point.Valid ∧ point.Matches key := by
  constructor
  · exact decodeCoordinates_sound
  · rintro ⟨valid, matching⟩
    apply (decodeCoordinates_iff key point).mpr
    refine ⟨?_, valid, matching⟩
    have yEq : point.y = unsigned bytes := by
      have h := matching.2.2
      rw [full] at h
      exact h.1
    have xEq := matching.2.1
    cases point
    simpa [candidateCoordinates, full] using congrArg₂ Coordinates.mk xEq yEq

theorem decodeBytes_sound {bytes : Bytes} {point : Coordinates}
    (decoded : decodeBytes bytes = some point) :
    ∃ key, parsePublicKey bytes = some key ∧ point.Valid ∧ point.Matches key ∧ key.bytes = bytes := by
  unfold decodeBytes at decoded
  cases parsed : parsePublicKey bytes with
  | none => simp [parsed] at decoded
  | some key =>
    have valid : decodeCoordinates key = some point := by simpa [parsed] using decoded
    obtain ⟨onCurve, matching⟩ := decodeCoordinates_sound valid
    exact ⟨key, rfl, onCurve, matching, parsePublicKey_bytes parsed⟩

theorem decodeCoordinates_x {key : PublicKey} {point : Coordinates}
    (decoded : decodeCoordinates key = some point) : point.x = unsigned key.x :=
  (decodeCoordinates_sound decoded).2.2.1

theorem decodeCoordinates_compressed_parity {key : PublicKey} {point : Coordinates}
    (compressed : key.y = none) (decoded : decodeCoordinates key = some point) :
    point.y % 2 = key.header.toNat % 2 := by
  have matched := (decodeCoordinates_sound decoded).2.2.2
  simpa only [compressed] using matched

theorem decodeCoordinates_full_y {key : PublicKey} {point : Coordinates} {bytes : Bytes}
    (full : key.y = some bytes) (decoded : decodeCoordinates key = some point) :
    point.y = unsigned bytes := by
  have matched := (decodeCoordinates_sound decoded).2.2.2
  rw [full] at matched
  exact matched.1

end PQSBImprove.Curve
