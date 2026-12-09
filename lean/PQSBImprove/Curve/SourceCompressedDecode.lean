/- Exact 33-byte compressed branch of source `decompress`, connected to
both the checked coordinate decoder and concrete curve point. The separate
65-byte source branch is intentionally not modeled here: its equation-only
check does not itself establish canonical integer coordinates. -/
import PQSBImprove.Curve.SourceIntegerLift

namespace PQSBImprove.Curve.SourceCompressedDecode
open Selection Encoding SourceIntegerArithmetic SourceIntegerInverse SourceIntegerLift WeierstrassCurve

/-- Source first branch only: the complete33-byte envelope, headers2/3,
big-endian x and actual integer lift/parity procedure. -/
def decompress : Bytes → Option (Int × Int)
  | [] => none
  | header :: body =>
      if body.length = 32 ∧ (header = 2 ∨ header = 3) then
        liftX (unsigned body : Int) (header == 3)
      else none

theorem header_parity (header : UInt8) (compressed : header = 2 ∨ header = 3) :
    (header == 3).toNat = header.toNat % 2 := by
  rcases compressed with rfl | rfl <;> rfl

theorem encoded_cast (value : Int × Int) (range : AffineCanonical value) :
    ((encoded value).x : Fp) = (value.1 : Fp) ∧
      ((encoded value).y : Fp) = (value.2 : Fp) := by
  constructor
  · simpa only [encoded, Int.cast_natCast] using congrArg (fun integer : Int => (integer : Fp))
      (Int.toNat_of_nonneg range.1.1)
  · simpa only [encoded, Int.cast_natCast] using congrArg (fun integer : Int => (integer : Fp))
      (Int.toNat_of_nonneg range.2.1)

theorem encoded_point (value : Int × Int) (range : AffineCanonical value)
    (valid : (encoded value).Valid) :
    SourceIntegerMul.Valid (some value) ∧
      SourceIntegerMul.point (some value) =
        ofCoordinates (encoded value).x (encoded value).y valid.2.2 := by
  have casts := encoded_cast value range
  have equation : (value.2 : Fp) ^ 2 = (value.1 : Fp) ^ 3 + 7 := by
    simpa only [casts.1, casts.2] using equation_of_nat valid.2.2
  have ns : SourceJacobian.jacobian.Nonsingular (SourceJacobianAdd.fromAffine (castAffine value)) :=
    (Jacobian.nonsingular_some _ _).mpr (nonsingular_of_equation equation)
  refine ⟨?_, ?_⟩
  · intro other same
    cases same
    exact ⟨range, ns⟩
  · change SourceJacobian.decode (SourceJacobianAdd.fromAffine (castAffine value)) = _
    rw [SourceJacobian.decode, SourceJacobianAdd.fromAffine, Jacobian.Point.toAffine_some ns]
    simp only [ofCoordinates, casts.1, casts.2]

theorem lift_decoded (key : PublicKey) (wellFormed : key.WellFormed) (compressed : key.y = none)
    {value : Int × Int} (returned : liftX (unsigned key.x : Int) (key.header == 3) = some value) :
    AffineCanonical value ∧ decodeCoordinates key = some (encoded value) ∧
      SourceIntegerMul.Valid (some value) ∧
      decodePoint key = some (SourceIntegerMul.point (some value)) := by
  have sound := liftX_sound returned
  have header : key.header = 2 ∨ key.header = 3 := by simpa only [compressed] using wellFormed.2
  have matching : (encoded value).Matches key := by
    refine ⟨wellFormed, ?_, ?_⟩
    · simp only [encoded, sound.1, Int.toNat_natCast]
    · rw [compressed]
      exact sound.2.2.2.trans (header_parity key.header header)
  have point := encoded_point value sound.2.1 sound.2.2.1
  refine ⟨sound.2.1, decodeCoordinates_complete sound.2.2.1 matching, point.1, ?_⟩
  rw [point.2]
  exact decodePoint_complete sound.2.2.1 matching

/-- Both rejection and success agree for every well-formed compressed key.
Completeness uses the actual exponent candidate and its checked square. -/
theorem lift_coordinates (key : PublicKey) (wellFormed : key.WellFormed) (compressed : key.y = none) :
    (liftX (unsigned key.x : Int) (key.header == 3)).map encoded = decodeCoordinates key := by
  cases found : liftX (unsigned key.x : Int) (key.header == 3) with
  | some value => exact (lift_decoded key wellFormed compressed found).2.1.symm
  | none =>
      cases decoded : decodeCoordinates key with
      | none => rfl
      | some target =>
          have facts := decodeCoordinates_sound decoded
          have ranges : AffineCanonical ((target.x : Int), (target.y : Int)) :=
            ⟨⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr facts.1.1⟩,
              ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr facts.1.2.1⟩⟩
          have equation : ((target.y : Int) : Fp) ^ 2 = ((target.x : Int) : Fp) ^ 3 + 7 := by
            simpa only [Int.cast_natCast] using equation_of_nat facts.1.2.2
          have header : key.header = 2 ∨ key.header = 3 := by simpa only [compressed] using wellFormed.2
          have parity : (target.y : Int).toNat % 2 = (key.header == 3).toNat := by
            rw [Int.toNat_natCast, header_parity key.header header]
            simpa only [compressed] using facts.2.2.2
          have success := liftX_complete (target.x : Int) (target.y : Int) ranges equation _ parity
          rw [facts.2.2.1, found] at success
          cases success

/-- The complete accepted envelope supplies the parsed key and same concrete
point, as well as the canonical input predicate needed by integer verify. -/
theorem decompress_sound {bytes : Bytes} {value : Int × Int}
    (returned : decompress bytes = some value) :
    bytes.length = 33 ∧ ∃ key,
      parsePublicKey bytes = some key ∧ key.y = none ∧ AffineCanonical value ∧
      decodeCoordinates key = some (encoded value) ∧ SourceIntegerMul.Valid (some value) ∧
      decodePoint key = some (SourceIntegerMul.point (some value)) := by
  cases bytes with
  | nil => contradiction
  | cons header body =>
      simp only [decompress] at returned
      split at returned
      next envelope =>
        have parsed : parsePublicKey (header :: body) = some ⟨header, body, none⟩ := by
          simp only [parsePublicKey, ite_eq_left envelope.2, ite_eq_left envelope.1]
        have lifted := lift_decoded ⟨header, body, none⟩ ⟨envelope.1, envelope.2⟩ rfl returned
        exact ⟨by simp [envelope.1], ⟨⟨header, body, none⟩, parsed, rfl, lifted⟩⟩
      next => contradiction

/-- On the actual33-byte input domain, even malformed headers/rejected
coordinates agree with the existing byte decoder. No65-byte claim follows. -/
theorem decompress_coordinates (bytes : Bytes) (length : bytes.length = 33) :
    (decompress bytes).map encoded = decodeBytes bytes := by
  cases bytes with
  | nil => contradiction
  | cons header body =>
      have bodyLength : body.length = 32 := by simpa using length
      by_cases compressed : header = 2 ∨ header = 3
      · have parsed : parsePublicKey (header :: body) = some ⟨header, body, none⟩ := by
          simp only [parsePublicKey, ite_eq_left compressed, ite_eq_left bodyLength]
        have envelope : body.length = 32 ∧ (header = 2 ∨ header = 3) := ⟨bodyLength, compressed⟩
        simp only [decompress, ite_eq_left envelope, decodeBytes, parsed, Option.bind_some]
        exact lift_coordinates ⟨header, body, none⟩ ⟨bodyLength, compressed⟩ rfl
      · simp [decompress, decodeBytes, parsePublicKey, compressed, bodyLength]

/-- Exact full point result, including rejection, for the compressed input
domain. This identifies the accepted point used by the integer verifier. -/
theorem decompress_point (bytes : Bytes) (length : bytes.length = 33) :
    (decompress bytes).map (fun value => SourceIntegerMul.point (some value)) =
      (parsePublicKey bytes).bind decodePoint := by
  cases returned : decompress bytes with
  | some value =>
      obtain ⟨_, key, parsed, _, _, _, _, decoded⟩ := decompress_sound returned
      rw [parsed, Option.bind_some, decoded]
      rfl
  | none =>
      have same := decompress_coordinates bytes length
      rw [returned, Option.map_none] at same
      cases parsed : parsePublicKey bytes with
      | none => rfl
      | some key =>
          change none = decodePoint key
          cases decoded : decodePoint key with
          | none => rfl
          | some point =>
              obtain ⟨coordinate, found, _⟩ := decodePoint_sound decoded
              rw [decodeBytes, parsed, Option.bind_some, found] at same
              cases same

end PQSBImprove.Curve.SourceCompressedDecode
