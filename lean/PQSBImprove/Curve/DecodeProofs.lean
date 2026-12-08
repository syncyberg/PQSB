/- Lift checked public-key coordinates into the concrete nonsingular curve. -/
module
public import PQSBImprove.Curve.Decode
public import PQSBImprove.Curve.Point
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section
namespace PQSBImprove.Curve
open Selection Encoding

/-- Every square root has the standard exponentiation candidate, up to sign. -/
theorem compressed_root_square {x y : Nat}
    (equation : y ^ 2 % fieldPrime = (x ^ 3 + 7) % fieldPrime) :
    (Nat.powMod (x ^ 3 + 7) ((fieldPrime + 1) / 4) fieldPrime : Fp) ^ 2 =
      (y : Fp) ^ 2 := by
  have exponent : 2 * (((fieldPrime + 1) / 4) * 2) = fieldPrime + 1 := by
    have modulus := fieldPrime_mod_four
    omega
  have curveEq := equation_of_nat equation
  calc
    _ = (((x : Fp) ^ 3 + 7) ^ ((fieldPrime + 1) / 4)) ^ 2 := by
      simp only [Nat.powMod_def, ZMod.natCast_mod, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat]
    _ = (((y : Fp) ^ 2) ^ ((fieldPrime + 1) / 4)) ^ 2 := by rw [curveEq]
    _ = (y : Fp) ^ (fieldPrime + 1) := by rw [← pow_mul, ← pow_mul, exponent]
    _ = (y : Fp) ^ 2 := by rw [pow_succ, ZMod.pow_card, pow_two]

/-- For an existing in-range root, the compressed candidate recovers the
unique root with the required parity, including the zero-root case. -/
theorem compressedY_eq {x y : Nat} {header : UInt8}
    (bound : y < fieldPrime)
    (equation : y ^ 2 % fieldPrime = (x ^ 3 + 7) % fieldPrime)
    (parity : y % 2 = header.toNat % 2) : compressedY x header = y := by
  let root := Nat.powMod (x ^ 3 + 7) ((fieldPrime + 1) / 4) fieldPrime
  have rootBound : root < fieldPrime := by
    dsimp [root]
    rw [Nat.powMod_def]
    exact Nat.mod_lt _ fieldPrime_prime.pos
  have rootVal := ZMod.val_cast_of_lt rootBound
  have yVal := ZMod.val_cast_of_lt bound
  change (if root % 2 = header.toNat % 2 then root else fieldPrime - root) = y
  have square : (root : Fp) ^ 2 = (y : Fp) ^ 2 := compressed_root_square equation
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp square with same | opposite
  · have natural : root = y := by
      simpa only [rootVal, yVal] using congrArg ZMod.val same
    simp only [natural, parity, ite_true]
  · have natural : root = if (y : Fp) = 0 then 0 else fieldPrime - y := by
      simpa only [rootVal, ZMod.neg_val, yVal] using congrArg ZMod.val opposite
    by_cases yZero : y = 0
    · subst y
      simp only [Nat.cast_zero, ite_true] at natural
      simp only [natural, ← parity, ite_true]
    · have yNonzero : (y : Fp) ≠ 0 := by
        intro h
        apply yZero
        simpa only [yVal, ZMod.val_zero] using congrArg ZMod.val h
      simp only [yNonzero, ite_false] at natural
      have odd : fieldPrime % 2 = 1 := by
        have modulus := fieldPrime_mod_four
        omega
      have different : root % 2 ≠ header.toNat % 2 := by
        rw [← parity]
        omega
      rw [ite_eq_right different, natural]
      omega

/-- Every well-formed encoding of an in-range curve point is accepted.
Compressed completeness follows from finite-field Fermat and parity, rather
than a test oracle or an assumption about the square-root implementation. -/
theorem decodeCoordinates_complete {key : PublicKey} {point : Coordinates}
    (valid : point.Valid) (matching : point.Matches key) :
    decodeCoordinates key = some point := by
  cases format : key.y with
  | none =>
    apply (decodeCoordinates_iff key point).mpr
    refine ⟨?_, valid, matching⟩
    have parity : point.y % 2 = key.header.toNat % 2 := by
      simpa only [format] using matching.2.2
    have yEq : point.y = compressedY (unsigned key.x) key.header := by
      rw [← matching.2.1]
      exact (compressedY_eq valid.2.1 valid.2.2 parity).symm
    have xEq := matching.2.1
    cases point
    simpa [candidateCoordinates, format] using congrArg₂ Coordinates.mk xEq yEq
  | some bytes => exact (decodeCoordinates_full_iff format point).mpr ⟨valid, matching⟩

theorem decodeCoordinates_eq_some_iff (key : PublicKey) (point : Coordinates) :
    decodeCoordinates key = some point ↔ point.Valid ∧ point.Matches key :=
  ⟨decodeCoordinates_sound, fun h => decodeCoordinates_complete h.1 h.2⟩

theorem decodeBytes_eq_some_iff (bytes : Bytes) (point : Coordinates) :
    decodeBytes bytes = some point ↔
      ∃ key, parsePublicKey bytes = some key ∧ point.Valid ∧ point.Matches key := by
  constructor
  · intro decoded
    obtain ⟨key, parsed, valid, matching, _⟩ := decodeBytes_sound decoded
    exact ⟨key, parsed, valid, matching⟩
  · rintro ⟨key, parsed, valid, matching⟩
    simp only [decodeBytes, parsed, Option.bind_some]
    exact decodeCoordinates_complete valid matching

def decodePoint (key : PublicKey) : Option Point :=
  match decoded : decodeCoordinates key with
  | none => none
  | some point =>
      some (ofCoordinates point.x point.y (decodeCoordinates_sound decoded).1.2.2)

theorem decodePoint_complete {key : PublicKey} {encoded : Coordinates}
    (valid : encoded.Valid) (matching : encoded.Matches key) :
    decodePoint key = some (ofCoordinates encoded.x encoded.y valid.2.2) := by
  have decoded := decodeCoordinates_complete valid matching
  unfold decodePoint
  split
  next failure => rw [decoded] at failure; contradiction
  next point found =>
    have same : point = encoded := Option.some.inj (found.symm.trans decoded)
    subst point
    rfl

theorem decodePoint_sound {key : PublicKey} {point : Point}
    (decoded : decodePoint key = some point) :
    ∃ encoded, decodeCoordinates key = some encoded ∧ encoded.Valid ∧ encoded.Matches key ∧
      coordinates point = some ((encoded.x : Fp), (encoded.y : Fp)) ∧ point ≠ 0 := by
  unfold decodePoint at decoded
  split at decoded
  next found => contradiction
  next encoded found =>
    have checked := decodeCoordinates_sound found
    have pointEq : point = ofCoordinates encoded.x encoded.y checked.1.2.2 := by
      exact (Option.some.inj decoded).symm
    subst point
    exact ⟨encoded, found, checked.1, checked.2, rfl, ofCoordinates_ne_zero _ _ _⟩

theorem decodePoint_ne_zero {key : PublicKey} {point : Point}
    (decoded : decodePoint key = some point) : point ≠ 0 := by
  obtain ⟨_, _, _, _, _, nonzero⟩ := decodePoint_sound decoded
  exact nonzero

theorem decodePoint_exact_coordinates {key : PublicKey} {point : Point}
    (decoded : decodePoint key = some point) :
    ∃ x y : Fp, coordinates point = some (x, y) ∧ x.val = unsigned key.x ∧
      y ^ 2 = x ^ 3 + 7 ∧
      (match key.y with
       | none => y.val % 2 = key.header.toNat % 2
       | some bytes => y.val = unsigned bytes ∧ (key.header = 4 ∨ y.val % 2 = key.header.toNat % 2)) := by
  obtain ⟨encoded, _, valid, matching, coords, _⟩ := decodePoint_sound decoded
  refine ⟨encoded.x, encoded.y, coords, ?_, equation_of_nat valid.2.2, ?_⟩
  · rw [ZMod.val_cast_of_lt valid.1]
    exact matching.2.1
  · have yVal := ZMod.val_cast_of_lt valid.2.1
    simp only [yVal]
    exact matching.2.2

end PQSBImprove.Curve
