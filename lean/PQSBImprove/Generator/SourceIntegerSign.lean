/- The pinned ordinary ECDSA signing arithmetic using actual optimized
integer scalar multiplication, canonical modular inverse and integer low-S.
The successful source r/s assertion is preserved. These are mathematical
integer semantics, not Python VM/compiler or unbounded RFC termination. -/
import PQSBImprove.Curve.SourceIntegerMul
import PQSBImprove.Generator.OrdinarySignature

namespace PQSBImprove.Generator.SourceIntegerSign
open Encoding Curve SourceIntegerArithmetic SourceIntegerInverse

/-- Exact integer assignments after the source nonce routine returns. -/
def signWithNonce (secret message nonce : Int) : Option (Int × Int) := do
  let point ← SourceIntegerMul.mul nonce
  let r := point.1 % (scalarOrder : Int)
  let s := (inverse scalarOrder nonce * (message + r * secret)) % (scalarOrder : Int)
  if r = 0 ∨ s = 0 then none else some (r, min s ((scalarOrder : Int) - s))

abbrev naturalPair (pair : Int × Int) : Nat × Nat := (pair.1.toNat, pair.2.toNat)

/-- Every successful integer result is strictly in scalar range before
any conversion for DER encoding. Assertion failures remain absent. -/
theorem signWithNonce_ranges (secret message nonce : Int) {result : Int × Int}
    (returned : signWithNonce secret message nonce = some result) :
    (0 < result.1 ∧ result.1 < (scalarOrder : Int)) ∧
      (0 < result.2 ∧ result.2 < (scalarOrder : Int)) := by
  unfold signWithNonce at returned
  cases pointEq : SourceIntegerMul.mul nonce with
  | none => simp only [pointEq, bind, Option.bind] at returned; contradiction
  | some point =>
      simp only [pointEq, bind, Option.bind] at returned
      split at returned
      · contradiction
      next positive =>
        have equality := Option.some.inj returned
        have rRange : 0 ≤ point.1 % (scalarOrder : Int) ∧ point.1 % (scalarOrder : Int) < scalarOrder :=
          ⟨Int.emod_nonneg _ (by decide +kernel), Int.emod_lt_of_pos _ (by decide +kernel)⟩
        have sRange :
            0 ≤ (inverse scalarOrder nonce * (message + point.1 % (scalarOrder : Int) * secret)) % (scalarOrder : Int) ∧
            (inverse scalarOrder nonce * (message + point.1 % (scalarOrder : Int) * secret)) % (scalarOrder : Int) < scalarOrder :=
          ⟨Int.emod_nonneg _ (by decide +kernel), Int.emod_lt_of_pos _ (by decide +kernel)⟩
        rw [← equality]
        dsimp only
        omega

theorem point_present {nonce : Nat} (range : 0 < nonce ∧ nonce < scalarOrder) :
    ∃ output, SourceIntegerMul.mul (nonce : Int) = some output := by
  have nonzero := OrdinarySignature.publicPoint_ne_zero range
  have computed := SourceIntegerMul.mul_generator_nat nonce
  cases returned : SourceIntegerMul.mul (nonce : Int) with
  | some output => exact ⟨output, rfl⟩
  | none =>
      rw [returned, Option.map_none] at computed
      cases pointEq : OrdinarySignature.publicPoint nonce with
      | zero => exact False.elim (nonzero pointEq)
      | some x y valid =>
          change none = Curve.coordinates (OrdinarySignature.publicPoint nonce) at computed
          rw [pointEq] at computed
          contradiction

theorem inverse_valid {nonce : Nat} (range : 0 < nonce ∧ nonce < scalarOrder) :
    ((nonce : Int) * inverse scalarOrder (nonce : Int)) % (scalarOrder : Int) = 1 := by
  apply inverse_spec
  simpa only [Int.cast_natCast] using ECDSA.cast_ne_zero_of_range range

/-- The canonical integer x coordinate is derived from the actual source
result; its reduction is the exact scalar used by the curve verifier. -/
theorem r_value {nonce : Nat} {output : Int × Int}
    (returned : SourceIntegerMul.mul (nonce : Int) = some output) :
    output.1 % (scalarOrder : Int) =
      ((Curve.xcoord ((nonce : ZMod scalarOrder) • Curve.generator)).val : Int) := by
  have range := SourceIntegerMul.mul_canonical (nonce : Int) _ output returned
  have computed := SourceIntegerMul.mul_generator_nat nonce
  rw [returned, Option.map_some] at computed
  cases pointEq : ((nonce : ZMod scalarOrder) • Curve.generator) with
  | zero => rw [pointEq] at computed; contradiction
  | some x y valid =>
      rw [pointEq] at computed
      have pairEq := Option.some.inj computed
      have xEq : output.1 = (x.val : Int) := by
        apply canonical_eq fieldPrime _ _ range.1
          ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr x.val_lt⟩
        simpa only [castAffine, Int.cast_natCast, ZMod.natCast_zmod_val] using congrArg Prod.fst pairEq
      rw [xEq]
      change (x.val : Int) % (scalarOrder : Int) = (((x.val : ZMod scalarOrder).val : Nat) : Int)
      simpa only [Int.cast_natCast] using (ZMod.val_intCast (n := scalarOrder) (x.val : Int)).symm

theorem s_value (secret message nonce : Nat) (r : ZMod scalarOrder) :
    (inverse scalarOrder (nonce : Int) * ((message : Int) + (r.val : Int) * (secret : Int))) % (scalarOrder : Int) =
      ((ECDSA.signingScalar (secret : ZMod scalarOrder) message r nonce).val : Int) := by
  rw [← ZMod.val_intCast]
  simp only [Int.cast_mul, Int.cast_add, Int.cast_natCast, inverse_cast,
    ZMod.natCast_zmod_val, ECDSA.signingScalar]

/-- The complete integer source output, including assertion failure and
numeric low-S, equals the already proved mathematical signing function. -/
theorem signWithNonce_eq (secret message nonce : Nat)
    (range : 0 < nonce ∧ nonce < scalarOrder) :
    (signWithNonce secret message nonce).map naturalPair = ECDSA.signWithNonce secret message nonce := by
  obtain ⟨output, returned⟩ := point_present range
  have rEq := r_value returned
  unfold signWithNonce
  rw [returned]
  dsimp only [bind, Option.bind]
  rw [rEq, s_value]
  simp only [Nat.cast_eq_zero, ECDSA.signWithNonce]
  split
  · rfl
  · simp only [Option.map_some, naturalPair, Int.toNat_natCast]
    have bounded := (ECDSA.signingScalar (secret : ZMod scalarOrder) message
      (Curve.xcoord ((nonce : ZMod scalarOrder) • Curve.generator)) nonce).val_lt
    rw [← Int.natCast_sub (Nat.le_of_lt bounded)]
    congr 2
    omega

theorem signWithNonce_correct (secret message nonce : Nat)
    (secretRange : 0 < secret ∧ secret < scalarOrder)
    (nonceRange : 0 < nonce ∧ nonce < scalarOrder)
    {result : Int × Int} (returned : signWithNonce secret message nonce = some result) :
    0 < result.1.toNat ∧ result.1.toNat < scalarOrder ∧
      0 < result.2.toNat ∧ result.2.toNat < scalarOrder ∧
      Curve.verify ((secret : ZMod scalarOrder) • Curve.generator) message result.1.toNat result.2.toNat = true := by
  apply ECDSA.signWithNonce_correct secret message nonce secretRange nonceRange
  rw [← signWithNonce_eq secret message nonce nonceRange, returned]
  rfl

/-- Canonical integer coordinates have exactly their usual field values;
the integer-to-natural representation does not truncate a negative value. -/
theorem canonical_toNat (value : Int) (range : 0 ≤ value ∧ value < (fieldPrime : Int)) :
    value.toNat = (value : Fp).val := by
  have equality := canonical_eq fieldPrime value (((value : Fp).val : Nat) : Int) range
    ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (ZMod.val_lt _)⟩ (by simp)
  exact congrArg Int.toNat equality

def integerCoordinates (pair : Int × Int) : Curve.Coordinates := ⟨pair.1.toNat, pair.2.toNat⟩

theorem coordinates_eq {result : Option (Int × Int)} {point : Curve.Point}
    (canonical : ∀ pair, result = some pair → AffineCanonical pair)
    (same : result.map castAffine = Curve.coordinates point) :
    result.map integerCoordinates = OrdinarySignature.affine point := by
  cases point with
  | zero =>
      cases result with
      | none => rfl
      | some pair => contradiction
  | some x y valid =>
      cases result with
      | none => contradiction
      | some pair =>
          have equality := Option.some.inj same
          have range := canonical pair rfl
          have xEq := congrArg Prod.fst equality
          have yEq := congrArg Prod.snd equality
          change (pair.1 : Fp) = x at xEq
          change (pair.2 : Fp) = y at yEq
          change some (⟨pair.1.toNat, pair.2.toNat⟩ : Curve.Coordinates) = some ⟨x.val, y.val⟩
          rw [canonical_toNat _ range.1, canonical_toNat _ range.2, xEq, yEq]

/-- The actual integer multiplication result is compressed by the same
proved source serializer, without supplying a public point as a premise. -/
def publicKey (secret : Nat) : Option PublicKey :=
  ((SourceIntegerMul.mul (secret : Int)).map integerCoordinates).map SourceSerialization.compressed

theorem mul_coordinates (secret : Nat) :
    (SourceIntegerMul.mul (secret : Int)).map integerCoordinates =
      OrdinarySignature.affine (OrdinarySignature.publicPoint secret) :=
  coordinates_eq
    (SourceIntegerMul.mul_canonical (secret : Int) (some SourceIntegerMul.generatorPair))
    (SourceIntegerMul.mul_generator_nat secret)

theorem publicKey_eq (secret : Nat) : publicKey secret = OrdinarySignature.publicKey secret :=
  congrArg (Option.map SourceSerialization.compressed) (mul_coordinates secret)

/-- The same finite RFC6979 source search now invokes the literal integer
signing arithmetic and converts only its canonical scalar output. -/
def scalars (fuel secret message : Nat) : Option (Nat × Nat) := do
  let nonce ← RFC6979.search RFC6979.hmacSha256 fuel (RFC6979.seeded RFC6979.hmacSha256 secret message)
  (signWithNonce secret message nonce).map naturalPair

theorem scalars_eq (fuel secret message : Nat) :
    scalars fuel secret message = RFC6979.concreteSign fuel secret message := by
  unfold scalars RFC6979.concreteSign RFC6979.sign
  cases found : RFC6979.search RFC6979.hmacSha256 fuel (RFC6979.seeded RFC6979.hmacSha256 secret message) with
  | none => rfl
  | some nonce => exact signWithNonce_eq secret message nonce (RFC6979.search_valid found)

def bytes (fuel secret message : Nat) (hashType : UInt8 := 1) : Option (Selection.Bytes × Selection.Bytes) := do
  let numbers ← scalars fuel secret message
  let key ← publicKey secret
  pure ((SourceSerialization.signature numbers.1 numbers.2 hashType).bytes, key.bytes)

/-- Exact output byte equality, retaining the same source failure result,
now follows from actual integer arithmetic rather than an assumed mul API. -/
theorem bytes_eq (fuel secret message : Nat) (hashType : UInt8) :
    bytes fuel secret message hashType = OrdinarySignature.sign fuel secret message hashType := by
  unfold bytes OrdinarySignature.sign
  rw [scalars_eq, publicKey_eq]

theorem transaction_verified (context : Sighash.Context) (script : Selection.Bytes)
    {fuel secret : Nat} {signature pub : Selection.Bytes}
    (range : 0 < secret ∧ secret < scalarOrder)
    (returned : bytes fuel secret (unsigned (Sighash.digestBytes Hash.hash256 context script 1)) 1 =
      some (signature, pub)) :
    (Curve.environment Hash.scriptHash Hash.hash256 context).backend.verifyBytes script signature pub = true := by
  apply OrdinarySignature.concrete_transaction_verified context script range
  simpa only [bytes_eq, OrdinarySignature.signTransaction] using returned

end PQSBImprove.Generator.SourceIntegerSign
