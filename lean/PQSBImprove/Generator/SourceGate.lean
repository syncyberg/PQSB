/- Actual source items and encoded reference openings imply all four byte
checks of one ECDSA gate. Public points and valid compressed encodings are
computed from the returned source scalars; successful source candidates
supply the exact short DER length. No verifier acceptance is a premise.

This is the concrete group-action reference path. The native scalar-window
routine and Python runtime require their separate implementation refinements. -/
import PQSBImprove.Generator.WitnessGates

namespace PQSBImprove.Generator.SourceGate
open Selection Encoding Segwit KeyMaterial UniqueSigning

theorem numbers_values {z0 z1 scalar : Nat} {negative : Bool} {numbers : SourceItems.Numbers}
    (returned : SourceItems.items z0 z1 scalar negative = some numbers) :
    numbers = ⟨folded z0 z1 scalar negative,
      SourceItems.sourceA z1 scalar negative, SourceItems.sourceB z0 scalar negative⟩ := by
  dsimp only [SourceItems.items] at returned
  split at returned
  · contradiction
  · exact (Option.some.inj returned).symm

theorem numbers_points {z0 z1 scalar : Nat} {negative : Bool} {numbers : SourceItems.Numbers}
    (returned : SourceItems.items z0 z1 scalar negative = some numbers) :
    OrdinarySignature.publicPoint numbers.a = SourceItems.keyA z1 scalar negative • Curve.generator ∧
    OrdinarySignature.publicPoint numbers.b = SourceItems.keyB z0 scalar negative • Curve.generator := by
  rw [numbers_values returned]
  constructor
  · simp only [OrdinarySignature.publicPoint, SourceItems.sourceA_eq, ZMod.natCast_zmod_val]
  · simp only [OrdinarySignature.publicPoint, SourceItems.sourceB_eq, ZMod.natCast_zmod_val]

/-- Source order: numeric items, the two scalar multiples, compressed
encoding, and insertion of the selected generated reference opening. -/
def frame (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    (z0 z1 : Nat) (candidate : Candidate) : Option Frame := do
  let numbers ← SourceItems.items z0 z1 (generated cells offsets candidate.2) candidate.1
  let a ← OrdinarySignature.affine (OrdinarySignature.publicPoint numbers.a)
  let b ← OrdinarySignature.affine (OrdinarySignature.publicPoint numbers.b)
  pure (WitnessAssembly.frame numbers a b (ReferenceKeys.references cells offsets candidate.2).bytes)

theorem frame_present (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    {z0 z1 : Nat} {candidate : Candidate} {numbers : SourceItems.Numbers}
    (returned : SourceItems.items z0 z1 (generated cells offsets candidate.2) candidate.1 = some numbers) :
    ∃ output, frame cells offsets z0 z1 candidate = some output := by
  have present : (SourceItems.items z0 z1 (generated cells offsets candidate.2) candidate.1).isSome = true := by
    rw [returned]; rfl
  have points := (SourceItems.items_curve_nonzero _ _ _ _).mp present
  obtain ⟨a, aEq⟩ := OrdinarySignature.affine_present ((numbers_points returned).1.symm ▸ points.1)
  obtain ⟨b, bEq⟩ := OrdinarySignature.affine_present ((numbers_points returned).2.symm ▸ points.2)
  exact ⟨WitnessAssembly.frame numbers a b (ReferenceKeys.references cells offsets candidate.2).bytes,
    by simp only [frame, returned, bind, Option.bind, aEq, bEq, pure]⟩

theorem frame_explicit (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    {z0 z1 : Nat} {candidate : Candidate} {output : Frame}
    (returned : frame cells offsets z0 z1 candidate = some output) :
    ∃ numbers a b,
      SourceItems.items z0 z1 (generated cells offsets candidate.2) candidate.1 = some numbers ∧
      OrdinarySignature.affine (OrdinarySignature.publicPoint numbers.a) = some a ∧
      OrdinarySignature.affine (OrdinarySignature.publicPoint numbers.b) = some b ∧
      output = WitnessAssembly.frame numbers a b (ReferenceKeys.references cells offsets candidate.2).bytes := by
  unfold frame at returned
  cases items : SourceItems.items z0 z1 (generated cells offsets candidate.2) candidate.1 with
  | none => simp only [items, bind, Option.bind] at returned; contradiction
  | some numbers =>
    cases aEq : OrdinarySignature.affine (OrdinarySignature.publicPoint numbers.a) with
    | none => simp only [items, bind, Option.bind, aEq] at returned; contradiction
    | some a =>
      cases bEq : OrdinarySignature.affine (OrdinarySignature.publicPoint numbers.b) with
      | none => simp only [items, bind, Option.bind, aEq, bEq] at returned; contradiction
      | some b =>
        exact ⟨numbers, a, b, rfl, aEq, bEq,
          (Option.some.inj (by simpa only [items, bind, Option.bind, aEq, bEq, pure] using returned)).symm⟩

theorem bytes_verified (hash160 : Bool → Bytes → Fin 20 → UInt8)
    (hash : Sighash.Hash256) (context : Sighash.Context) (script bytes pub : Bytes)
    (signature : Signature) (key : PublicKey) (point : Curve.Point)
    (parsed : parseSignature bytes = some signature) (keyParsed : parsePublicKey pub = some key)
    (bounded : signature.InRange) (decoded : Curve.decodePoint key = some point)
    (ecv : PQSB.ECV Curve.generator Curve.xcoord point
      ((Curve.environment hash160 hash context).message script signature.hashType) signature.r signature.s) :
    (Curve.environment hash160 hash context).backend.crypto.verify script bytes pub = true := by
  have checked := (Curve.environment_verify_iff hash160 hash context script signature key).mpr
    ⟨point, decoded, ecv⟩
  exact ((Curve.environment hash160 hash context).backend.verify_iff script bytes pub).mpr
    ⟨signature, key, parsed, keyParsed, bounded, checked⟩

/-- Parsed DER and an actual computed point turn ECV into the implemented
byte verifier. Coordinate validity is derived from affine extraction. -/
theorem encoded_verified (hash160 : Bool → Bytes → Fin 20 → UInt8)
    (hash : Sighash.Hash256) (context : Sighash.Context) (script bytes : Bytes)
    (signature : Signature) (point : Curve.Point) (encoded : Curve.Coordinates)
    (parsed : parseSignature bytes = some signature) (bounded : signature.InRange)
    (found : OrdinarySignature.affine point = some encoded)
    (ecv : PQSB.ECV Curve.generator Curve.xcoord point
      ((Curve.environment hash160 hash context).message script signature.hashType) signature.r signature.s) :
    (Curve.environment hash160 hash context).backend.crypto.verify script bytes
      (SourceSerialization.compressed encoded).bytes = true := by
  obtain ⟨valid, same⟩ := OrdinarySignature.affine_sound found
  have decoded : Curve.decodePoint (SourceSerialization.compressed encoded) = some point := by
    rw [SourceSerialization.compressed_decoded encoded valid, same]
  exact bytes_verified hash160 hash context script bytes (SourceSerialization.compressed encoded).bytes
    signature (SourceSerialization.compressed encoded) point parsed
    (SourceSerialization.compressed_parsed encoded) bounded decoded ecv

theorem checks (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    (hash160 : Bool → Bytes → Fin 20 → UInt8) (hash : Sighash.Hash256)
    (context : Sighash.Context) (before after : Bytes)
    {length : Nat} {candidate : Candidate} {output : Frame}
    (bounded : length ≤ 59)
    (accepted : SourcePass cells offsets length
      ((Curve.environment hash160 hash context).messageNat after 1)
      ((Curve.environment hash160 hash context).messageNat before 1) candidate)
    (returned : frame cells offsets
      ((Curve.environment hash160 hash context).messageNat after 1)
      ((Curve.environment hash160 hash context).messageNat before 1) candidate = some output) :
    GateChecks (Curve.environment hash160 hash context).backend.crypto before after length output := by
  obtain ⟨numbers, a, b, items, aEq, bEq, rfl⟩ := frame_explicit cells offsets returned
  have present : (SourceItems.items
      ((Curve.environment hash160 hash context).messageNat after 1)
      ((Curve.environment hash160 hash context).messageNat before 1)
      (generated cells offsets candidate.2) candidate.1).isSome = true := by
    rw [items]; rfl
  have curves := SourceItems.source_items_ecv cells offsets accepted present
  dsimp only at curves
  have points := numbers_points items
  rw [points.1] at aEq
  rw [points.2] at bEq
  have short := WitnessAssembly.short_signature cells offsets bounded accepted items a b
    (ReferenceKeys.references cells offsets candidate.2).bytes
  have shortValue := WitnessAssembly.items_short items
  have positive : 0 < numbers.shortScalar := by
    rw [shortValue]
    exact sourcePass_nonzero cells offsets accepted
  have upper : numbers.shortScalar < scalarOrder := by
    rw [shortValue]
    exact (accepted.2.2.trans (upperBound_le_radius bounded)).trans_lt
      (by decide +kernel : radius < scalarOrder)
  have shortRange := SourceSerialization.signature_inRange PQSB.secpR_pos positive PQSB.secpR_lt upper 1
  have rootECV (script : Bytes) (point : Curve.Point)
      (ecv : PQSB.ECV Curve.generator Curve.xcoord point
        ((Curve.environment hash160 hash context).message script 1) SourceItems.rScalar
        (generated cells offsets candidate.2)) :
      PQSB.ECV Curve.generator Curve.xcoord point
        ((Curve.environment hash160 hash context).message script
          (ReferenceKeys.references cells offsets candidate.2).signature.hashType)
        (ReferenceKeys.references cells offsets candidate.2).signature.r
        (ReferenceKeys.references cells offsets candidate.2).signature.s := by
    rw [(ReferenceKeys.references cells offsets candidate.2).sighashAll,
      (ReferenceKeys.references cells offsets candidate.2).fixedR, ReferenceKeys.references_scalar]
    exact ecv
  have shortECV (script : Bytes) (point : Curve.Point)
      (ecv : PQSB.ECV Curve.generator Curve.xcoord point
        ((Curve.environment hash160 hash context).message script 1) SourceItems.rScalar
        (folded ((Curve.environment hash160 hash context).messageNat after 1)
          ((Curve.environment hash160 hash context).messageNat before 1)
          (generated cells offsets candidate.2) candidate.1)) :
      PQSB.ECV Curve.generator Curve.xcoord point
        ((Curve.environment hash160 hash context).message script
          (SourceSerialization.signature PQSB.secpR numbers.shortScalar).hashType)
        (SourceSerialization.signature PQSB.secpR numbers.shortScalar).r
        (SourceSerialization.signature PQSB.secpR numbers.shortScalar).s := by
    rw [(SourceSerialization.signature_values _ _ _).1, (SourceSerialization.signature_values _ _ _).2, shortValue]
    exact ecv
  refine ⟨?_, short.2, ?_, ?_, ?_⟩
  · exact encoded_verified hash160 hash context before _ _ _ a
      (ReferenceKeys.references cells offsets candidate.2).parsed
      (ReferenceKeys.references cells offsets candidate.2).inRange aEq (rootECV before _ curves.1)
  · exact encoded_verified hash160 hash context before _ _ _ b short.1 shortRange bEq
      (shortECV before _ curves.2.2.2)
  · exact encoded_verified hash160 hash context after _ _ _ b
      (ReferenceKeys.references cells offsets candidate.2).parsed
      (ReferenceKeys.references cells offsets candidate.2).inRange bEq (rootECV after _ curves.2.1)
  · exact encoded_verified hash160 hash context after _ _ _ a short.1 shortRange aEq
      (shortECV after _ curves.2.2.1)

theorem frame_opening (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    {z0 z1 : Nat} {candidate : Candidate} {output : Frame}
    (returned : frame cells offsets z0 z1 candidate = some output) :
    output.opening = (ReferenceKeys.references cells offsets candidate.2).bytes := by
  obtain ⟨_, _, _, _, _, _, rfl⟩ := frame_explicit cells offsets returned
  rfl

/-- All 32 gate checks and the ordinary CHECKSIG now follow from the actual
eight source candidate tests, successful encoded item results and successful
finite RFC6979 signing. There is no byte-verifier or execution premise. The
entry stack is precisely the post-selection projection of WitnessAssembly. -/
theorem signed_eight (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    (hash160 : Bool → Bytes → Fin 20 → UInt8) (hash : Sighash.Hash256)
    (context : Sighash.Context) (pool : Bytecode.CommitmentPool)
    {first : Nat} (supported : first ∈ [55, 56, 57, 58])
    (assignment : Fin 8 → Candidate) (frames : Fin 8 → Frame)
    {fuel secret : Nat} {ordinary pub : Bytes}
    (range : 0 < secret ∧ secret < scalarOrder)
    (signed : OrdinarySignature.signTransaction hash context
      (Sighash.actualGateContext pool first pub 8) fuel secret 1 = some (ordinary, pub))
    (accepted : ∀ index : Fin 8, SourcePass cells offsets (gateLimit first index)
      ((Curve.environment hash160 hash context).messageNat
        (Sighash.actualGateContext pool first pub index.succ) 1)
      ((Curve.environment hash160 hash context).messageNat
        (Sighash.actualGateContext pool first pub index.castSucc) 1) (assignment index))
    (returned : ∀ index : Fin 8, frame cells offsets
      ((Curve.environment hash160 hash context).messageNat
        (Sighash.actualGateContext pool first pub index.succ) 1)
      ((Curve.environment hash160 hash context).messageNat
        (Sighash.actualGateContext pool first pub index.castSucc) 1)
      (assignment index) = some (frames index)) :
    run (Curve.environment hash160 hash context).backend.crypto
      (decorate (tailCode (limits first) pub) [])
      ⟨(List.ofFn frames).flatMap Frame.stack ++ [ordinary], fullBytes pool first pub⟩ =
      some ⟨[[1]], OrdinaryWitness.scriptCode pub⟩ := by
  apply WitnessGates.signed_eight hash160 hash context pool first frames range signed
  intro index
  exact checks cells offsets hash160 hash context _ _ (gateLimit_le supported index)
    (accepted index) (returned index)

end PQSBImprove.Generator.SourceGate
