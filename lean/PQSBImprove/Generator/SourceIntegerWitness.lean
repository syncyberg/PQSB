/- Forward gate execution using actual integer scalar multiplication for
the source item keys and actual integer ECDSA arithmetic for the ordinary
signature. These exact source bytes refine the previously proved tail.
Commitment selection and foreign runtime execution remain separate. -/
import PQSBImprove.Generator.SourceIntegerSign
import PQSBImprove.Generator.SourceGate

namespace PQSBImprove.Generator.SourceIntegerWitness
open Selection Encoding Curve Segwit KeyMaterial UniqueSigning

/-- The two source item scalars drive the exported integer mul routine;
its returned canonical coordinates are compressed by the source serializer. -/
def frame (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    (z0 z1 : Nat) (candidate : Candidate) : Option Frame := do
  let numbers ← SourceItems.items z0 z1 (generated cells offsets candidate.2) candidate.1
  let a ← (SourceIntegerMul.mul (numbers.a : Int)).map SourceIntegerSign.integerCoordinates
  let b ← (SourceIntegerMul.mul (numbers.b : Int)).map SourceIntegerSign.integerCoordinates
  pure (WitnessAssembly.frame numbers a b (ReferenceKeys.references cells offsets candidate.2).bytes)

theorem frame_eq (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    (z0 z1 : Nat) (candidate : Candidate) :
    frame cells offsets z0 z1 candidate = SourceGate.frame cells offsets z0 z1 candidate := by
  unfold frame SourceGate.frame
  simp only [SourceIntegerSign.mul_coordinates]

theorem frame_present (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    {z0 z1 : Nat} {candidate : Candidate} {numbers : SourceItems.Numbers}
    (returned : SourceItems.items z0 z1 (generated cells offsets candidate.2) candidate.1 = some numbers) :
    ∃ output, frame cells offsets z0 z1 candidate = some output := by
  rw [frame_eq]
  exact SourceGate.frame_present cells offsets returned

/-- All33 checks execute on the exact source integer witness bytes. Source
candidate tests, successful source arithmetic and finite RFC search remain
the inputs; verifier success and scalar-multiplication correctness do not. -/
theorem signed_eight (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    (hash160 : Bool → Bytes → Fin 20 → UInt8) (hash : Sighash.Hash256)
    (context : Sighash.Context) (pool : Bytecode.CommitmentPool)
    {first : Nat} (supported : first ∈ [55, 56, 57, 58])
    (assignment : Fin 8 → Candidate) (frames : Fin 8 → Frame)
    {fuel secret : Nat} {ordinary pub : Bytes}
    (range : 0 < secret ∧ secret < scalarOrder)
    (signed : SourceIntegerSign.bytes fuel secret
      (unsigned (Sighash.digestBytes hash context (Sighash.actualGateContext pool first pub 8) 1)) 1 =
      some (ordinary, pub))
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
  apply SourceGate.signed_eight cells offsets hash160 hash context pool supported assignment frames range
  · simpa only [SourceIntegerSign.bytes_eq, OrdinarySignature.signTransaction] using signed
  · exact accepted
  · intro index
    simpa only [frame_eq] using returned index

end PQSBImprove.Generator.SourceIntegerWitness
