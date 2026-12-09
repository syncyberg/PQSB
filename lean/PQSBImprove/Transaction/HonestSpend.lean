/- Complete honest raw-spend acceptance from actual source observations.
The signed context is derived from the same transaction fields and found
UTXO. Source tag planning, integer item construction and finite ordinary
signing supply the witness; no Script/verifier acceptance is a premise.
This proves the local reference spending checker, not ledger validity or
foreign runtime equivalence. -/
import PQSBImprove.Transaction.HonestSerialization
import PQSBImprove.Transaction.Generated
import PQSBImprove.Generator.WitnessComplete

namespace PQSBImprove.Transaction.HonestSpend
open Selection Encoding Curve Segwit Generator KeyMaterial UniqueSigning

variable (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    (version : UInt32) (input : Sighash.Input) (output : Sighash.Output) (locktime : UInt32)
    (coins : UtxoSet) (coin : Coin)

local notation "pool" => referencePool Hash.scriptHash (ReferenceKeys.references cells offsets)
local notation "ctx" => HonestSerialization.context version input output locktime coin.output.value

theorem assembled {first : Nat} (supported : first ∈ [55, 56, 57, 58])
    (assignment : Fin 8 → Candidate) (frames : Fin 8 → Frame)
    (numbers : Fin 8 → Nat) (tags : Fin 3 → Fin 113) (remaining : List (Fin 113))
    (plan : PQSB.tagPoolRun (List.finRange 113) (fun index => (assignment index).2) tags = some (numbers, remaining))
    {fuel secret : Nat} {ordinary pub : Bytes}
    (range : 0 < secret ∧ secret < scalarOrder)
    (signed : SourceIntegerSign.bytes fuel secret
      (unsigned (Sighash.digestBytes Hash.hash256 ctx (Sighash.actualGateContext pool first pub 8) 1)) 1 =
      some (ordinary, pub))
    (accepted : ∀ index : Fin 8, SourcePass cells offsets (gateLimit first index)
      ((Curve.environment Hash.scriptHash Hash.hash256 ctx).messageNat
        (Sighash.actualGateContext pool first pub index.succ) 1)
      ((Curve.environment Hash.scriptHash Hash.hash256 ctx).messageNat
        (Sighash.actualGateContext pool first pub index.castSucc) 1) (assignment index))
    (returned : ∀ index : Fin 8, SourceIntegerWitness.frame cells offsets
      ((Curve.environment Hash.scriptHash Hash.hash256 ctx).messageNat
        (Sighash.actualGateContext pool first pub index.succ) 1)
      ((Curve.environment Hash.scriptHash Hash.hash256 ctx).messageNat
        (Sighash.actualGateContext pool first pub index.castSucc) 1)
      (assignment index) = some (frames index))
    (outputBound : output.script.length ≤ 42) (found : lookup input.previous coins = some coin)
    (locking : coin.output.script = p2wsh Hash.sha256 (fullBytes pool first pub)) :
    let wire := WitnessAssembly.wire frames numbers
      (fun group => referenceTag (ReferenceKeys.references cells offsets (tags group))) ordinary (fullBytes pool first pub)
    let raw := (HonestSerialization.transaction version input output locktime wire).bytes
    verifyConcrete pool first pub raw 0 coins = true ∧
      verifyGenerated pool first pub raw 0 coins = true := by
  dsimp only
  have constructed := WitnessComplete.assembled cells offsets Hash.hash256 ctx supported
    assignment frames numbers tags remaining plan range signed accepted returned
  have pubFits : pub.length ≤ 75 := by have size := constructed.2.2.1; omega
  have bounded := constructed.2.1
  have checked := HonestSerialization.verify_assembled_eq Hash.sha256 Hash.scriptHash Hash.hash256
    pool first pub pubFits version input output locktime outputBound frames numbers _ ordinary bounded coins coin found locking
  have verified : verifyConcrete pool first pub
      (HonestSerialization.transaction version input output locktime
        (WitnessAssembly.wire frames numbers
          (fun group => referenceTag (ReferenceKeys.references cells offsets (tags group))) ordinary
          (fullBytes pool first pub))).bytes 0 coins = true := by
    exact checked.trans constructed.1
  refine ⟨verified, ?_⟩
  rw [verifyGenerated_eq_concrete pool supported pub pubFits]
  exact verified

/-- The source's actual first-plan/cap builder result, rather than supplied
plan numbers or selected execution, is sufficient for raw-spend acceptance. -/
theorem built {first : Nat} (supported : first ∈ [55, 56, 57, 58])
    (assignment : Fin 8 → Candidate) (frames : Fin 8 → Frame)
    (oldLeft : Option Nat) {wire : List Bytes} {fuel secret : Nat} {ordinary pub : Bytes}
    (range : 0 < secret ∧ secret < scalarOrder)
    (signed : SourceIntegerSign.bytes fuel secret
      (unsigned (Sighash.digestBytes Hash.hash256 ctx (Sighash.actualGateContext pool first pub 8) 1)) 1 =
      some (ordinary, pub))
    (accepted : ∀ index : Fin 8, SourcePass cells offsets (gateLimit first index)
      ((Curve.environment Hash.scriptHash Hash.hash256 ctx).messageNat
        (Sighash.actualGateContext pool first pub index.succ) 1)
      ((Curve.environment Hash.scriptHash Hash.hash256 ctx).messageNat
        (Sighash.actualGateContext pool first pub index.castSucc) 1) (assignment index))
    (returned : ∀ index : Fin 8, SourceIntegerWitness.frame cells offsets
      ((Curve.environment Hash.scriptHash Hash.hash256 ctx).messageNat
        (Sighash.actualGateContext pool first pub index.succ) 1)
      ((Curve.environment Hash.scriptHash Hash.hash256 ctx).messageNat
        (Sighash.actualGateContext pool first pub index.castSucc) 1)
      (assignment index) = some (frames index))
    (builtWire : (WitnessAssembly.build (ReferenceKeys.references cells offsets)
      (fun index => (assignment index).2) frames ordinary (fullBytes pool first pub) oldLeft).data = some wire)
    (outputBound : output.script.length ≤ 42) (found : lookup input.previous coins = some coin)
    (locking : coin.output.script = p2wsh Hash.sha256 (fullBytes pool first pub)) :
    let raw := (HonestSerialization.transaction version input output locktime wire).bytes
    verifyConcrete pool first pub raw 0 coins = true ∧
      verifyGenerated pool first pub raw 0 coins = true := by
  obtain ⟨plan, _, _, _, path, _, exactWire⟩ := WitnessAssembly.build_success
    (ReferenceKeys.references cells offsets) (fun index => (assignment index).2) frames ordinary
    (fullBytes pool first pub) oldLeft wire builtWire
  have sameFrames := WitnessComplete.bind_frames cells offsets _ _ assignment frames returned
  rw [sameFrames] at exactWire
  subst wire
  exact assembled cells offsets version input output locktime coins coin supported assignment frames
    plan.solution.numbers plan.solution.tags plan.solution.rest path range signed accepted returned
    outputBound found locking

end PQSBImprove.Transaction.HonestSpend
