/- The independent source-shaped generator feeds the concrete spending checker. -/
module
public import PQSBImprove.Transaction.KnowledgeSoundness
public import PQSBImprove.Generator.Refinement

@[expose] public section
namespace PQSBImprove.Transaction
open Selection Segwit

/-- Build the expected lock using the independent source model, then check the
actual raw transaction and its actual witness script. -/
def verifyGenerated (pool : Bytecode.CommitmentPool) (first : Nat) (pub raw : Bytes)
    (index : Nat) (coins : UtxoSet) : Bool :=
  match Generator.Source.script (Bytecode.poolBytes pool) pub (limits first) with
  | none => false
  | some expected =>
    match prepare raw index coins with
    | none => false
    | some prepared =>
      decide (prepared.output.script = p2wsh Hash.sha256 expected) &&
        verifyNative Hash.sha256 (concreteEnvironment prepared.context).backend.crypto
          prepared.input.scriptSig prepared.output.script prepared.wire

/-- Universal checker equality follows from generator refinement, with arbitrary
pool, public-key and transaction bytes. No external Python behavior is assumed. -/
theorem verifyGenerated_eq_concrete (pool : Bytecode.CommitmentPool) {first : Nat}
    (supported : first ∈ [55, 56, 57, 58]) (pub : Bytes) (pubBound : pub.length ≤ 75)
    (raw : Bytes) (index : Nat) (coins : UtxoSet) :
    verifyGenerated pool first pub raw index coins = verifyConcrete pool first pub raw index coins := by
  unfold verifyGenerated
  rw [Generator.script_eq_fullBytes pool supported pub pubBound]
  rfl

theorem generated_acceptance (pool : Bytecode.CommitmentPool) {first : Nat}
    (supported : first ∈ [55, 56, 57, 58]) (pub : Bytes) (pubBound : pub.length ≤ 75)
    (raw : Bytes) (index : Nat) (coins : UtxoSet)
    (accepted : verifyGenerated pool first pub raw index coins = true) :
    verifyConcrete pool first pub raw index coins = true := by
  rwa [verifyGenerated_eq_concrete pool supported pub pubBound raw index coins] at accepted

end PQSBImprove.Transaction
