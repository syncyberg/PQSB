/- Raw native-P2WSH soundness with concrete hashes and secp256k1.
Ledger validity and Core C++ refinement are distinct from this reference checker. -/
module
public import PQSBImprove.Transaction.Spend
public import PQSBImprove.Hash.TransactionDomains

@[expose] public section
namespace PQSBImprove.Transaction
open Selection Segwit ECDSA

/-- Preserve the complete P6 conclusion, including the same actual selected
commitments, original witness positions, and all 33 ECV checks. -/
def FixedSoundness (environment : ECDSA.Environment Curve.Point)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (witness : Stack) : Prop :=
  ∃ beforeGates frames signature w es ts rest selectedStack raws,
    frames.length = 8 ∧ witness.length = 44 ∧
    beforeGates = frames.flatMap Frame.stack ++ [signature] ∧
    ECVGates environment (encode (finalCode pub)) (limits first) (fullBytes pool first pub) frames ∧
    SpendSignature environment
      (finalContext (limits first) (fullBytes pool first pub) (encode (finalCode pub))) signature pub ∧
    Eval ScriptNum.codec environment.backend.crypto.hash
      (Bytecode.signatureSemantics (environment.backend.crypto.atContext (fullBytes pool first pub))
        (environment.backend.key_length _))
      (programCode selectionProgram) (Bytecode.poolBytes pool ++ witness) selectedStack ∧
    Execution ScriptNum.decode environment.backend.crypto.hash selectionProgram (Bytecode.poolBytes pool ++ witness)
      selectedStack raws (selectedOrder es ts) ∧
    PQSB.tagPoolRunDepth (Bytecode.poolBytes pool) w = some (es, ts, rest) ∧
    WitnessRun environment.backend.crypto.hash (selectionWitnessActions es ts) witness beforeGates ∧
    OpeningsBound environment.backend.crypto.hash witness frames es ∧ TagsBound environment.backend.crypto.hash witness ts

theorem FixedSoundness.witness_length {environment : ECDSA.Environment Curve.Point}
    {pool : Bytecode.CommitmentPool} {first : Nat} {pub : Bytes} {witness : Stack}
    (sound : FixedSoundness environment pool first pub witness) : witness.length = 44 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, length, _⟩ := sound
  exact length

def concreteEnvironment (context : Sighash.Context) : ECDSA.Environment Curve.Point :=
  Curve.environment Hash.scriptHash Hash.hash256 context

def verifyConcrete (pool : Bytecode.CommitmentPool) (first : Nat)
    (pub raw : Bytes) (index : Nat) (coins : UtxoSet) : Bool :=
  verifyPQSB Hash.sha256 Hash.scriptHash Hash.hash256 pool first pub raw index coins

/-- Acceptance either gives the full PQSB conclusion under the context derived
from these exact bytes/UTXO lookup, or exposes distinct expected/actual scripts
with the same concrete SHA256 digest. No global hash injectivity is assumed. -/
theorem concrete_spend_sound (pool : Bytecode.CommitmentPool) {first : Nat}
    (supported : first ∈ [55, 56, 57, 58]) (pub : Bytes) (pubSize : pub.length ≤ 75)
    (raw : Bytes) (index : Nat) (coins : UtxoSet)
    (accepted : verifyConcrete pool first pub raw index coins = true) :
    ∃ prepared : Prepared raw index coins,
      prepare raw index coins = some prepared ∧
      prepared.output.script = p2wsh Hash.sha256 (fullBytes pool first pub) ∧
      ((∃ (actual : Bytes) (stack : Stack), prepared.wire = stack.reverse ++ [actual] ∧
          actual.length ≤ 10000 ∧ prepared.input.scriptSig = [] ∧
          HashCollision Hash.sha256 (fullBytes pool first pub) actual) ∨
        ∃ witness : Stack, prepared.wire = witness.reverse ++ [fullBytes pool first pub] ∧
          prepared.input.scriptSig = [] ∧ prepared.wire.length = 45 ∧
          (∀ item ∈ witness, item.length ≤ 520) ∧
          FixedSoundness (concreteEnvironment prepared.context) pool first pub witness) := by
  obtain ⟨prepared, found, locking, checked⟩ :=
    verifyPQSB_prepared Hash.sha256 Hash.scriptHash Hash.hash256 pool first pub raw index coins accepted
  refine ⟨prepared, found, locking, ?_⟩
  rcases native_expected_script_or_collision Hash.sha256
      (concreteEnvironment prepared.context).backend.crypto (fullBytes pool first pub)
      prepared.input.scriptSig prepared.wire checked with collision | same
  · exact Or.inl collision
  · obtain ⟨witness, wireEq, envelope, ran⟩ := same
    have sound : FixedSoundness (concreteEnvironment prepared.context) pool first pub witness :=
      secp256k1_full_script_sound Hash.scriptHash Hash.hash256 prepared.context
        pool supported pub pubSize witness ran
    refine Or.inr ⟨witness, wireEq, envelope.1, ?_, envelope.2.2.2, sound⟩
    simp [wireEq, sound.witness_length]

end PQSBImprove.Transaction
