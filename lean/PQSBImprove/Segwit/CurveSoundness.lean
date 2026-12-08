/- Complete fixed-script soundness with concrete secp256k1 points and decoding.
Hash implementations, transaction provenance, and Core refinement remain open. -/
module
public import PQSBImprove.Curve.Soundness
public import PQSBImprove.Segwit.ECDSASoundness

@[expose] public section
namespace PQSBImprove.Segwit
open Selection Encoding ECDSA

/-- The P5 conclusion with all curve interpretation parameters discharged.
Acceptance is by this concrete Lean backend; Core-to-Lean refinement is separate. -/
theorem secp256k1_full_script_sound
    (hash160 : Bool → Bytes → Fin 20 → UInt8) (hash256 : Sighash.Hash256)
    (transaction : Sighash.Context)
    (pool : Bytecode.CommitmentPool) {first : Nat} (supported : first ∈ [55, 56, 57, 58])
    (pub : Bytes) (pubSize : pub.length ≤ 75) (witness : Stack)
    (accepted : accepts (Curve.environment hash160 hash256 transaction).backend.crypto
      (fullBytes pool first pub) witness = true) :
    let environment := Curve.environment hash160 hash256 transaction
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
      OpeningsBound environment.backend.crypto.hash witness frames es ∧ TagsBound environment.backend.crypto.hash witness ts :=
  ecv_full_script_sound (Curve.environment hash160 hash256 transaction) pool supported pub pubSize witness accepted

end PQSBImprove.Segwit
