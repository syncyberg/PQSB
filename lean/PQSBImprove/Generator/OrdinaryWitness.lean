/- The ordinary signature in the actual assembled witness completes the
last CHECKSIG under the exact eighth CODESEPARATOR suffix. That suffix still
contains the two CHECKSIGVERIFY bytes of the eighth gate. Successful finite
RFC6979 signing supplies verification; no checker acceptance is a premise.

This leaf proves the final ordinary check and preserves its position in the
source-shaped assembly. The preceding selection and eight gates are separate
execution obligations. Native Python/hashlib and signer termination are not
claimed by these reference-interpreter theorems. -/
import PQSBImprove.Generator.OrdinarySignature
import PQSBImprove.Generator.WitnessAssembly
import PQSBImprove.Sighash.Separation

namespace PQSBImprove.Generator.OrdinaryWitness
open Selection Encoding Segwit

/-- The source's final digest includes the two checks after its last separator. -/
def scriptCode (pub : Bytes) : Bytes := [0xad, 0xad] ++ encode (finalCode pub)

theorem last_context (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) :
    Sighash.actualGateContext pool first pub 8 = scriptCode pub := by
  simp [Sighash.actualGateContext, gateContextAt, limits, afterContext,
    gatesCode, encode, scriptCode]

theorem final_context_cons (limit : Nat) (remaining : List Nat) (before tail : Bytes) :
    finalContext (limit :: remaining) before tail = afterContext [] tail := by
  induction remaining generalizing limit before with
  | nil => rfl
  | cons next remaining ih => exact ih next (afterContext (next :: remaining) tail)

theorem final_context (first : Nat) (before pub : Bytes) :
    finalContext (limits first) before (encode (finalCode pub)) = scriptCode pub := by
  rw [limits, final_context_cons]
  rfl

theorem scriptCode_bytes (pub : Bytes) :
    scriptCode pub = [0xad, 0xad, UInt8.ofNat pub.length] ++ pub ++ [0xac] := by
  simp [scriptCode, finalCode, encode, encodeInstruction]

theorem scriptCode_length (pub : Bytes) : (scriptCode pub).length = pub.length + 4 := by
  rw [scriptCode_bytes]
  simp

/-- The ninth source digest and the final interpreter message are identical
before hashing, not merely assumed to have equal SHA256d values. -/
theorem last_preimage (hash : Sighash.Hash256) (context : Sighash.Context)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub before : Bytes) :
    Sighash.actualGatePreimage hash context pool first pub 8 1 =
      Sighash.preimage hash context
        (finalContext (limits first) before (encode (finalCode pub))) 1 := by
  simp only [Sighash.actualGatePreimage, last_context, final_context]

/-- Execute the actual final public-key push and CHECKSIG. Extra stack items
are not discarded: the supplied entry state is exactly the ordinary signature. -/
theorem run_final (crypto : Crypto) (signature pub context : Bytes)
    (verified : crypto.verify context signature pub = true) :
    run crypto (decorate (finalCode pub) []) ⟨[signature], context⟩ =
      some ⟨[[1]], context⟩ := by
  simp [decorate_final, run, exec, Bytecode.execInstruction, verified]

theorem signed_final (hash160 : Bool → Bytes → Fin 20 → UInt8)
    (hash : Sighash.Hash256) (context : Sighash.Context)
    (pool : Bytecode.CommitmentPool) (first : Nat) (before : Bytes)
    {fuel secret : Nat} {ordinary pub : Bytes}
    (range : 0 < secret ∧ secret < scalarOrder)
    (signed : OrdinarySignature.signTransaction hash context
      (Sighash.actualGateContext pool first pub 8) fuel secret 1 = some (ordinary, pub)) :
    run (Curve.environment hash160 hash context).backend.crypto
      (decorate (finalCode pub) [])
      ⟨[ordinary], finalContext (limits first) before (encode (finalCode pub))⟩ =
      some ⟨[[1]], scriptCode pub⟩ := by
  have verified := OrdinarySignature.transaction_verified hash160 hash context
    (Sighash.actualGateContext pool first pub 8) range signed
  rw [last_context] at verified
  rw [final_context]
  exact run_final _ ordinary pub _ verified

/-- Concrete prefix-copy hashing supplies the very same final check after
the source updates the transaction sequence and locktime. -/
theorem incremental_final (context : Sighash.Context) (sequence locktime : UInt32)
    (pool : Bytecode.CommitmentPool) (first : Nat) (before : Bytes)
    {fuel secret : Nat} {ordinary pub : Bytes}
    (range : 0 < secret ∧ secret < scalarOrder)
    (signed : OrdinarySignature.sign fuel secret
      (unsigned (List.ofFn (IncrementalSigningHash.digest context sequence locktime
        (Sighash.actualGateContext pool first pub 8)))) 1 = some (ordinary, pub)) :
    run (Curve.environment Hash.scriptHash Hash.hash256
      (context.withNonce sequence locktime)).backend.crypto
      (decorate (finalCode pub) [])
      ⟨[ordinary], finalContext (limits first) before (encode (finalCode pub))⟩ =
      some ⟨[[1]], scriptCode pub⟩ := by
  have verified := OrdinarySignature.incremental_verified context sequence locktime
    (Sighash.actualGateContext pool first pub 8) range signed
  rw [last_context] at verified
  rw [final_context]
  exact run_final _ ordinary pub _ verified

/-- The successful source first-plan/cap path keeps the signed bytes as the
sole ordinary item. This connects the final check to the returned wire witness,
including its exact script, rather than to a separately chosen signature. -/
theorem built_final (references : Fin 113 → ReferenceOpening) (openings : Fin 8 → Fin 113)
    (frames : Fin 8 → Frame) (oldLeft : Option Nat)
    (hash160 : Bool → Bytes → Fin 20 → UInt8) (hash : Sighash.Hash256)
    (context : Sighash.Context) (pool : Bytecode.CommitmentPool) (first : Nat)
    {fuel secret : Nat} {ordinary pub : Bytes} {output : List Bytes}
    (range : 0 < secret ∧ secret < scalarOrder)
    (signed : OrdinarySignature.signTransaction hash context
      (Sighash.actualGateContext pool first pub 8) fuel secret 1 = some (ordinary, pub))
    (built : (WitnessAssembly.build references openings frames ordinary
      (fullBytes pool first pub) oldLeft).data = some output) :
    ∃ input,
      Transaction.splitWitness output = some (fullBytes pool first pub, input) ∧
      input.length = 44 ∧ input[43]? = some ordinary ∧
      9 ≤ ordinary.length ∧ ordinary.length ≤ 73 ∧ pub.length = 33 ∧
      run (Curve.environment hash160 hash context).backend.crypto
        (decorate (finalCode pub) [])
        ⟨[ordinary], finalContext (limits first) (fullBytes pool first pub) (encode (finalCode pub))⟩ =
        some ⟨[[1]], scriptCode pub⟩ := by
  obtain ⟨plan, _, _, _, _, _, rfl⟩ := WitnessAssembly.build_success references openings frames
    ordinary (fullBytes pool first pub) oldLeft output built
  obtain ⟨lower, upper, pubSize⟩ := OrdinarySignature.sign_lengths range signed
  exact ⟨_, WitnessAssembly.split_wire _ _ _ _ _, WitnessAssembly.stack_length _ _ _ _,
    WitnessAssembly.ordinary_position _ _ _ _, lower, upper, pubSize,
    signed_final hash160 hash context pool first (fullBytes pool first pub) range signed⟩

end PQSBImprove.Generator.OrdinaryWitness
