/- The actual 113-root generated setup discharges the public-pool equality
needed by the recovered raw-spend theorem. All setup, caller, verifier and
completion queries belong to one execution with one final cache. The proof
retains the original caller result and never restarts from an empty verifier
cache. Its conclusion is deterministic; probability and public-interface
composition remain separate. -/
import PQSBImprove.Security.RawAcceptedPrefix
import PQSBImprove.Security.GeneratedRecovered

set_option maxRecDepth 4096

namespace PQSBImprove.Security.GeneratedAcceptedPrefix
open OracleComp OracleSpec Selection Segwit Transaction Sighash Generator
open TypedHashChain ByteOracleDomains ByteDoubleHash CompletionExecution WitnessLocality
open LazyDoubleHash CausalByteHistory RawAcceptedPrefix

variable {bound : Nat} {Value : Type}

attribute [local irreducible] GeneratedRecovered.client RawAcceptedPrefix.complete

/-- Appending the verifier and one completion preserves the literal setup
prefix, even when the caller is adaptive in every root reply. -/
theorem complete_prefix (large : 4000000 ≤ bound) (terminal : Input bound → Terminal)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (coins : UtxoSet) (candidate : Value → Candidate)
    (cells : Equiv.Perm KeyMaterial.Cell) (offsets : KeyMaterial.Cell → KeyMaterial.Offset)
    (continuation : List Middle → OracleComp (byteSpec bound) Value) :
    RawAcceptedPrefix.complete large terminal pool first pub pubFits coins candidate
      (GeneratedRecovered.client (by omega) cells offsets continuation) =
      GeneratedRecovered.client (by omega) cells offsets
        (fun roots => RawAcceptedPrefix.complete large terminal pool first pub pubFits coins candidate (continuation roots)) := by
  simp only [RawAcceptedPrefix.complete, shaComplete, RawAcceptedPrefix.program,
    GeneratedRecovered.client, bind_assoc]

/-- The original generated root prefix provides the exact reference pool in
the recovered interpretation of this same completed execution. -/
theorem pool_eq (large : 4000000 ≤ bound) (terminal : Input bound → Terminal)
    (cells : Equiv.Perm KeyMaterial.Cell) (offsets : KeyMaterial.Cell → KeyMaterial.Offset)
    (first : Nat) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (coins : UtxoSet) (candidate : Value → Candidate)
    (continuation : List Middle → OracleComp (byteSpec bound) Value)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (flat : Outside32 bound → Middle) :
    let pool := GeneratedPool.pool (by omega) cells offsets alpha (GeneratedRecovered.terminalBytes terminal)
    let client := GeneratedRecovered.client (by omega) cells offsets continuation
    let result := RawAcceptedPrefix.observation large terminal pool first pub pubFits coins candidate client alpha beta flat
    result.2.failed = false →
      pool = referencePool (OraclePrimitives.algorithms (byteSource (by omega) result.2, terminal)).scriptHash
        (ReferenceKeys.references cells offsets) := by
  dsimp only
  intro good
  let pool := GeneratedPool.pool (by omega : 60 ≤ bound) cells offsets alpha (GeneratedRecovered.terminalBytes terminal)
  let next := fun roots => RawAcceptedPrefix.complete large terminal pool first pub pubFits coins candidate (continuation roots)
  have whole := complete_prefix large terminal pool first pub pubFits coins candidate cells offsets continuation
  have afterGood : (PrefixCounting.observation alpha beta flat
      (compile bound (by omega) (GeneratedRecovered.client (by omega) cells offsets next)) (empty _ _)).2.failed = false := by
    rw [← whole]
    exact good
  have same := GeneratedRecovered.primitive_pool (by omega) cells offsets alpha beta flat terminal next afterGood
  dsimp only at same
  rw [← whole] at same
  exact same.symm

/-- No pool-equality, trace, metadata-interpretation or Completion premise
remains. Raw collision and commitment-authentication exceptions are retained
alongside the actual accepted-prefix transfer for the generated construction. -/
theorem recovered (large : 4000000 ≤ bound) (terminal : Input bound → Terminal)
    (cells : Equiv.Perm KeyMaterial.Cell) (offsets : KeyMaterial.Cell → KeyMaterial.Offset)
    {first : Nat} (supported : first ∈ [55, 56, 57, 58]) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (coins : UtxoSet) (candidate : Value → Candidate)
    (continuation : List Middle → OracleComp (byteSpec bound) Value)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (flat : Outside32 bound → Middle) :
    let pool := GeneratedPool.pool (by omega) cells offsets alpha (GeneratedRecovered.terminalBytes terminal)
    let client := GeneratedRecovered.client (by omega) cells offsets continuation
    let result := RawAcceptedPrefix.observation large terminal pool first pub pubFits coins candidate client alpha beta flat
    let tables : FullTables bound := (byteSource (by omega) result.2, terminal)
    result.2.failed = false → result.1.1.2.1 = true →
      RawCollisionBound.Collision (unlabel (by omega) result.1.2) ∨
        ∃ proof : RawAcceptedPrefix.Evidence tables (ReferenceKeys.references cells offsets) first pub coins candidate result.1.1,
          proof.Outcome large tables (ReferenceKeys.references cells offsets) pool supported pub pubFits coins candidate client
            alpha beta flat result.1.1 := by
  dsimp only
  intro good accepted
  exact RawAcceptedPrefix.recovered large terminal (ReferenceKeys.references cells offsets) _ supported pub pubFits coins candidate _
    alpha beta flat (pool_eq large terminal cells offsets first pub pubFits coins candidate continuation alpha beta flat good)
    good accepted

end PQSBImprove.Security.GeneratedAcceptedPrefix
