/- The actual completed public patched post followed by its decoder
returns the pair determined by the same accepted witness and retains the
whole completed cache. The witness is extracted from the actual raw return;
it is never inserted into the executable public program. -/
import PQSBImprove.Security.PostDecoderCache
import PQSBImprove.Security.CompletedWitnessBase

noncomputable section
namespace PQSBImprove.Security.PostDecodedResult
open OracleComp OracleSpec Selection Segwit Transaction
open TypedHashChain ByteOracleDomains ByteDoubleHash LazyDoubleHash DeferredPrivateTables

variable {bound : Nat} {Value : Type}

theorem output (large : 4000000 ≤ bound)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (terminal : Input bound → Terminal) (cache : Cache (Outside32 bound) Middle)
    (invariant : cache.Invariant) (consistent : FlatAgreement.Consistent flat cache)
    (patch : PublicWitnessPrograms.Patch) (references : Fin 113 → ReferenceOpening)
    (pool : Bytecode.CommitmentPool) {first : Nat} (supported : first ∈ [55, 56, 57, 58])
    (pub : Bytes) (pubFits : pub.length ≤ 75) (coins : UtxoSet) (raw : Value → Bytes) (index : Value → Nat)
    (client : OracleComp (SharedBaseQueries.RawSpec bound) Value)
    (good : (PrefixCounting.observation alpha beta flat
      (SourceExecution.compileTyped (by omega) terminal (PublicWitnessPrograms.execute (by omega) patch
        (SourcePostCompletion.checked large terminal pool first pub pubFits coins raw index client))) cache).2.failed = false) :
    let checked := SourcePostCompletion.checked large terminal pool first pub pubFits coins raw index client
    let original := PublicWitnessPrograms.execute (by omega : 32 ≤ bound) patch checked
    let actual := PrefixCounting.observation alpha beta flat (SourceExecution.compileTyped (by omega) terminal original) cache
    let tables : FullTables bound := (CompletionExecution.byteSource (by omega : 32 ≤ bound) actual.2, terminal)
    let modified := PatchedWitnessDecoder.modified (by omega) patch tables
    pool = referencePool (OraclePrimitives.algorithms modified).scriptHash references →
    ∀ proof : RawAcceptedPrefix.Evidence modified references first pub coins (fun value => ⟨raw value, index value⟩)
      (evalWithAnswerFn (QueryImpl.ofFn modified.1)
        (RawAcceptedPrefix.complete large terminal pool first pub pubFits coins (fun value => ⟨raw value, index value⟩)
          (OracleScript.compile terminal client))),
    let decoded := PrefixCounting.observation alpha beta flat
      (SourceExecution.compileTyped (by omega) terminal
        (RecoveredWitnessBase.patchedDecoder (by omega) patch
          (CompletedWitnessBase.output large terminal pool first pub pubFits coins raw index client))) cache
    (decoded.1.1, decoded.2) =
      (PatchedWitnessDecoder.decode (by omega) patch tables ⟨pool, proof.reported.witness⟩, actual.2) := by
  dsimp only
  intro poolEq proof
  let checked := SourcePostCompletion.checked large terminal pool first pub pubFits coins raw index client
  let original := PublicWitnessPrograms.execute (by omega : 32 ≤ bound) patch checked
  let actual := PrefixCounting.observation alpha beta flat (SourceExecution.compileTyped (by omega) terminal original) cache
  let tables : FullTables bound := (CompletionExecution.byteSource (by omega : 32 ≤ bound) actual.2, terminal)
  let modified := PatchedWitnessDecoder.modified (by omega : 32 ≤ bound) patch tables
  let candidate := fun value => RawAcceptedPrefix.Candidate.mk (raw value) (index value)
  have replay := RestoredPostCache.byte_replay (by omega : 32 ≤ bound) alpha beta flat
    (OracleScript.compile terminal original) cache invariant consistent good
  have returned := congrArg Prod.fst replay
  change evalWithAnswerFn (QueryImpl.ofFn tables.1) (OracleScript.compile terminal original) = actual.1.1 at returned
  rw [OracleScript.compile_eval, PublicWitnessPrograms.execute_eval, ← PatchedWitnessDecoder.lift_modified] at returned
  have checkedEval := (congrArg (evalWithAnswerFn (QueryImpl.ofFn modified.1))
    (SourcePostCompletion.checked_compile large terminal pool first pub pubFits coins raw index client)).symm
  have valueEq := congrArg Sigma.fst checkedEval
  rw [RawAcceptedPrefix.original_result large (modified.1, terminal) pool first pub pubFits coins candidate
    (OracleScript.compile terminal client), OracleScript.compile_eval, OracleScript.compile_eval] at valueEq
  have valueEq := valueEq.trans (congrArg Sigma.fst returned)
  have witness := RawWitnessAdapter.completed_output large modified references pool first pub pubFits coins candidate client proof
  rw [RawWitnessAdapter.program_eval] at witness
  have outputEq : RawWitnessAdapter.output pool coins candidate actual.1.1.1 = ⟨pool, proof.reported.witness⟩ :=
    (congrArg (RawWitnessAdapter.output pool coins candidate) valueEq).symm.trans witness
  have cached := PostDecoderCache.patched large alpha beta flat terminal cache invariant consistent patch
    references pool supported pub pubFits coins raw index client good poolEq proof
  have executeOutput : PublicWitnessPrograms.execute (by omega : 32 ≤ bound) patch
      (CompletedWitnessBase.output large terminal pool first pub pubFits coins raw index client) =
      (fun value => RawWitnessAdapter.output pool coins candidate value.1) <$> original := by
    simp only [CompletedWitnessBase.output, PublicWitnessPrograms.execute, simulateQ_map]
    rfl
  rw [← SourceExecution.forget_observation]
  simp only [RecoveredWitnessBase.patchedDecoder, executeOutput, bind_map_left,
    SourceExecution.compileTyped_bind, simulateQ_bind, StateT.run_bind]
  rw [SourceExecution.forget_observation]
  change (let final := (simulateQ (answer alpha beta flat)
      (SourceExecution.compileTyped (by omega) terminal
        (PatchedWitnessDecoder.program (by omega) patch (RawWitnessAdapter.output pool coins candidate actual.1.1.1)))).run actual.2
    final) = _
  rw [outputEq]
  exact cached

end PQSBImprove.Security.PostDecodedResult
