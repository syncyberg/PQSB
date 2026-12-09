/- Cache preservation of the public decoder after an actual completed,
accepted patched verifier. Every forwarded opening receipt is derived from
that same execution, including the adaptive public preparation prefix. -/
import PQSBImprove.Security.PatchReadForwarding
import PQSBImprove.Security.BaseClassifierCache

noncomputable section
namespace PQSBImprove.Security.AcceptedDecoderCache
open OracleComp OracleSpec Selection Segwit Transaction
open TypedHashChain ByteOracleDomains ByteDoubleHash PublicWitnessPrograms SourceScanTrace
open LazyDoubleHash DeferredPrivateTables

variable {bound : Nat} {Before Value : Type}

def program (large : 4000000 ≤ bound) (terminal : Input bound → Terminal)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (coins : UtxoSet) (raw : Value → Bytes) (index : Value → Nat)
    (pre : OracleComp (SharedBaseQueries.RawSpec bound) Before) (patch : Before → Patch)
    (client : Before → OracleComp (SharedBaseQueries.RawSpec bound) Value) := do
  let before ← pre
  PublicWitnessPrograms.execute (by omega : 32 ≤ bound) (patch before)
    (SourcePostCompletion.checked large terminal pool first pub pubFits coins raw index (client before))

/-- No cache-coverage premise is required: original forwarded receipts
follow from the accepted completed verifier and the actual good run. -/
theorem patched (large : 4000000 ≤ bound)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (terminal : Input bound → Terminal) (references : Fin 113 → ReferenceOpening)
    (pool : Bytecode.CommitmentPool) {first : Nat} (supported : first ∈ [55, 56, 57, 58])
    (pub : Bytes) (pubFits : pub.length ≤ 75) (coins : UtxoSet) (raw : Value → Bytes) (index : Value → Nat)
    (pre : OracleComp (SharedBaseQueries.RawSpec bound) Before) (patch : Before → Patch)
    (client : Before → OracleComp (SharedBaseQueries.RawSpec bound) Value)
    (good : (PrefixCounting.observation alpha beta flat
      (SourceExecution.compileTyped (by omega) terminal
        (program large terminal pool first pub pubFits coins raw index pre patch client)) (empty _ _)).2.failed = false) :
    let actual := PrefixCounting.observation alpha beta flat
      (SourceExecution.compileTyped (by omega) terminal
        (program large terminal pool first pub pubFits coins raw index pre patch client)) (empty _ _)
    let tables : FullTables bound := (CompletionExecution.byteSource (by omega : 32 ≤ bound) actual.2, terminal)
    let before := evalWithAnswerFn (QueryImpl.ofFn (liftFull tables)) pre
    let modified := PatchedWitnessDecoder.modified (by omega) (patch before) tables
    pool = referencePool (OraclePrimitives.algorithms modified).scriptHash references →
    ∀ proof : RawAcceptedPrefix.Evidence modified references first pub coins (fun value => ⟨raw value, index value⟩)
      (evalWithAnswerFn (QueryImpl.ofFn modified.1)
        (RawAcceptedPrefix.complete large terminal pool first pub pubFits coins (fun value => ⟨raw value, index value⟩)
          (OracleScript.compile terminal (client before)))),
    (simulateQ (answer alpha beta flat)
      (SourceExecution.compileTyped (by omega) terminal
        (PatchedWitnessDecoder.program (by omega) (patch before) ⟨pool, proof.reported.witness⟩))).run actual.2 =
      (PatchedWitnessDecoder.decode (by omega) (patch before) tables ⟨pool, proof.reported.witness⟩, actual.2) := by
  dsimp only
  intro poolEq proof
  let whole := program large terminal pool first pub pubFits coins raw index pre patch client
  let compiled := SourceExecution.compileTyped (by omega : 520 ≤ bound) terminal whole
  let actual := PrefixCounting.observation alpha beta flat compiled (empty _ _)
  let tables : FullTables bound := (CompletionExecution.byteSource (by omega : 32 ≤ bound) actual.2, terminal)
  let before := evalWithAnswerFn (QueryImpl.ofFn (liftFull tables)) pre
  have support := (InnerSelector.table_facts alpha beta flat compiled).1
  have recorded := CausalAliases.actual_cached flat compiled actual support good
  have execution := support
  rw [LazyDoubleHashFlat.program, FlatAgreement.fixed_run] at execution
  have invariant := (FlatAgreement.run_facts flat compiled.withQueryLog (empty (Outside32 bound) Middle)
    (empty_invariant _ _) (FlatAgreement.consistent_empty flat) actual execution).1
  have replayed := CompletionExecution.byte_replay (by omega : 32 ≤ bound) alpha beta flat
    (OracleScript.compile terminal whole) good
  change (evalWithAnswerFn (QueryImpl.ofFn tables.1) (OracleScript.compile terminal whole),
    CausalByteHistory.relabel (by omega) (rawLog tables whole)) = actual.1 at replayed
  apply WitnessDecoderCache.patched_cached (by omega) (patch before) tables alpha beta flat actual.2
    (invariant good) ⟨pool, proof.reported.witness⟩
  intro position absent
  have receipt := PatchReadForwarding.completed_opening large (patch before) tables references pool poolEq
    supported pub pubFits coins raw index (client before) proof position absent
  have present : BaseClassifierReads.receipt (by omega : 520 ≤ bound) tables
      (WitnessPayloadDecoder.opening proof.reported.witness position) ∈ rawLog tables whole := by
    change _ ∈ rawLog tables (pre >>= _)
    rw [rawLog_bind]
    exact List.mem_append_right _ receipt
  apply recorded ⟨queryEquiv bound (by omega) (widen (by omega) (WitnessPayloadDecoder.opening proof.reported.witness position)),
    tables.1 (widen (by omega) (WitnessPayloadDecoder.opening proof.reported.witness position))⟩
  rw [← congrArg Prod.snd replayed]
  exact List.mem_map.mpr ⟨BaseClassifierReads.receipt (by omega) tables
    (WitnessPayloadDecoder.opening proof.reported.witness position), present, rfl⟩

end PQSBImprove.Security.AcceptedDecoderCache
