/- The ordinary public decoder after an actual accepted idle verifier
reuses all eight opening SHA receipts. Its appended execution changes no
cache field, including failure. Receipt coverage is derived from the same
executed checker, not from semantic witness validity alone. -/
import PQSBImprove.Security.AcceptedDecoderCache

namespace PQSBImprove.Security.IdleDecoderCache
open OracleComp OracleSpec Selection Segwit Transaction
open TypedHashChain ByteOracleDomains ByteDoubleHash SourceScanTrace
open LazyDoubleHash DeferredPrivateTables

variable {bound : Nat} {Before Value : Type}

def program (large : 4000000 ≤ bound) (terminal : Input bound → Terminal)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (coins : UtxoSet) (raw : Value → Bytes) (index : Value → Nat)
    (pre : OracleComp (SharedBaseQueries.RawSpec bound) Before)
    (client : Before → OracleComp (SharedBaseQueries.RawSpec bound) Value) := do
  let before ← pre
  SourcePostCompletion.checked large terminal pool first pub pubFits coins raw index (client before)

/-- An arbitrary actual prephase may include the root loader and complete
discarded scan. Only final-good and the actual executed evidence are used. -/
theorem cached (large : 4000000 ≤ bound)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (terminal : Input bound → Terminal) (references : Fin 113 → ReferenceOpening)
    (pool : Bytecode.CommitmentPool) {first : Nat} (supported : first ∈ [55, 56, 57, 58])
    (pub : Bytes) (pubFits : pub.length ≤ 75) (coins : UtxoSet) (raw : Value → Bytes) (index : Value → Nat)
    (pre : OracleComp (SharedBaseQueries.RawSpec bound) Before)
    (client : Before → OracleComp (SharedBaseQueries.RawSpec bound) Value)
    (good : (PrefixCounting.observation alpha beta flat
      (SourceExecution.compileTyped (by omega) terminal
        (program large terminal pool first pub pubFits coins raw index pre client)) (empty _ _)).2.failed = false) :
    let actual := PrefixCounting.observation alpha beta flat
      (SourceExecution.compileTyped (by omega) terminal
        (program large terminal pool first pub pubFits coins raw index pre client)) (empty _ _)
    let tables : FullTables bound := (CompletionExecution.byteSource (by omega : 32 ≤ bound) actual.2, terminal)
    let before := evalWithAnswerFn (QueryImpl.ofFn (liftFull tables)) pre
    pool = referencePool (OraclePrimitives.algorithms tables).scriptHash references →
    ∀ proof : RawAcceptedPrefix.Evidence tables references first pub coins (fun value => ⟨raw value, index value⟩)
      (evalWithAnswerFn (QueryImpl.ofFn tables.1)
        (RawAcceptedPrefix.complete large terminal pool first pub pubFits coins (fun value => ⟨raw value, index value⟩)
          (OracleScript.compile terminal (client before)))),
    (simulateQ (answer alpha beta flat)
      (SourceExecution.compileTyped (by omega) terminal
        (WitnessPayloadDecoder.program pool proof.reported.witness))).run actual.2 =
      (WitnessPayloadDecoder.decode (OraclePrimitives.algorithms tables) pool proof.reported.witness, actual.2) := by
  dsimp only
  intro poolEq proof
  let whole := program large terminal pool first pub pubFits coins raw index pre client
  let compiled := SourceExecution.compileTyped (by omega : 520 ≤ bound) terminal whole
  let actual := PrefixCounting.observation alpha beta flat compiled (empty _ _)
  let tables : FullTables bound := (CompletionExecution.byteSource (by omega : 32 ≤ bound) actual.2, terminal)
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
  apply WitnessDecoderCache.cached (by omega) tables alpha beta flat actual.2 (invariant good)
    pool proof.reported.witness
  intro position
  have receipt := WitnessVerifierReceipts.completed_opening large tables references pool poolEq
    supported pub pubFits coins (fun value => ⟨raw value, index value⟩)
    (OracleScript.compile terminal (client (evalWithAnswerFn (QueryImpl.ofFn (liftFull tables)) pre))) proof position
  have present : BaseClassifierReads.receipt (by omega : 520 ≤ bound) tables
      (WitnessPayloadDecoder.opening proof.reported.witness position) ∈ rawLog tables whole := by
    change _ ∈ rawLog tables (pre >>= _)
    rw [rawLog_bind]
    apply List.mem_append_right
    change _ ∈ tableQueryLog (OracleScript.compile terminal (SourcePostCompletion.checked large terminal pool first pub pubFits
      coins raw index (client (evalWithAnswerFn (QueryImpl.ofFn (liftFull tables)) pre)))) tables.1
    rw [SourcePostCompletion.checked_compile]
    exact receipt
  apply recorded ⟨queryEquiv bound (by omega) (widen (by omega) (WitnessPayloadDecoder.opening proof.reported.witness position)),
    tables.1 (widen (by omega) (WitnessPayloadDecoder.opening proof.reported.witness position))⟩
  rw [← congrArg Prod.snd replayed]
  exact List.mem_map.mpr ⟨BaseClassifierReads.receipt (by omega) tables
    (WitnessPayloadDecoder.opening proof.reported.witness position), present, rfl⟩

end PQSBImprove.Security.IdleDecoderCache
