/- Cache preservation of the overlap-aware decoder after the actual
patched completed post, starting at the real nonempty prefix cache. All
forwarded opening reads are derived from that verifier's actual receipts;
no empty-cache replay or supplied opening-read coverage is assumed. -/
import PQSBImprove.Security.AcceptedDecoderCache
import PQSBImprove.Security.RestoredGeneratedSource

noncomputable section
namespace PQSBImprove.Security.PostDecoderCache
open OracleComp OracleSpec Selection Segwit Transaction
open TypedHashChain ByteOracleDomains ByteDoubleHash SourceScanTrace
open LazyDoubleHash DeferredPrivateTables PublicWitnessPrograms

variable {bound : Nat} {Value : Type}

/-- The entire final cache, including its failure flag and ownership,
is unchanged by the real public decoder after this accepted post. -/
theorem patched (large : 4000000 ≤ bound)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (terminal : Input bound → Terminal) (cache : Cache (Outside32 bound) Middle)
    (invariant : cache.Invariant) (consistent : FlatAgreement.Consistent flat cache)
    (patch : Patch) (references : Fin 113 → ReferenceOpening)
    (pool : Bytecode.CommitmentPool) {first : Nat} (supported : first ∈ [55, 56, 57, 58])
    (pub : Bytes) (pubFits : pub.length ≤ 75) (coins : UtxoSet) (raw : Value → Bytes) (index : Value → Nat)
    (client : OracleComp (SharedBaseQueries.RawSpec bound) Value)
    (good : (PrefixCounting.observation alpha beta flat
      (SourceExecution.compileTyped (by omega) terminal (PublicWitnessPrograms.execute (by omega) patch
        (SourcePostCompletion.checked large terminal pool first pub pubFits coins raw index client))) cache).2.failed = false) :
    let actual := PrefixCounting.observation alpha beta flat
      (SourceExecution.compileTyped (by omega) terminal (PublicWitnessPrograms.execute (by omega) patch
        (SourcePostCompletion.checked large terminal pool first pub pubFits coins raw index client))) cache
    let tables : FullTables bound := (CompletionExecution.byteSource (by omega : 32 ≤ bound) actual.2, terminal)
    let modified := PatchedWitnessDecoder.modified (by omega) patch tables
    pool = referencePool (OraclePrimitives.algorithms modified).scriptHash references →
    ∀ proof : RawAcceptedPrefix.Evidence modified references first pub coins (fun value => ⟨raw value, index value⟩)
      (evalWithAnswerFn (QueryImpl.ofFn modified.1)
        (RawAcceptedPrefix.complete large terminal pool first pub pubFits coins (fun value => ⟨raw value, index value⟩)
          (OracleScript.compile terminal client))),
    (simulateQ (answer alpha beta flat)
      (SourceExecution.compileTyped (by omega) terminal
        (PatchedWitnessDecoder.program (by omega) patch ⟨pool, proof.reported.witness⟩))).run actual.2 =
      (PatchedWitnessDecoder.decode (by omega) patch tables ⟨pool, proof.reported.witness⟩, actual.2) := by
  dsimp only
  intro poolEq proof
  let whole := PublicWitnessPrograms.execute (by omega : 32 ≤ bound) patch
    (SourcePostCompletion.checked large terminal pool first pub pubFits coins raw index client)
  let compiled := SourceExecution.compileTyped (by omega : 520 ≤ bound) terminal whole
  let actual := PrefixCounting.observation alpha beta flat compiled cache
  let tables : FullTables bound := (CompletionExecution.byteSource (by omega : 32 ≤ bound) actual.2, terminal)
  have recorded := RestoredPostCache.logged_cached alpha beta flat compiled cache invariant consistent good
  have finalInvariant := RestoredGeneratedSource.observation_invariant alpha beta flat compiled cache invariant consistent
  have replayed := RestoredPostCache.byte_replay (by omega : 32 ≤ bound) alpha beta flat
    (OracleScript.compile terminal whole) cache invariant consistent good
  change (evalWithAnswerFn (QueryImpl.ofFn tables.1) (OracleScript.compile terminal whole),
    CausalByteHistory.relabel (by omega) (rawLog tables whole)) = actual.1 at replayed
  apply WitnessDecoderCache.patched_cached (by omega) patch tables alpha beta flat actual.2
    (finalInvariant good) ⟨pool, proof.reported.witness⟩
  intro position absent
  have receipt := PatchReadForwarding.completed_opening large patch tables references pool poolEq
    supported pub pubFits coins raw index client proof position absent
  apply recorded ⟨queryEquiv bound (by omega) (widen (by omega) (WitnessPayloadDecoder.opening proof.reported.witness position)),
    tables.1 (widen (by omega) (WitnessPayloadDecoder.opening proof.reported.witness position))⟩
  rw [← congrArg Prod.snd replayed]
  exact List.mem_map.mpr ⟨BaseClassifierReads.receipt (by omega) tables
    (WitnessPayloadDecoder.opening proof.reported.witness position), receipt, rfl⟩

end PQSBImprove.Security.PostDecoderCache
