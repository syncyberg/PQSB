/- The actual restored accepted verifier supplies cache preservation for
the original public decoder. Its source relation and original good flag
are both derived from the same local-patch execution. Neither a decoder
read-set premise nor a postulated equality of the two sources is used. -/
import PQSBImprove.Security.PostDecoderCache
import PQSBImprove.Security.RestoredWitnessBase

noncomputable section
namespace PQSBImprove.Security.RestoredPostDecoder
open OracleComp OracleSpec Selection Segwit Transaction Sighash
open TypedHashChain ByteOracleDomains ByteDoubleHash Generator SigningWordFibers
open PublicWitnessPrograms LazyDoubleHash DeferredPrivateTables RoutingSafety

variable {bound : Nat} {Value : Type}

/-- The same completed restored evidence, including its original witness,
forces all original forwarded decoder reads to be already cached. -/
theorem cached (large : 4000000 ≤ bound)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (terminal : Input bound → Terminal) (selected : Fin 9 → Outside32 bound) (words : WordBlock)
    (injective : Function.Injective selected)
    (pool : Bytecode.CommitmentPool) {first : Nat} (supported : first ∈ [55, 56, 57, 58])
    (pub : Bytes) (pubFits : pub.length ≤ 75) (coins : UtxoSet) (raw : Value → Bytes) (index : Value → Nat)
    (client : OracleComp (SharedBaseQueries.RawSpec bound) Value)
    (cache : Cache (Outside32 bound) Middle) (consistent : Consistent alpha beta flat cache)
    (invariant : cache.Invariant)
    (firsts : ∀ gate, cache.first (selected gate) = some (alpha (selected gate)))
    (seconds : ∀ gate, (cache.second (alpha (selected gate))).isSome = true)
    (good : (PrefixCounting.observation alpha beta (LocalPatchCache.flatPatch selected (PublicPatchRouting.values words) flat)
      (SourceExecution.compileTyped (by omega) terminal
        (SourcePostCompletion.checked large terminal pool first pub pubFits coins raw index client))
      (RestoredPostCache.restore alpha beta (LocalPatchCache.flatPatch selected (PublicPatchRouting.values words) flat)
        (capture cache))).2.failed = false)
    (references : Fin 113 → ReferenceOpening) :
    let checked := SourcePostCompletion.checked large terminal pool first pub pubFits coins raw index client
    let patch := PublicPatchRouting.patch alpha selected words
    let old := (simulateQ (answer alpha beta flat)
      (SourceExecution.compileTyped (by omega) terminal (PublicWitnessPrograms.execute (by omega) patch checked))).run cache
    let actual := PrefixCounting.observation alpha beta (LocalPatchCache.flatPatch selected (PublicPatchRouting.values words) flat)
      (SourceExecution.compileTyped (by omega) terminal checked)
      (RestoredPostCache.restore alpha beta (LocalPatchCache.flatPatch selected (PublicPatchRouting.values words) flat) (capture cache))
    let original : FullTables bound := (CompletionExecution.byteSource (by omega) old.2, terminal)
    let restored : FullTables bound := (CompletionExecution.byteSource (by omega) actual.2, terminal)
    pool = referencePool (OraclePrimitives.algorithms restored).scriptHash references →
    ∀ proof : RestoredAcceptedSpend.Evidence (by omega) restored references first pub coins
      (fun value => ⟨raw value, index value⟩) actual.1.1 (CausalByteHistory.unlabel (by omega) actual.1.2),
    (simulateQ (answer alpha beta flat)
      (SourceExecution.compileTyped (by omega) terminal
        (PatchedWitnessDecoder.program (by omega) patch ⟨pool, proof.checked.reported.witness⟩))).run old.2 =
      (PatchedWitnessDecoder.decode (by omega) patch original ⟨pool, proof.checked.reported.witness⟩, old.2) := by
  dsimp only
  intro poolEq proof
  let checked := SourcePostCompletion.checked large terminal pool first pub pubFits coins raw index client
  let patch := PublicPatchRouting.patch alpha selected words
  have relation := PublicPatchRouting.restored_result (by omega : 520 ≤ bound) terminal alpha beta flat
    selected words injective checked cache consistent invariant firsts seconds good
  have flags := congrArg (fun result => result.2.failed) relation
  simp only [SourceExecution.forget_observation] at flags
  have oldGood := flags.trans good
  have same := RecoveredPatchSource.final_byte_sources (by omega : 520 ≤ bound) alpha beta flat terminal
    selected words injective checked cache consistent invariant firsts seconds good
  have result := PostDecoderCache.patched large alpha beta flat terminal cache invariant consistent.flat patch
    references pool supported pub pubFits coins raw index client oldGood
  simp only [SourceExecution.forget_observation] at same ⊢
  dsimp only [patch, checked] at same result
  rw [same] at result
  let rawPost := RawAcceptedPrefix.complete large terminal pool first pub pubFits coins
    (fun value => RawAcceptedPrefix.Candidate.mk (raw value) (index value)) (OracleScript.compile terminal client)
  have programs : compile bound (by omega) rawPost = SourceExecution.compileTyped (by omega) terminal checked := by
    unfold SourceExecution.compileTyped checked
    rw [SourcePostCompletion.checked_compile]
  have goodRaw : (PrefixCounting.observation alpha beta
      (LocalPatchCache.flatPatch selected (PublicPatchRouting.values words) flat) (compile bound (by omega) rawPost)
      (RestoredPostCache.restore alpha beta (LocalPatchCache.flatPatch selected (PublicPatchRouting.values words) flat)
        (capture cache))).2.failed = false := by
    rw [programs]
    exact good
  have replay := RestoredPostCache.restored_byte_replay (by omega : 32 ≤ bound) alpha beta
    (LocalPatchCache.flatPatch selected (PublicPatchRouting.values words) flat) rawPost cache
    invariant consistent.first goodRaw
  dsimp only at replay
  rw [programs] at replay
  simpa only [SourceExecution.forget_observation, RestoredWitnessBase.evidenceAt] using
    result poolEq (RestoredWitnessBase.evidenceAt (congrArg Prod.fst replay) proof.checked)

end PQSBImprove.Security.RestoredPostDecoder
