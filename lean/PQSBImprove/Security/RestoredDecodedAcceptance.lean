/- The real public decoder converts a phase-local original-source win into
an accepted outcome of its actual stateful execution. Restored evidence
supplies the real witness and cached reads; the local-patch relation supplies
original-source goodness. No output, cache, or source equality is a premise. -/
import PQSBImprove.Security.PostDecodedResult
import PQSBImprove.Security.RestoredPostDecoder

noncomputable section
namespace PQSBImprove.Security.RestoredDecodedAcceptance
open OracleComp OracleSpec Selection Segwit Transaction Sighash
open TypedHashChain ByteOracleDomains ByteDoubleHash Generator SigningWordFibers
open PublicWitnessPrograms LazyDoubleHash DeferredPrivateTables RoutingSafety Introspection.Malleable
open WitnessBaseReduction

variable {bound : Nat} {Value : Type}
    (large : 4000000 ≤ bound)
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

local notation "checked" => SourcePostCompletion.checked large terminal pool first pub pubFits coins raw index client
local notation "patch" => PublicPatchRouting.patch alpha selected words
local notation "current" => LocalPatchCache.flatPatch selected (PublicPatchRouting.values words) flat
local notation "old" => PrefixCounting.observation alpha beta flat
  (SourceExecution.compileTyped (by omega : 520 ≤ bound) terminal (PublicWitnessPrograms.execute (by omega) patch checked)) cache
local notation "actual" => PrefixCounting.observation alpha beta current
  (SourceExecution.compileTyped (by omega : 520 ≤ bound) terminal checked)
  (RestoredPostCache.restore alpha beta current (capture cache))
local notation "original" => ((CompletionExecution.byteSource (by omega : 32 ≤ bound) old.2, terminal) : FullTables bound)
local notation "restored" => ((CompletionExecution.byteSource (by omega : 32 ≤ bound) actual.2, terminal) : FullTables bound)
local notation "decodedClient" => RecoveredWitnessBase.patchedDecoder (by omega : 520 ≤ bound) patch
  (CompletedWitnessBase.output large terminal pool first pub pubFits coins raw index client)
local notation "decoded" => PrefixCounting.observation alpha beta flat
  (SourceExecution.compileTyped (by omega : 520 ≤ bound) terminal decodedClient) cache
local notation "candidate" => (fun value => RawAcceptedPrefix.Candidate.mk (raw value) (index value))

include injective consistent invariant firsts seconds supported in
/-- Actual decoder execution retains the same full cache and turns the
literal static original-game win into its literal returned base event. -/
theorem accepted (good : actual.2.failed = false)
    (references : Fin 113 → ReferenceOpening)
    (poolEq : pool = referencePool (OraclePrimitives.algorithms restored).scriptHash references)
    (proof : RestoredAcceptedSpend.Evidence (by omega : 32 ≤ bound) restored references first pub coins candidate
      actual.1.1 (CausalByteHistory.unlabel (by omega : 32 ≤ bound) actual.1.2))
    (secrets : ProbComp (Fin 113 → Item)) (key : ByteChainSecurity.Key) (prior : Transcript)
    (wins : WinsFrom (fullScheme bound (by omega) (PatchedWitnessDecoder.base secrets)) (liftFull original) key
      (PublicOfferedWitness.finish (RecoveredWitnessBase.patchedDecoder (by omega) patch
        (RawWitnessAdapter.program pool coins candidate client))) prior) :
    decoded.2 = old.2 ∧ decoded.2.failed = false ∧
      BaseClassifier.accepted (by omega) secrets
        (liftFull (CompletionExecution.byteSource (by omega : 32 ≤ bound) decoded.2, terminal))
        (key, some (decoded.1.1.1, decoded.1.1.2, prior)) := by
  have relation := PublicPatchRouting.restored_result (by omega : 520 ≤ bound) terminal alpha beta flat
    selected words injective checked cache consistent invariant firsts seconds good
  have flags := congrArg (fun result => result.2.failed) relation
  simp only [SourceExecution.forget_observation] at flags
  have oldGood : old.2.failed = false := flags.trans good
  have same := RecoveredPatchSource.final_byte_sources (by omega : 520 ≤ bound) alpha beta flat terminal
    selected words injective checked cache consistent invariant firsts seconds good
  simp only [SourceExecution.forget_observation] at same
  have result := PostDecodedResult.output large alpha beta flat terminal cache invariant consistent.flat patch
    references pool supported pub pubFits coins raw index client oldGood
  dsimp only at result
  rw [same] at result
  let rawPost := RawAcceptedPrefix.complete large terminal pool first pub pubFits coins candidate (OracleScript.compile terminal client)
  have programs : compile bound (by omega) rawPost = SourceExecution.compileTyped (by omega) terminal checked := by
    unfold SourceExecution.compileTyped
    rw [SourcePostCompletion.checked_compile]
  have goodRaw : (PrefixCounting.observation alpha beta current (compile bound (by omega) rawPost)
      (RestoredPostCache.restore alpha beta current (capture cache))).2.failed = false := by
    rw [programs]
    exact good
  have replay := RestoredPostCache.restored_byte_replay (by omega : 32 ≤ bound) alpha beta current rawPost cache
    invariant consistent.first goodRaw
  dsimp only at replay
  rw [programs] at replay
  have result := result poolEq (RestoredWitnessBase.evidenceAt (congrArg Prod.fst replay) proof.checked)
  have cacheEq : decoded.2 = old.2 := congrArg Prod.snd result
  have decodedGood : decoded.2.failed = false := cacheEq ▸ oldGood
  refine ⟨cacheEq, decodedGood, ?_⟩
  have replayDecoded := RestoredPostCache.byte_replay (by omega : 32 ≤ bound) alpha beta flat
    (OracleScript.compile terminal decodedClient) cache invariant consistent.flat decodedGood
  have valueEq := congrArg Prod.fst replayDecoded
  rw [OracleScript.compile_eval] at valueEq
  change evalWithAnswerFn (QueryImpl.ofFn (liftFull (CompletionExecution.byteSource (by omega) decoded.2, terminal))) decodedClient = decoded.1.1 at valueEq
  rw [cacheEq] at valueEq ⊢
  have instrumented := (CompletedWitnessBase.wins_iff large patch original pool first pub pubFits coins raw index client secrets key prior).mpr wins
  rw [PublicOfferedWitness.finish_wins] at instrumented
  dsimp only at instrumented
  rw [valueEq] at instrumented
  exact instrumented

end PQSBImprove.Security.RestoredDecodedAcceptance
