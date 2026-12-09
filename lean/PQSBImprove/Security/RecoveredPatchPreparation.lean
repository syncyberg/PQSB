/- Public preparation is replayed under the original source reconstructed
from the actual later public execution. Its eleven reads remain the recorded
reads of the selected candidate. No prepared-patch identity is assumed at
the final source. -/
import PQSBImprove.Security.PublicPatchPreparation
import PQSBImprove.Security.RecoveredPatchSource

namespace PQSBImprove.Security.RecoveredPatchPreparation
open OracleComp OracleSpec Selection Segwit Sighash CanonicalFields
open TypedHashChain ByteOracleDomains ByteDoubleHash Generator SigningWordFibers
open CausalByteHistory SourceScan SourceScanTrace SourceComponentLocality
open LazyDoubleHash DeferredPrivateTables RoutingSafety

noncomputable local instance : DecidableEq Fields := Classical.decEq _

variable {bound : Nat} {Ambient RunResult Result : Type}

/-- The later source retains every preparation receipt from the actual
selected candidate, even if the suffix never asks those addresses again. -/
theorem prepared (enough : 520 ≤ bound) (tables : FullTables bound)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound) (context : Context)
    (values : Middle × Middle) (nonce : SourceByteBounds.Nonce) (words : WordBlock)
    (ambient : OracleComp (SharedBaseQueries.RawSpec bound) Ambient)
    (included : rawLog tables (afterPreread enough pool first pub fits context values nonce) ⊆ rawLog tables ambient)
    (run : AllModeSelector.Run bound RunResult)
    (sameLog : run.result.1.2 = relabel (by omega : 32 ≤ bound) (rawLog tables ambient))
    (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
    (answers : AdaptiveBlocks.Answers Fields)
    (factored : run.flat = PrefixCounting.flat bound pool first pub fits outside answers)
    (suffix : OracleComp (SharedBaseQueries.RawSpec bound) Result)
    (good : (PrefixCounting.observation run.alpha run.beta run.flat
      (SourceExecution.compileTyped enough tables.2 suffix) run.result.2).2.failed = false) :
    let actual := PrefixCounting.observation run.alpha run.beta run.flat
      (SourceExecution.compileTyped enough tables.2 suffix) run.result.2
    PublicWitnessPrograms.prepared enough pool first pub fits context values nonce words
      (liftFull (CompletionExecution.byteSource (by omega) actual.2, tables.2)) =
      PublicPatchRouting.patch run.alpha (fun gate => CanonicalBlocks.input bound pool first pub fits
        (label bound enough pool first pub fits outside context values nonce, gate)) words := by
  let preparation := PublicWitnessPrograms.prepare enough pool first pub fits context values nonce words
  let actual := PrefixCounting.observation run.alpha run.beta run.flat
    (SourceExecution.compileTyped enough tables.2 suffix) run.result.2
  let source := CompletionExecution.byteSource (by omega : 32 ≤ bound) actual.2
  have cached := CausalAliases.actual_cached run.flat run.client run.result run.supported run.good
  have known (entry : Sigma (byteSpec bound)) (member : entry ∈ rawLog tables preparation) :
      run.result.2.raw (queryEquiv bound (by omega) entry.1) = some entry.2 := by
    apply cached ⟨queryEquiv bound (by omega) entry.1, entry.2⟩
    rw [sameLog]
    exact List.mem_map.mpr ⟨entry,
      included (PublicPatchPreparation.prepare_subset enough tables pool first pub fits context values nonce words member), rfl⟩
  have preserved (entry : Sigma (byteSpec bound)) (member : entry ∈ rawLog tables preparation) :
      source entry.1 = entry.2 :=
    RestoredPostCache.recovered_prior run.alpha run.beta run.flat
      (SourceExecution.compileTyped enough tables.2 suffix) run.result.2
      (MinimalScanRestore.run_invariant run) run.consistent.flat zeroHash good
      (queryEquiv bound (by omega) entry.1) entry.2 (known entry member)
  have replay : evalWithAnswerFn (QueryImpl.ofFn tables.1) (OracleScript.compile tables.2 preparation) =
      evalWithAnswerFn (QueryImpl.ofFn source) (OracleScript.compile tables.2 preparation) := by
    apply evalWithAnswerFn_eq_of_forall_mem_runLog
    intro entry member
    change tables.1 entry.1 = source entry.1
    exact (ObservedCompletion.raw_receipts (OracleScript.compile tables.2 preparation) tables.1 entry member).trans
      (preserved entry member).symm
  rw [OracleScript.compile_eval, OracleScript.compile_eval] at replay
  calc
    PublicWitnessPrograms.prepared enough pool first pub fits context values nonce words
        (liftFull (source, tables.2)) = evalWithAnswerFn (QueryImpl.ofFn (liftFull (source, tables.2))) preparation :=
      (PublicWitnessPrograms.prepare_eval enough pool first pub fits context values nonce words (liftFull (source, tables.2))).symm
    _ = evalWithAnswerFn (QueryImpl.ofFn (liftFull tables)) preparation := replay.symm
    _ = _ := PublicPatchPreparation.prepare_eval enough tables pool first pub fits context values nonce words
      ambient included run sameLog outside answers factored

/-- Actual restored-post goodness supplies the original public-post
source, including all eleven preparation calls and any later completion. -/
theorem public_post (enough : 520 ≤ bound) (tables : FullTables bound)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound) (context : Context)
    (values : Middle × Middle) (nonce : SourceByteBounds.Nonce) (words : WordBlock)
    (ambient : OracleComp (SharedBaseQueries.RawSpec bound) Ambient)
    (included : rawLog tables (afterPreread enough pool first pub fits context values nonce) ⊆ rawLog tables ambient)
    (run : AllModeSelector.Run bound RunResult)
    (sameLog : run.result.1.2 = relabel (by omega : 32 ≤ bound) (rawLog tables ambient))
    (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
    (answers : AdaptiveBlocks.Answers Fields)
    (factored : run.flat = PrefixCounting.flat bound pool first pub fits outside answers)
    (client : OracleComp (SharedBaseQueries.RawSpec bound) Result)
    (good : (PrefixCounting.observation run.alpha run.beta
      (PrefixCounting.flat bound pool first pub fits outside (Function.update answers
        (label bound enough pool first pub fits outside context values nonce) words))
      (SourceExecution.compileTyped enough tables.2 client)
      (RestoredPostCache.restore run.alpha run.beta
        (PrefixCounting.flat bound pool first pub fits outside (Function.update answers
          (label bound enough pool first pub fits outside context values nonce) words)) (capture run.result.2))).2.failed = false) :
    let actual := (simulateQ (answer run.alpha run.beta run.flat)
      (SourceExecution.compileTyped enough tables.2
        (PublicWitnessPrograms.post enough pool first pub fits context values nonce words client))).run run.result.2
    PublicWitnessPrograms.prepared enough pool first pub fits context values nonce words
      (liftFull (CompletionExecution.byteSource (by omega) actual.2, tables.2)) =
      PublicPatchRouting.patch run.alpha (fun gate => CanonicalBlocks.input bound pool first pub fits
        (label bound enough pool first pub fits outside context values nonce, gate)) words := by
  have same := PublicPatchPreparation.post_run enough tables pool first pub fits context values nonce words
    ambient included run sameLog outside answers factored client good
  have flags := congrArg (fun pair => pair.2.failed) same
  dsimp only at flags
  simp only [SourceExecution.forget_observation, capture] at flags ⊢
  have publicGood := flags.trans good
  exact prepared enough tables pool first pub fits context values nonce words ambient included run sameLog outside answers
    factored (PublicWitnessPrograms.post enough pool first pub fits context values nonce words client) publicGood

end PQSBImprove.Security.RecoveredPatchPreparation
