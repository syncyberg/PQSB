/- The visible source event already excludes collisions in the actual post
log. Replay against the same complete good cache transfers that exclusion
to the precise verifier suffix. No collision property of discarded scan
replies, or monotonicity of prediction under deletion, is used. -/
import PQSBImprove.Security.VerifierSuffixEvidence
import PQSBImprove.Security.IdlePostCompletion

namespace PQSBImprove.Security.VisibleVerifierSafety
open OracleComp OracleSpec Selection Segwit Transaction Sighash CanonicalFields
open TypedHashChain ByteOracleDomains ByteDoubleHash LazyDoubleHash CausalByteHistory

variable {bound count : Nat} {Before After Payload Whole : Type}

theorem post_safe (enough : 520 ≤ bound) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
    (alpha : Outside32 bound → Middle) (contexts : Before → Context)
    (nonces : Fin count → SourceByteBounds.Nonce)
    (view : SourceExecution.View bound count Before After Payload)
    (safe : SourcePhysicalSafety.SafeView enough pool first pub fits outside alpha contexts nonces view) :
    ¬ RawCollisionBound.Collision (unlabel (by omega : 32 ≤ bound) view.2.2.1.2) := by
  intro collision
  apply safe.1
  apply SourceVisibleCollision.raw_collision_mono
    (SourceVisibleCollision.unlabel_subset (by omega : 32 ≤ bound) (List.subset_append_right _ _))
  exact collision

/-- The actual segment's complete returned report is replayed as well. -/
theorem checked_result (large : 4000000 ≤ bound)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (terminal : Input bound → Terminal)
    (whole : OracleComp (splitSpec bound) Whole)
    (good : (PrefixCounting.observation alpha beta flat whole (empty _ _)).2.failed = false)
    (cache : Cache (Outside32 bound) Middle)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (coins : UtxoSet) (raw : After → Bytes) (index : After → Nat)
    (client : OracleComp (SharedBaseQueries.RawSpec bound) After)
    (included : (PrefixCounting.observation alpha beta flat (SourceExecution.compileTyped (by omega) terminal
      (SourcePostCompletion.checked large terminal pool first pub pubFits coins raw index client)) cache).1.2 ⊆
      (PrefixCounting.observation alpha beta flat whole (empty _ _)).1.2) :
    let source := CompletionExecution.byteSource (by omega : 32 ≤ bound)
      (PrefixCounting.observation alpha beta flat whole (empty _ _)).2
    evalWithAnswerFn (QueryImpl.ofFn source) (RawAcceptedPrefix.complete large terminal pool first pub pubFits coins
      (fun value => ⟨raw value, index value⟩) (OracleScript.compile terminal client)) =
      (PrefixCounting.observation alpha beta flat (SourceExecution.compileTyped (by omega) terminal
        (SourcePostCompletion.checked large terminal pool first pub pubFits coins raw index client)) cache).1.1 := by
  dsimp only
  let source := CompletionExecution.byteSource (by omega : 32 ≤ bound)
    (PrefixCounting.observation alpha beta flat whole (empty _ _)).2
  have replay := SourceExecution.segment_replay alpha beta flat whole good
    (SourceExecution.compileTyped (by omega) terminal
      (SourcePostCompletion.checked large terminal pool first pub pubFits coins raw index client)) cache included
  have returned := congrArg Prod.fst replay
  dsimp only at returned
  rw [← CompletionExecution.split_byteSource (by omega)] at returned
  change evalWithAnswerFn (QueryImpl.ofFn (splitTable bound (by omega) source))
    (compile bound (by omega) (OracleScript.compile terminal
      (SourcePostCompletion.checked large terminal pool first pub pubFits coins raw index client))) = _ at returned
  rw [ByteDoubleHash.compile_eval] at returned
  exact (congrArg (evalWithAnswerFn (QueryImpl.ofFn source))
    (SourcePostCompletion.checked_compile large terminal pool first pub pubFits coins raw index client)).symm.trans returned

/-- A checked segment's actual post receipts determine its raw table log
under the source recovered from the same complete good execution. -/
theorem checked_log (large : 4000000 ≤ bound)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (terminal : Input bound → Terminal)
    (whole : OracleComp (splitSpec bound) Whole)
    (good : (PrefixCounting.observation alpha beta flat whole (empty _ _)).2.failed = false)
    (cache : Cache (Outside32 bound) Middle)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (coins : UtxoSet) (raw : After → Bytes) (index : After → Nat)
    (client : OracleComp (SharedBaseQueries.RawSpec bound) After)
    (included : (PrefixCounting.observation alpha beta flat (SourceExecution.compileTyped (by omega) terminal
      (SourcePostCompletion.checked large terminal pool first pub pubFits coins raw index client)) cache).1.2 ⊆
      (PrefixCounting.observation alpha beta flat whole (empty _ _)).1.2) :
    let source := CompletionExecution.byteSource (by omega : 32 ≤ bound)
      (PrefixCounting.observation alpha beta flat whole (empty _ _)).2
    tableQueryLog (RawAcceptedPrefix.complete large terminal pool first pub pubFits coins
      (fun value => ⟨raw value, index value⟩) (OracleScript.compile terminal client)) source =
      unlabel (by omega : 32 ≤ bound) (PrefixCounting.observation alpha beta flat
        (SourceExecution.compileTyped (by omega) terminal
          (SourcePostCompletion.checked large terminal pool first pub pubFits coins raw index client)) cache).1.2 := by
  dsimp only
  let source := CompletionExecution.byteSource (by omega : 32 ≤ bound)
    (PrefixCounting.observation alpha beta flat whole (empty _ _)).2
  have replay := SourceExecution.segment_replay alpha beta flat whole good
    (SourceExecution.compileTyped (by omega) terminal
      (SourcePostCompletion.checked large terminal pool first pub pubFits coins raw index client)) cache included
  have logged := congrArg Prod.snd replay
  dsimp only at logged
  rw [← CompletionExecution.split_byteSource (by omega)] at logged
  rw [SourceExecution.compileTyped_log (by omega : 520 ≤ bound) (source, terminal)] at logged
  have rawLog := congrArg (unlabel (by omega : 32 ≤ bound)) logged
  simp only [unlabel_relabel] at rawLog
  exact (congrArg (fun program => tableQueryLog program source)
    (SourcePostCompletion.checked_compile large terminal pool first pub pubFits coins raw index client)).symm.trans rawLog

/-- Only the genuine post subset is used to rule out the verifier's
differing-script branch. Earlier hidden signing responses are irrelevant. -/
theorem suffix_safe (large : 4000000 ≤ bound)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (terminal : Input bound → Terminal)
    (whole : OracleComp (splitSpec bound) Whole)
    (good : (PrefixCounting.observation alpha beta flat whole (empty _ _)).2.failed = false)
    (cache : Cache (Outside32 bound) Middle)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (coins : UtxoSet) (raw : After → Bytes) (index : After → Nat)
    (client : OracleComp (SharedBaseQueries.RawSpec bound) After)
    (included : (PrefixCounting.observation alpha beta flat (SourceExecution.compileTyped (by omega) terminal
      (SourcePostCompletion.checked large terminal pool first pub pubFits coins raw index client)) cache).1.2 ⊆
      (PrefixCounting.observation alpha beta flat whole (empty _ _)).1.2)
    (safe : ¬ RawCollisionBound.Collision (unlabel (by omega : 32 ≤ bound)
      (PrefixCounting.observation alpha beta flat (SourceExecution.compileTyped (by omega) terminal
        (SourcePostCompletion.checked large terminal pool first pub pubFits coins raw index client)) cache).1.2)) :
    let source := CompletionExecution.byteSource (by omega : 32 ≤ bound)
      (PrefixCounting.observation alpha beta flat whole (empty _ _)).2
    let value := evalWithAnswerFn (QueryImpl.ofFn source) (OracleScript.compile terminal client)
    ¬ RawCollisionBound.Collision (tableQueryLog
      (RawCheckedMetadata.complete large terminal pool first pub pubFits (raw value) (index value) coins) source) := by
  dsimp only
  intro collision
  apply safe
  rw [← checked_log large alpha beta flat terminal whole good cache pool first pub pubFits coins raw index client included]
  rw [RawAcceptedPrefix.complete_log large
    (CompletionExecution.byteSource (by omega : 32 ≤ bound) (PrefixCounting.observation alpha beta flat whole (empty _ _)).2, terminal)]
  exact SourceVisibleCollision.raw_collision_mono (List.subset_append_right _ _) collision

end PQSBImprove.Security.VisibleVerifierSafety
