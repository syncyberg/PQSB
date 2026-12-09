/- Exact phase observations for the actual indexed offered game. The pre
return retains its full cache and typed log; the raw history is recovered
from that carried log. The post keeps its complete result/raw log/router.
These are program equalities, valid without a cache-goodness premise. -/
import PQSBImprove.Security.OfferedRetainedAverage
import PQSBImprove.Security.SourceTypedHistory

namespace PQSBImprove.Security.OfferedPhaseAlignment
open OracleComp OracleSpec Selection Segwit Sighash CanonicalFields Transaction
open TypedHashChain ByteDoubleHash ByteOracleDomains LazyDoubleHash
open Generator SigningWordFibers Introspection.Script
open scoped Classical

variable {bound count : Nat} {Before After : Type}
    (enough : 520 ≤ bound) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
    (terminal : Input bound → Terminal) (contexts : Before → Context)
    (components : ∀ before, FullChallengeProgram.ComponentFits bound (contexts before))
    (pre : OracleComp (SharedBaseQueries.RawSpec bound) Before)
    (nonces : Fin count → SourceByteBounds.Nonce)
    (post : SourceExecution.Prior bound Before → SourceExecution.Release count GeneralPayload.Payload →
      OracleComp (SharedBaseQueries.RawSpec bound) After)

local notation "splitClient" => SourceExecution.compileTyped enough terminal (OracleComp.withQueryLog (SourceSigningPrephase.enrich enough contexts components pre))
local notation "preStrategy" => SourceSigningPrephase.preStrategy enough pool first pub fits alpha beta outside terminal contexts components pre
local notation "indices" => SourceSigningPrephase.indices enough pool first pub fits outside contexts nonces
local notation "postStrategy" => SourceExecution.postStrategy enough pool first pub fits contexts nonces post alpha beta outside terminal

/-- The strategy pre-return is the exact physical enriched pre-return and
full cache, not a newly sampled or reconstructed prefix. -/
theorem pre_run (oracle : UpstreamTable) (answers : AdaptiveBlocks.Answers Fields) :
    (preStrategy).run oracle answers =
      let result := PrefixCounting.observation alpha beta (PrefixCounting.flat bound pool first pub fits outside answers) splitClient (empty _ _)
      (result.1.1, result.2) := by
  rw [SourceSigningPrephase.preStrategy, SourceSigningPrephase.strategy_run, SourceSigningPrephase.program_run]
  exact SourceExecution.forget_observation alpha beta _ splitClient (empty _ _)

/-- The same actual typed log recovers all raw SHA receipts in order. -/
theorem before_record (oracle : UpstreamTable) (answers : AdaptiveBlocks.Answers Fields) :
    let before := (preStrategy).run oracle answers
    ((before.1, SourceTypedHistory.typedRawLog (by omega : 32 ≤ bound) before.1.2), PostRouting.state before.2) =
      RoutingPrefix.observe alpha beta (PrefixCounting.flat bound pool first pub fits outside answers) splitClient (PostRouting.state (empty _ _)) := by
  rw [pre_run enough pool first pub fits alpha beta outside terminal contexts components pre oracle answers]
  dsimp only
  rw [← SourceTypedHistory.observed enough terminal alpha beta _ (SourceSigningPrephase.enrich enough contexts components pre) (empty _ _)]
  exact (PostRouting.observations_eq alpha beta _ splitClient (empty _ _) (DeferredPrivateTables.consistent_empty _ _ _)).symm

/-- No hidden scan values enter the post compiler: it replays labels and
then runs the exact original post with its own complete raw log. -/
theorem post_run (oracle : UpstreamTable) (answers : AdaptiveBlocks.Answers Fields)
    (before : SourceSigningPrephase.Return bound Before) (released : SourceExecution.Release count GeneralPayload.Payload) :
    (postStrategy before released).run oracle answers =
      RoutingPrefix.observe alpha beta (PrefixCounting.flat bound pool first pub fits outside answers)
        (SourceExecution.compileTyped enough terminal (post before.1 released))
        (SourcePostRouting.releasedRouting alpha (PostRouting.state before.2)
          (fun index => SourceScanOrder.candidateLabels enough pool first pub fits alpha outside
            (contexts before.1.1.1) before.1.1.2 (nonces index)) released) := by
  rw [SourceExecution.postStrategy, SourcePostRouting.strategy, SourceSigningPrephase.strategy_run, SourcePostRouting.program_eval]
  rfl

/-- Projection to the public source view preserves the full indexed
release and both actual phases, before any event classification. -/
theorem offered_view (oracle : UpstreamTable) (answers : AdaptiveBlocks.Answers Fields)
    (released : Fin count × GeneralPayload.Payload × WordBlock) :
    let result := IndexedOfferedSimulation.afterRelease oracle preStrategy indices postStrategy answers released
    (result.1.1, result.2.1, result.2.2.1) =
      let before := (preStrategy).run oracle answers
      (before, some released,
        RoutingPrefix.observe alpha beta
          (PrefixCounting.flat bound pool first pub fits outside (Function.update answers (indices before released.1) released.2.2))
          (SourceExecution.compileTyped enough terminal (post before.1 (some released)))
          (SourcePostRouting.releasedRouting alpha (PostRouting.state before.2)
            (fun index => SourceScanOrder.candidateLabels enough pool first pub fits alpha outside
              (contexts before.1.1.1) before.1.1.2 (nonces index)) (some released))) := by
  rcases released with ⟨index, payload, words⟩
  simp only [IndexedOfferedSimulation.afterRelease, CacheRefresh.observed, RejectedQueries.observe, SigningPatch.patch_some]
  rw [post_run enough pool first pub fits alpha beta outside terminal contexts nonces post]


/-- The source game's post is exactly the later phase used by the visible
window bound, including the selected index's complete label prefix. -/
theorem post_later (oracle : UpstreamTable) (answers : AdaptiveBlocks.Answers Fields)
    (selected : Fin count) (payload : GeneralPayload.Payload) (words : WordBlock) :
    let before := (preStrategy).run oracle answers
    (postStrategy before (some (selected, payload, words))).run oracle
      (Function.update answers (indices before selected) words) =
      SourceVisiblePrediction.later enough pool first pub fits outside alpha beta
        (fun value : ReleasedContextHistory.PreValue bound Before => contexts value.1.1) (fun value => value.1.2)
        (fun _ => nonces) (fun _ => OfferedRetainedAverage.positions selected)
        (fun _ => some selected) (fun _ => words) splitClient
        (fun prior => SourceExecution.compileTyped enough terminal (post prior (some (selected, payload, words)))) answers := by
  dsimp only
  rw [post_run enough pool first pub fits alpha beta outside terminal contexts nonces post]
  have prior := before_record enough pool first pub fits alpha beta outside terminal contexts components pre oracle answers
  have valueEq := congrArg (fun result => result.1.1) prior
  have routingEq := congrArg Prod.snd prior
  dsimp only at valueEq routingEq
  unfold SourceVisiblePrediction.later SourceVisiblePrediction.current
  dsimp only
  rw [SourceErasureExecution.release_flat]
  change RoutingPrefix.observe alpha beta _ _ _ = RoutingPrefix.observe alpha beta
    (PrefixCounting.flat bound pool first pub fits outside
      (Function.update answers (SourceComponentLocality.label bound enough pool first pub fits outside
        (contexts (SourceVisiblePrediction.prior pool first pub fits outside alpha beta splitClient answers).1.1.1.1)
        (SourceVisiblePrediction.prior pool first pub fits outside alpha beta splitClient answers).1.1.1.2 (nonces selected)) words)) _ _
  change ((preStrategy).run oracle answers).1 =
    (SourceVisiblePrediction.prior pool first pub fits outside alpha beta splitClient answers).1.1 at valueEq
  change PostRouting.state ((preStrategy).run oracle answers).2 =
    (SourceVisiblePrediction.prior pool first pub fits outside alpha beta splitClient answers).2 at routingEq
  rw [← valueEq, ← routingEq]
  unfold SourceSigningPrephase.indices SourcePostRouting.releasedRouting SourcePostRouting.consumed
    SourceErasureProbability.scanLabels OfferedRetainedAverage.positions
  simp only [List.flatMap, List.map_take, List.map_ofFn, Function.comp_def, id_eq]


/-- The actual indexed offered view uses the very same later phase as the
counted/window experiment, with its original pre cache still retained. -/
theorem offered_later (oracle : UpstreamTable) (answers : AdaptiveBlocks.Answers Fields)
    (selected : Fin count) (payload : GeneralPayload.Payload) (words : WordBlock) :
    let result := IndexedOfferedSimulation.afterRelease oracle preStrategy indices postStrategy answers (selected, payload, words)
    (result.1.1, result.2.1, result.2.2.1) =
      ((preStrategy).run oracle answers, some (selected, payload, words),
        SourceVisiblePrediction.later enough pool first pub fits outside alpha beta
          (fun value : ReleasedContextHistory.PreValue bound Before => contexts value.1.1) (fun value => value.1.2)
          (fun _ => nonces) (fun _ => OfferedRetainedAverage.positions selected)
          (fun _ => some selected) (fun _ => words) splitClient
          (fun prior => SourceExecution.compileTyped enough terminal (post prior (some (selected, payload, words)))) answers) := by
  simp only [IndexedOfferedSimulation.afterRelease, CacheRefresh.observed, RejectedQueries.observe, SigningPatch.patch_some]
  rw [post_later enough pool first pub fits alpha beta outside terminal contexts components pre nonces post oracle answers selected payload words]

end PQSBImprove.Security.OfferedPhaseAlignment
