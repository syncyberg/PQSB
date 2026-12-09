/- Reconstruct the actual offered post as one restored-cache execution.
The prefix cache is obtained by executing the actual enriched prephase and
its complete accepted-prefix labels. The visible failure guard, not a new
goodness assumption, determines whether that same post execution is good. -/
import PQSBImprove.Security.OfferedPhaseAlignment
import PQSBImprove.Security.SourceViewSafety
import PQSBImprove.Security.FreshSourcePrefix

namespace PQSBImprove.Security.OfferedRestoredExecution
open OracleComp OracleSpec Selection Segwit Sighash CanonicalFields Transaction
open TypedHashChain ByteDoubleHash ByteOracleDomains LazyDoubleHash DeferredPrivateTables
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
    (oracle : UpstreamTable) (answers : AdaptiveBlocks.Answers Fields)
    (selected : Fin count) (payload : GeneralPayload.Payload) (words : WordBlock)

local notation "splitClient" => SourceExecution.compileTyped enough terminal (OracleComp.withQueryLog (SourceSigningPrephase.enrich enough contexts components pre))
local notation "preStrategy" => SourceSigningPrephase.preStrategy enough pool first pub fits alpha beta outside terminal contexts components pre
local notation "indices" => SourceSigningPrephase.indices enough pool first pub fits outside contexts nonces
local notation "postStrategy" => SourceExecution.postStrategy enough pool first pub fits contexts nonces post alpha beta outside terminal
local notation "flat" => PrefixCounting.flat bound pool first pub fits outside answers

noncomputable def before := PrefixCounting.observation alpha beta flat splitClient (empty _ _)

noncomputable def labels := (OfferedRetainedAverage.positions selected).flatMap fun index =>
  SourceScanOrder.candidateLabels enough pool first pub fits alpha outside
    (contexts (before enough pool first pub fits alpha beta outside terminal contexts components pre answers).1.1.1.1)
    (before enough pool first pub fits alpha beta outside terminal contexts components pre answers).1.1.1.2 (nonces index)

noncomputable def cache := (PrefixCounting.observation alpha beta flat
  (RoutingPrefix.scan (labels enough pool first pub fits alpha beta outside terminal contexts components pre nonces answers selected))
  (before enough pool first pub fits alpha beta outside terminal contexts components pre answers).2).2

noncomputable def current := PrefixCounting.flat bound pool first pub fits outside
  (Function.update answers
    (SourceComponentLocality.label bound enough pool first pub fits outside
      (contexts (before enough pool first pub fits alpha beta outside terminal contexts components pre answers).1.1.1.1)
      (before enough pool first pub fits alpha beta outside terminal contexts components pre answers).1.1.1.2 (nonces selected)) words)

noncomputable def actual := PrefixCounting.observation alpha beta
  (current enough pool first pub fits alpha beta outside terminal contexts components pre nonces answers selected words)
  (SourceExecution.compileTyped enough terminal
    (post (before enough pool first pub fits alpha beta outside terminal contexts components pre answers).1.1 (some (selected, payload, words))))
  (RestoredPostCache.restore alpha beta
    (current enough pool first pub fits alpha beta outside terminal contexts components pre nonces answers selected words)
    (RoutingSafety.capture (cache enough pool first pub fits alpha beta outside terminal contexts components pre nonces answers selected)))

noncomputable def view : SourceExecution.View bound count Before After GeneralPayload.Payload :=
  let result := IndexedOfferedSimulation.afterRelease oracle preStrategy indices postStrategy answers (selected, payload, words)
  (result.1.1, result.2.1, result.2.2.1)

include enough in
theorem before_invariant : (before enough pool first pub fits alpha beta outside terminal contexts components pre answers).2.Invariant :=
  RestoredGeneratedSource.observation_invariant alpha beta flat splitClient (empty _ _) (empty_invariant _ _) (FlatAgreement.consistent_empty _)

theorem before_consistent : Consistent alpha beta flat (before enough pool first pub fits alpha beta outside terminal contexts components pre answers).2 :=
  RestoredGeneratedSource.observation_consistent alpha beta flat splitClient (empty _ _) (consistent_empty _ _ _)

theorem cache_invariant : (cache enough pool first pub fits alpha beta outside terminal contexts components pre nonces answers selected).Invariant :=
  RestoredGeneratedSource.observation_invariant alpha beta flat _ _
    (before_invariant enough pool first pub fits alpha beta outside terminal contexts components pre answers)
    (before_consistent enough pool first pub fits alpha beta outside terminal contexts components pre answers).flat

theorem cache_consistent : Consistent alpha beta flat (cache enough pool first pub fits alpha beta outside terminal contexts components pre nonces answers selected) :=
  RestoredGeneratedSource.observation_consistent alpha beta flat _ _
    (before_consistent enough pool first pub fits alpha beta outside terminal contexts components pre answers)

theorem restored_invariant : (RestoredPostCache.restore alpha beta
    (current enough pool first pub fits alpha beta outside terminal contexts components pre nonces answers selected words)
    (RoutingSafety.capture (cache enough pool first pub fits alpha beta outside terminal contexts components pre nonces answers selected))).Invariant :=
  RestoredPostCache.invariant alpha beta _ _
    (cache_invariant enough pool first pub fits alpha beta outside terminal contexts components pre nonces answers selected)
    (cache_consistent enough pool first pub fits alpha beta outside terminal contexts components pre nonces answers selected).first

theorem scan_log :
    (PrefixCounting.observation alpha beta flat
      (RoutingPrefix.scan (labels enough pool first pub fits alpha beta outside terminal contexts components pre nonces answers selected))
      (before enough pool first pub fits alpha beta outside terminal contexts components pre answers).2).1.2.map Sigma.fst =
      labels enough pool first pub fits alpha beta outside terminal contexts components pre nonces answers selected := by
  have projected := PostRouting.observations_eq alpha beta flat
    (RoutingPrefix.scan (labels enough pool first pub fits alpha beta outside terminal contexts components pre nonces answers selected))
    (before enough pool first pub fits alpha beta outside terminal contexts components pre answers).2
    (before_consistent enough pool first pub fits alpha beta outside terminal contexts components pre answers)
  have same := congrArg (fun result => result.1.2.map Sigma.fst) projected
  exact same.symm.trans (RoutingPrefix.scan_labels _ _ _ _ _)

theorem cache_shadow : RoutingSafety.capture (cache enough pool first pub fits alpha beta outside terminal contexts components pre nonces answers selected) =
    RoutingSafety.replay alpha (RoutingSafety.capture (before enough pool first pub fits alpha beta outside terminal contexts components pre answers).2)
      (labels enough pool first pub fits alpha beta outside terminal contexts components pre nonces answers selected) := by
  rw [cache, RoutingSafety.replay_observation, scan_log]

theorem cache_routing : PostRouting.state (cache enough pool first pub fits alpha beta outside terminal contexts components pre nonces answers selected) =
    PostRouting.replay alpha (PostRouting.state (before enough pool first pub fits alpha beta outside terminal contexts components pre answers).2)
      (labels enough pool first pub fits alpha beta outside terminal contexts components pre nonces answers selected) := by
  have projected := PostRouting.observations_eq alpha beta flat
    (RoutingPrefix.scan (labels enough pool first pub fits alpha beta outside terminal contexts components pre nonces answers selected))
    (before enough pool first pub fits alpha beta outside terminal contexts components pre answers).2
    (before_consistent enough pool first pub fits alpha beta outside terminal contexts components pre answers)
  exact (congrArg Prod.snd projected).symm.trans (RoutingPrefix.scan_state _ _ _ _ _)

theorem released_routing : SourcePostRouting.releasedRouting alpha
    (PostRouting.state (before enough pool first pub fits alpha beta outside terminal contexts components pre answers).2)
    (fun index => SourceScanOrder.candidateLabels enough pool first pub fits alpha outside
      (contexts (before enough pool first pub fits alpha beta outside terminal contexts components pre answers).1.1.1.1)
      (before enough pool first pub fits alpha beta outside terminal contexts components pre answers).1.1.1.2 (nonces index))
    (some (selected, payload, words)) =
    PostRouting.state (cache enough pool first pub fits alpha beta outside terminal contexts components pre nonces answers selected) := by
  rw [cache_routing]
  simp only [SourcePostRouting.releasedRouting, SourcePostRouting.consumed, labels,
    OfferedRetainedAverage.positions, List.flatMap, List.map_take, List.map_ofFn, Function.comp_def, id_eq]

/-- Exact same post result, raw log and routing state in the source view. -/
theorem post_eq : (view enough pool first pub fits alpha beta outside terminal contexts components pre nonces post oracle answers selected payload words).2.2 =
    let result := actual enough pool first pub fits alpha beta outside terminal contexts components pre nonces post answers selected payload words
    (result.1, PostRouting.state result.2) := by
  unfold view
  rw [OfferedPhaseAlignment.offered_view, OfferedPhaseAlignment.pre_run]
  dsimp only
  change RoutingPrefix.observe alpha beta
    (current enough pool first pub fits alpha beta outside terminal contexts components pre nonces answers selected words)
    (SourceExecution.compileTyped enough terminal
      (post (before enough pool first pub fits alpha beta outside terminal contexts components pre answers).1.1 (some (selected, payload, words))))
    (SourcePostRouting.releasedRouting alpha
      (PostRouting.state (before enough pool first pub fits alpha beta outside terminal contexts components pre answers).2)
      (fun index => SourceScanOrder.candidateLabels enough pool first pub fits alpha outside
        (contexts (before enough pool first pub fits alpha beta outside terminal contexts components pre answers).1.1.1.1)
        (before enough pool first pub fits alpha beta outside terminal contexts components pre answers).1.1.1.2 (nonces index))
      (some (selected, payload, words))) = _
  rw [released_routing]
  exact RestoredPostCache.observations alpha beta
    (current enough pool first pub fits alpha beta outside terminal contexts components pre nonces answers selected words)
    (RoutingSafety.capture (cache enough pool first pub fits alpha beta outside terminal contexts components pre nonces answers selected))
    (SourceExecution.compileTyped enough terminal
      (post (before enough pool first pub fits alpha beta outside terminal contexts components pre answers).1.1 (some (selected, payload, words))))


theorem view_before : (view enough pool first pub fits alpha beta outside terminal contexts components pre nonces post oracle answers selected payload words).1 =
    ((before enough pool first pub fits alpha beta outside terminal contexts components pre answers).1.1,
      (before enough pool first pub fits alpha beta outside terminal contexts components pre answers).2) := by
  exact OfferedPhaseAlignment.pre_run enough pool first pub fits alpha beta outside terminal contexts components pre oracle answers

theorem view_release : (view enough pool first pub fits alpha beta outside terminal contexts components pre nonces post oracle answers selected payload words).2.1 =
    some (selected, payload, words) := rfl

theorem consumed_labels : SourcePostRouting.consumed
    (fun index => SourceScanOrder.candidateLabels enough pool first pub fits alpha outside
      (contexts (before enough pool first pub fits alpha beta outside terminal contexts components pre answers).1.1.1.1)
      (before enough pool first pub fits alpha beta outside terminal contexts components pre answers).1.1.1.2 (nonces index))
    (some (selected, payload, words)) =
    labels enough pool first pub fits alpha beta outside terminal contexts components pre nonces answers selected := by
  simp only [SourcePostRouting.consumed, labels, OfferedRetainedAverage.positions,
    List.flatMap, List.map_take, List.map_ofFn, Function.comp_def, id_eq]

/-- The observable source flag is the exact final restored-post flag.
The proof includes the complete scan presence/ownership replay. -/
theorem good_iff : SourceViewSafety.Good enough pool first pub fits outside alpha contexts nonces
    (view enough pool first pub fits alpha beta outside terminal contexts components pre nonces post oracle answers selected payload words) ↔
    (actual enough pool first pub fits alpha beta outside terminal contexts components pre nonces post answers selected payload words).2.failed = false := by
  have failure := RestoredPostCache.failure alpha beta
    (current enough pool first pub fits alpha beta outside terminal contexts components pre nonces answers selected words)
    (RoutingSafety.capture (cache enough pool first pub fits alpha beta outside terminal contexts components pre nonces answers selected))
    (SourceExecution.compileTyped enough terminal
      (post (before enough pool first pub fits alpha beta outside terminal contexts components pre answers).1.1 (some (selected, payload, words))))
  unfold SourceViewSafety.Good SourceViewSafety.shadow
  rw [view_before, view_release, post_eq]
  dsimp only
  rw [consumed_labels, RoutingSafety.replay_append, ← cache_shadow]
  change (actual enough pool first pub fits alpha beta outside terminal contexts components pre nonces post answers selected payload words).2.failed =
    (RoutingSafety.replay alpha (RoutingSafety.capture (cache enough pool first pub fits alpha beta outside terminal contexts components pre nonces answers selected))
      ((actual enough pool first pub fits alpha beta outside terminal contexts components pre nonces post answers selected payload words).1.2.map Sigma.fst)).failed at failure
  rw [← failure]

/-- The source comparison's actual challenge-log guard implies the exact
label freshness required to preserve the whole enriched pre-return. -/
theorem fresh_label
    (fresh : ¬ FreshReleasedLabel.Cached indices
      (IndexedOfferedSimulation.afterRelease oracle preStrategy indices postStrategy answers (selected, payload, words))) :
    indices ((preStrategy).run oracle answers) selected ∉ (preStrategy).labels oracle answers := by
  intro present
  apply fresh
  refine ⟨(selected, payload, words), rfl, ?_⟩
  exact (FreshReleasedLabel.observed_labels oracle preStrategy answers).symm ▸ present

/-- Programming only that unqueried release preserves all actual pre
responses and the routing state, not just the returned transaction. -/
theorem unchanged
    (fresh : ¬ FreshReleasedLabel.Cached indices
      (IndexedOfferedSimulation.afterRelease oracle preStrategy indices postStrategy answers (selected, payload, words))) :
    RoutingPrefix.observe alpha beta
      (current enough pool first pub fits alpha beta outside terminal contexts components pre nonces answers selected words)
      splitClient (PostRouting.state (empty _ _)) =
      RoutingPrefix.observe alpha beta flat splitClient (PostRouting.state (empty _ _)) := by
  have labelFresh := fresh_label enough pool first pub fits alpha beta outside terminal contexts components pre nonces post oracle answers selected payload words fresh
  have retained := FreshSourcePrefix.return_update enough pool first pub fits alpha beta outside terminal contexts components pre oracle answers
    (indices ((preStrategy).run oracle answers) selected) words labelFresh
  have runEq : (preStrategy).run oracle (Function.update answers (indices ((preStrategy).run oracle answers) selected) words) =
      (preStrategy).run oracle answers := by
    exact (SourceSigningPrephase.strategy_run oracle _
      (SourceSigningPrephase.program enough pool first pub fits alpha beta outside terminal contexts components pre)).trans
      (retained.trans (SourceSigningPrephase.strategy_run oracle answers
        (SourceSigningPrephase.program enough pool first pub fits alpha beta outside terminal contexts components pre)).symm)
  have labelEq := OfferedPhaseAlignment.pre_run enough pool first pub fits alpha beta outside terminal contexts components pre oracle answers
  have currentEq : current enough pool first pub fits alpha beta outside terminal contexts components pre nonces answers selected words =
      PrefixCounting.flat bound pool first pub fits outside (Function.update answers (indices ((preStrategy).run oracle answers) selected) words) := by
    rw [labelEq]
    rfl
  rw [currentEq, ← OfferedPhaseAlignment.before_record, ← OfferedPhaseAlignment.before_record]
  rw [runEq]

end PQSBImprove.Security.OfferedRestoredExecution
