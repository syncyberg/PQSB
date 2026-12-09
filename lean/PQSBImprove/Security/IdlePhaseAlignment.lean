/- Reconstruct the explicit no-release source experiment as one actual
prephase, complete discarded label scan, and actual post. All cache fields
and original observations remain intact; no prediction assumption is used. -/
import PQSBImprove.Security.OfferedPhaseAlignment
import PQSBImprove.Security.SourceViewSafety
import PQSBImprove.Security.RestoredGeneratedSource

namespace PQSBImprove.Security.IdlePhaseAlignment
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

local notation "splitClient" => SourceExecution.compileTyped enough terminal (OracleComp.withQueryLog (SourceSigningPrephase.enrich enough contexts components pre))
local notation "preStrategy" => SourceSigningPrephase.preStrategy enough pool first pub fits alpha beta outside terminal contexts components pre
local notation "indices" => SourceSigningPrephase.indices enough pool first pub fits outside contexts nonces
local notation "postStrategy" => SourceExecution.postStrategy enough pool first pub fits contexts nonces post alpha beta outside terminal
local notation "flat" => PrefixCounting.flat bound pool first pub fits outside answers

noncomputable def before := PrefixCounting.observation alpha beta flat splitClient (empty _ _)

noncomputable def labels := (List.ofFn (id : Fin count → Fin count)).flatMap fun index =>
  SourceScanOrder.candidateLabels enough pool first pub fits alpha outside
    (contexts (before enough pool first pub fits alpha beta outside terminal contexts components pre answers).1.1.1.1)
    (before enough pool first pub fits alpha beta outside terminal contexts components pre answers).1.1.1.2 (nonces index)

noncomputable def cache := (PrefixCounting.observation alpha beta flat
  (RoutingPrefix.scan (labels enough pool first pub fits alpha beta outside terminal contexts components pre nonces answers))
  (before enough pool first pub fits alpha beta outside terminal contexts components pre answers).2).2

noncomputable def actual := PrefixCounting.observation alpha beta
  flat
  (SourceExecution.compileTyped enough terminal
    (post (before enough pool first pub fits alpha beta outside terminal contexts components pre answers).1.1 (none : SourceExecution.Release count GeneralPayload.Payload)))
  (cache enough pool first pub fits alpha beta outside terminal contexts components pre nonces answers)

noncomputable def view : SourceExecution.View bound count Before After GeneralPayload.Payload :=
  let prior := (preStrategy).run oracle answers
  (prior, none, (postStrategy prior none).run oracle answers)

include enough in
theorem before_invariant : (before enough pool first pub fits alpha beta outside terminal contexts components pre answers).2.Invariant :=
  RestoredGeneratedSource.observation_invariant alpha beta flat splitClient (empty _ _) (empty_invariant _ _) (FlatAgreement.consistent_empty _)

theorem before_consistent : Consistent alpha beta flat (before enough pool first pub fits alpha beta outside terminal contexts components pre answers).2 :=
  RestoredGeneratedSource.observation_consistent alpha beta flat splitClient (empty _ _) (consistent_empty _ _ _)

theorem cache_invariant : (cache enough pool first pub fits alpha beta outside terminal contexts components pre nonces answers).Invariant :=
  RestoredGeneratedSource.observation_invariant alpha beta flat _ _
    (before_invariant enough pool first pub fits alpha beta outside terminal contexts components pre answers)
    (before_consistent enough pool first pub fits alpha beta outside terminal contexts components pre answers).flat

theorem cache_consistent : Consistent alpha beta flat (cache enough pool first pub fits alpha beta outside terminal contexts components pre nonces answers) :=
  RestoredGeneratedSource.observation_consistent alpha beta flat _ _
    (before_consistent enough pool first pub fits alpha beta outside terminal contexts components pre answers)

theorem scan_log :
    (PrefixCounting.observation alpha beta flat
      (RoutingPrefix.scan (labels enough pool first pub fits alpha beta outside terminal contexts components pre nonces answers))
      (before enough pool first pub fits alpha beta outside terminal contexts components pre answers).2).1.2.map Sigma.fst =
      labels enough pool first pub fits alpha beta outside terminal contexts components pre nonces answers := by
  have projected := PostRouting.observations_eq alpha beta flat
    (RoutingPrefix.scan (labels enough pool first pub fits alpha beta outside terminal contexts components pre nonces answers))
    (before enough pool first pub fits alpha beta outside terminal contexts components pre answers).2
    (before_consistent enough pool first pub fits alpha beta outside terminal contexts components pre answers)
  have same := congrArg (fun result => result.1.2.map Sigma.fst) projected
  exact same.symm.trans (RoutingPrefix.scan_labels _ _ _ _ _)

theorem cache_shadow : RoutingSafety.capture (cache enough pool first pub fits alpha beta outside terminal contexts components pre nonces answers) =
    RoutingSafety.replay alpha (RoutingSafety.capture (before enough pool first pub fits alpha beta outside terminal contexts components pre answers).2)
      (labels enough pool first pub fits alpha beta outside terminal contexts components pre nonces answers) := by
  rw [cache, RoutingSafety.replay_observation, scan_log]

theorem cache_routing : PostRouting.state (cache enough pool first pub fits alpha beta outside terminal contexts components pre nonces answers) =
    PostRouting.replay alpha (PostRouting.state (before enough pool first pub fits alpha beta outside terminal contexts components pre answers).2)
      (labels enough pool first pub fits alpha beta outside terminal contexts components pre nonces answers) := by
  have projected := PostRouting.observations_eq alpha beta flat
    (RoutingPrefix.scan (labels enough pool first pub fits alpha beta outside terminal contexts components pre nonces answers))
    (before enough pool first pub fits alpha beta outside terminal contexts components pre answers).2
    (before_consistent enough pool first pub fits alpha beta outside terminal contexts components pre answers)
  exact (congrArg Prod.snd projected).symm.trans (RoutingPrefix.scan_state _ _ _ _ _)

theorem released_routing : SourcePostRouting.releasedRouting alpha
    (PostRouting.state (before enough pool first pub fits alpha beta outside terminal contexts components pre answers).2)
    (fun index => SourceScanOrder.candidateLabels enough pool first pub fits alpha outside
      (contexts (before enough pool first pub fits alpha beta outside terminal contexts components pre answers).1.1.1.1)
      (before enough pool first pub fits alpha beta outside terminal contexts components pre answers).1.1.1.2 (nonces index))
    (none : SourceExecution.Release count GeneralPayload.Payload) =
    PostRouting.state (cache enough pool first pub fits alpha beta outside terminal contexts components pre nonces answers) := by
  rw [cache_routing]
  simp only [SourcePostRouting.releasedRouting, SourcePostRouting.consumed, labels,
    List.flatMap, List.map_ofFn, Function.comp_def, id_eq]

/-- Exact same post result, raw log and routing state in the source view. -/
theorem post_eq : (view enough pool first pub fits alpha beta outside terminal contexts components pre nonces post oracle answers).2.2 =
    let result := actual enough pool first pub fits alpha beta outside terminal contexts components pre nonces post answers
    (result.1, PostRouting.state result.2) := by
  unfold view
  rw [OfferedPhaseAlignment.pre_run]
  dsimp only
  rw [OfferedPhaseAlignment.post_run]
  change RoutingPrefix.observe alpha beta flat
    (SourceExecution.compileTyped enough terminal
      (post (before enough pool first pub fits alpha beta outside terminal contexts components pre answers).1.1 none))
    (SourcePostRouting.releasedRouting alpha
      (PostRouting.state (before enough pool first pub fits alpha beta outside terminal contexts components pre answers).2)
      (fun index => SourceScanOrder.candidateLabels enough pool first pub fits alpha outside
        (contexts (before enough pool first pub fits alpha beta outside terminal contexts components pre answers).1.1.1.1)
        (before enough pool first pub fits alpha beta outside terminal contexts components pre answers).1.1.1.2 (nonces index))
      (none : SourceExecution.Release count GeneralPayload.Payload)) = _
  rw [released_routing]
  exact PostRouting.observations_eq alpha beta flat _ _
    (cache_consistent enough pool first pub fits alpha beta outside terminal contexts components pre nonces answers)


theorem view_before : (view enough pool first pub fits alpha beta outside terminal contexts components pre nonces post oracle answers).1 =
    ((before enough pool first pub fits alpha beta outside terminal contexts components pre answers).1.1,
      (before enough pool first pub fits alpha beta outside terminal contexts components pre answers).2) := by
  exact OfferedPhaseAlignment.pre_run enough pool first pub fits alpha beta outside terminal contexts components pre oracle answers

theorem view_release : (view enough pool first pub fits alpha beta outside terminal contexts components pre nonces post oracle answers).2.1 =
    none := rfl

theorem consumed_labels : SourcePostRouting.consumed
    (fun index => SourceScanOrder.candidateLabels enough pool first pub fits alpha outside
      (contexts (before enough pool first pub fits alpha beta outside terminal contexts components pre answers).1.1.1.1)
      (before enough pool first pub fits alpha beta outside terminal contexts components pre answers).1.1.1.2 (nonces index))
    (none : SourceExecution.Release count GeneralPayload.Payload) =
    labels enough pool first pub fits alpha beta outside terminal contexts components pre nonces answers := by
  simp only [SourcePostRouting.consumed, labels,
    List.flatMap, List.map_ofFn, Function.comp_def, id_eq]

/-- All original phase data are retained; only the post cache is projected
to its routing state in the source view. -/
theorem view_eq : view enough pool first pub fits alpha beta outside terminal contexts components pre nonces post oracle answers =
    let prior := before enough pool first pub fits alpha beta outside terminal contexts components pre answers
    let result := actual enough pool first pub fits alpha beta outside terminal contexts components pre nonces post answers
    ((prior.1.1, prior.2), none, (result.1, PostRouting.state result.2)) := by
  exact Prod.ext (view_before enough pool first pub fits alpha beta outside terminal contexts components pre nonces post oracle answers)
    (Prod.ext (view_release enough pool first pub fits alpha beta outside terminal contexts components pre nonces post oracle answers)
      (post_eq enough pool first pub fits alpha beta outside terminal contexts components pre nonces post oracle answers))

/-- Literal no-release source sampling has exactly this phase view. The
challenge query logs used for accounting are the only erased projection. -/
theorem idle_event (event : SourceExecution.View bound count Before After GeneralPayload.Payload → Prop) :
    WholeSigningSimulation.idle oracle preStrategy postStrategy
      (fun result => event (result.1.1, result.2.1, result.2.2.1)) =
      (do let source ← $ᵗ (AdaptiveBlocks.Answers Fields)
          pure (event (view enough pool first pub fits alpha beta outside terminal contexts components pre nonces post oracle source))) := rfl

/-- The observable source flag is the exact final post flag.
The proof includes the complete scan presence/ownership replay. -/
theorem good_iff : SourceViewSafety.Good enough pool first pub fits outside alpha contexts nonces
    (view enough pool first pub fits alpha beta outside terminal contexts components pre nonces post oracle answers) ↔
    (actual enough pool first pub fits alpha beta outside terminal contexts components pre nonces post answers).2.failed = false := by
  have failure := RoutingSafety.failure_observation alpha beta flat
    (SourceExecution.compileTyped enough terminal
      (post (before enough pool first pub fits alpha beta outside terminal contexts components pre answers).1.1 none))
    (cache enough pool first pub fits alpha beta outside terminal contexts components pre nonces answers)
  unfold SourceViewSafety.Good SourceViewSafety.shadow
  rw [view_before, view_release, post_eq]
  dsimp only
  rw [consumed_labels, RoutingSafety.replay_append, ← cache_shadow]
  change (actual enough pool first pub fits alpha beta outside terminal contexts components pre nonces post answers).2.failed =
    (RoutingSafety.replay alpha (RoutingSafety.capture (cache enough pool first pub fits alpha beta outside terminal contexts components pre nonces answers))
      ((actual enough pool first pub fits alpha beta outside terminal contexts components pre nonces post answers).1.2.map Sigma.fst)).failed at failure
  rw [← failure]

end PQSBImprove.Security.IdlePhaseAlignment
