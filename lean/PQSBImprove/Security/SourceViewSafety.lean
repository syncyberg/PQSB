/- Reconstruct the physical final failure flag from the carried pre-cache,
released scan position and actual post labels. No rejected reply is needed.
Combine that visible guard with the proved retained-history safety event. -/
import PQSBImprove.Security.SourcePhysicalSafety

namespace PQSBImprove.Security.SourceViewSafety
open OracleComp OracleSpec Selection Segwit Sighash CanonicalFields TypedHashChain
open ByteDoubleHash LazyDoubleHash SourceExecution SourcePhysicalSafety

variable {bound count : Nat} {Before After Payload K P N S : Type} {componentsCount : Nat}
    (enough : 520 ≤ bound) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
    (alpha : Outside32 bound → Middle) (contexts : Before → Context)
    (nonces : Fin count → SourceByteBounds.Nonce)

noncomputable def shadow (view : View bound count Before After Payload) : RoutingSafety.Shadow (Outside32 bound) Middle :=
  RoutingSafety.replay alpha (RoutingSafety.capture view.1.2)
    (SourcePostRouting.consumed (fun index => SourceScanOrder.candidateLabels enough pool first pub fits alpha outside
      (contexts view.1.1.1.1) view.1.1.1.2 (nonces index)) view.2.1 ++ view.2.2.1.2.map Sigma.fst)

noncomputable def Good (view : View bound count Before After Payload) : Prop :=
  (shadow enough pool first pub fits outside alpha contexts nonces view).failed = false

noncomputable def Safe (view : View bound count Before After Payload) : Prop :=
  Good enough pool first pub fits outside alpha contexts nonces view ∧
    SafeView enough pool first pub fits outside alpha contexts nonces view

variable (components : ∀ before, FullChallengeProgram.ComponentFits bound (contexts before))
    (pre : OracleComp (SharedBaseQueries.RawSpec bound) Before)
    (accept : FixedQueries.AllWords → Option Payload)
    (post : Prior bound Before → Release count Payload → OracleComp (SharedBaseQueries.RawSpec bound) After)
    (beta : Middle → Middle) (terminal : Input bound → Terminal) (answers : AdaptiveBlocks.Answers Fields)
    (construction : Introspection.Script.Construction UpstreamInput Item K P N S componentsCount FixedQueries.AllWords Payload)
    (oracle : UpstreamTable) (key : K) (search : accept = construction.search oracle key)

include search in
theorem physical_good
    (good : (PrefixCounting.observation alpha beta (PrefixCounting.flat bound pool first pub fits outside answers)
      (compileTyped enough terminal (client enough pool first pub fits contexts components pre accept nonces post)) (empty _ _)).2.failed = false) :
    Good enough pool first pub fits outside alpha contexts nonces
      (physicalView enough pool first pub fits contexts components pre accept nonces post alpha beta outside terminal answers) := by
  let flat := PrefixCounting.flat bound pool first pub fits outside answers
  let before := beforePhase enough pool first pub fits contexts components pre alpha beta outside terminal answers
  let scanned := scanPhase enough pool first pub fits contexts components pre accept nonces alpha beta outside terminal answers
  let after := postPhase enough pool first pub fits contexts components pre accept nonces post alpha beta outside terminal answers
  have refinement := scan_refinement enough pool first pub fits contexts components pre accept nonces post
    alpha beta outside terminal answers construction oracle key search good
  have scannedShadow := RoutingSafety.replay_observation alpha beta flat
    (compileTyped enough terminal (scanClient enough pool first pub fits contexts accept nonces before.1.1)) before.2
  have afterFlag := RoutingSafety.failure_observation alpha beta flat
    (compileTyped enough terminal (post before.1.1 scanned.1.1)) scanned.2
  change RoutingSafety.capture scanned.2 = RoutingSafety.replay alpha
    (RoutingSafety.capture before.2) (scanned.1.2.map Sigma.fst) at scannedShadow
  change after.2.failed = (RoutingSafety.replay alpha (RoutingSafety.capture scanned.2)
    (after.1.2.map Sigma.fst)).failed at afterFlag
  have afterGood : after.2.failed = false := by
    rw [client_phases] at good
    exact good
  change (RoutingSafety.replay alpha (RoutingSafety.capture before.2)
    (SourcePostRouting.consumed (fun index => SourceScanOrder.candidateLabels enough pool first pub fits alpha outside
      (contexts before.1.1.1.1) before.1.1.1.2 (nonces index)) scanned.1.1 ++ after.1.2.map Sigma.fst)).failed = false
  rw [← refinement.2, RoutingSafety.replay_append]
  change (RoutingSafety.replay alpha (RoutingSafety.replay alpha (RoutingSafety.capture before.2)
    (scanned.1.2.map Sigma.fst)) (after.1.2.map Sigma.fst)).failed = false
  rw [← scannedShadow, ← afterFlag]
  exact afterGood

include search in
theorem physical_safe (injective : Function.Injective nonces)
    (good : (PrefixCounting.observation alpha beta (PrefixCounting.flat bound pool first pub fits outside answers)
      (compileTyped enough terminal (client enough pool first pub fits contexts components pre accept nonces post)) (empty _ _)).2.failed = false)
    (safe : ¬ CausalBadBound.Bad (CausalByteHistory.unlabel (by omega : 32 ≤ bound)
      (PrefixCounting.observation alpha beta (PrefixCounting.flat bound pool first pub fits outside answers)
        (compileTyped enough terminal (client enough pool first pub fits contexts components pre accept nonces post)) (empty _ _)).1.2)) :
    Safe enough pool first pub fits outside alpha contexts nonces
      (physicalView enough pool first pub fits contexts components pre accept nonces post alpha beta outside terminal answers) :=
  ⟨physical_good enough pool first pub fits outside alpha contexts nonces components pre accept post beta terminal answers construction oracle key search good,
    physical_safety enough pool first pub fits outside contexts components pre accept nonces injective post
      alpha beta terminal answers construction oracle key search good safe⟩

end PQSBImprove.Security.SourceViewSafety
