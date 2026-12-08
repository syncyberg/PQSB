/- Derive the full annotated source-erasure execution from a restored
post boundary. The reconstructed scan is proof-only: it keeps every routing
label, derives its actual replies, and introduces no adversary query charge.
Fresh-prefix equality remains tied to the actual pre-execution. -/
import PQSBImprove.Security.FactoredScanAnnotations
import PQSBImprove.Security.HybridRawPrefix

namespace PQSBImprove.Security.SourceErasureExecution
open OracleComp OracleSpec LazyDoubleHash DeferredPrivateTables
open TypedHashChain ByteDoubleHash Selection Sighash Sighash.CanonicalFields
open CausalErasure PostRouting
open scoped ENNReal

section Generic
variable {Outer Middle Result : Type} [DecidableEq Outer] [DecidableEq Middle]

omit [DecidableEq Outer] [DecidableEq Middle] in
theorem scan_append (left right : List (Outer ⊕ Middle)) :
    (RoutingPrefix.scan (left ++ right) : OracleComp (spec Outer Middle) Unit) =
      (RoutingPrefix.scan left >>= fun _ => RoutingPrefix.scan right) := by
  induction left with
  | nil => simp only [List.nil_append, RoutingPrefix.scan, pure_bind]
  | cons query rest ih => simp only [List.cons_append, RoutingPrefix.scan, bind_assoc, ih]

theorem thin_trace (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (client : OracleComp (spec Outer Middle) Result) (routing : State Outer Middle) :
    let actual := RoutingPrefix.observe alpha beta flat client routing
    RoutingPrefix.observe alpha beta flat (RoutingPrefix.scan (actual.1.2.map Sigma.fst)) routing =
      (((), actual.1.2), actual.2) := by
  induction client using OracleComp.inductionOn generalizing routing with
  | pure value => rfl
  | query_bind query next ih =>
    rw [RoutingPrefix.observe_query]
    dsimp only
    simp only [List.map_cons, RoutingPrefix.scan, RoutingPrefix.observe_query]
    rw [ih]

end Generic

variable {bound : Nat} {Before After : Type}

/-- Any actual good table run supplies the structural Run package. The
empty chosen prefix is only a packaging cut; all raw and external steps
are extracted from that same execution. -/
theorem run_of_good (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (client : OracleComp (splitSpec bound) After)
    (good : (PrefixCounting.observation alpha beta flat client (empty _ _)).2.failed = false) :
    ∃ run : AllModeSelector.Run bound After,
      run.alpha = alpha ∧ run.beta = beta ∧ run.flat = flat ∧ run.client = client ∧
      run.result = PrefixCounting.observation alpha beta flat client (empty _ _) := by
  let result := PrefixCounting.observation alpha beta flat client (empty _ _)
  have supported := (InnerSelector.table_facts alpha beta flat client).1
  obtain ⟨log, logged⟩ := FlatQueryLog.simulated_log_exists _ _ _ supported
  have structural := support_simulateQ_subset _ _ logged
  have steps := ExternalPrefix.execution_steps client (empty (Outside32 bound) Middle) (result, log) structural
  refine ⟨{
    alpha := alpha, beta := beta, flat := flat, client := client, result := result,
    returned := rfl, good := good, before := [], after := result.1.2,
    boundary := empty _ _, left := [], right := log,
    head := ExternalPrefix.Steps.nil _, tail := steps, sameRun := rfl }, rfl, rfl, rfl, rfl, rfl⟩

/-- The original pre-observation, exact full scan labels and actual
restored post determine a good full run and its chronological scan segment.
No independently supplied good virtual execution or reply array is used. -/
theorem full_run (alpha : Outside32 bound → Middle) (beta : Middle → Middle)
    (oldFlat flat : Outside32 bound → Middle) (pre : OracleComp (splitSpec bound) Before)
    (labels : List (Outside32 bound ⊕ Middle)) (post : OracleComp (splitSpec bound) After)
    (unchanged : RoutingPrefix.observe alpha beta flat pre (state (empty _ _)) =
      RoutingPrefix.observe alpha beta oldFlat pre (state (empty _ _)))
    (shadow : RoutingSafety.Shadow (Outside32 bound) Middle)
    (located : shadow = RoutingSafety.replay alpha (RoutingSafety.capture (empty _ _))
      ((RoutingPrefix.observe alpha beta oldFlat pre (state (empty _ _))).1.2.map Sigma.fst ++ labels))
    (good : (PrefixCounting.observation alpha beta flat post (RestoredPostCache.restore alpha beta flat shadow)).2.failed = false) :
    let before := RoutingPrefix.observe alpha beta oldFlat pre (state (empty _ _))
    let scanned := RoutingPrefix.observe alpha beta flat (RoutingPrefix.scan labels) before.2
    let after := RoutingPrefix.observe alpha beta flat post (replay alpha before.2 labels)
    ∃ run : AllModeSelector.Run bound After,
      run.alpha = alpha ∧ run.beta = beta ∧ run.flat = flat ∧
      run.result.1.1 = after.1.1 ∧
      run.result.1.2 = before.1.2 ++ scanned.1.2 ++ after.1.2 ∧
      scanned.1.2.map Sigma.fst = labels := by
  dsimp only
  let before := RoutingPrefix.observe alpha beta oldFlat pre (state (empty (Outside32 bound) Middle))
  let allLabels := before.1.2.map Sigma.fst ++ labels
  let client := RoutingPrefix.scan allLabels >>= fun _ => post
  have fullGood := RetainedSelectorRun.full_good alpha beta flat allLabels shadow located post good
  obtain ⟨run, alphaEq, betaEq, flatEq, _, resultEq⟩ := run_of_good alpha beta flat client fullGood
  have prefixTrace := thin_trace alpha beta flat pre (state (empty (Outside32 bound) Middle))
  rw [unchanged] at prefixTrace
  change RoutingPrefix.observe alpha beta flat (RoutingPrefix.scan (before.1.2.map Sigma.fst))
    (state (empty _ _)) = (((), before.1.2), before.2) at prefixTrace
  have projected := PostRouting.observations_eq alpha beta flat client (empty (Outside32 bound) Middle)
    (consistent_empty alpha beta flat)
  have shape : (RoutingPrefix.observe alpha beta flat client (state (empty _ _))).1 =
      ((RoutingPrefix.observe alpha beta flat post (replay alpha before.2 labels)).1.1,
        before.1.2 ++ (RoutingPrefix.observe alpha beta flat (RoutingPrefix.scan labels) before.2).1.2 ++
          (RoutingPrefix.observe alpha beta flat post (replay alpha before.2 labels)).1.2) := by
    simp only [client, allLabels, scan_append, bind_assoc, RoutingPrefix.observe_bind, prefixTrace]
    rw [RoutingPrefix.scan_state]
    simp only [List.append_assoc]
  have observed := (congrArg Prod.fst projected).symm.trans shape
  change (PrefixCounting.observation alpha beta flat client (empty _ _)).1 = _ at observed
  rw [← resultEq] at observed
  refine ⟨run, alphaEq, betaEq, flatEq, ?_, ?_, RoutingPrefix.scan_labels alpha beta flat labels before.2⟩
  · simpa only using congrArg (fun value : After × QueryLog (splitSpec bound) => value.1) observed
  · simpa only using congrArg (fun value : After × QueryLog (splitSpec bound) => value.2) observed

section Source
variable {Nonce : Type} [DecidableEq Nonce]
    (enough : 520 ≤ bound) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle)
    (contexts : Before → Context) (values : Before → Middle × Middle)
    (nonces : Before → Nonce → SourceByteBounds.Nonce) (attempted : Before → List Nonce)
    (selected : Before → Option Nonce) (words : Before → Generator.SigningWordFibers.WordBlock)

noncomputable def updated (answers : AdaptiveBlocks.Answers Fields) (before : Before) : AdaptiveBlocks.Answers Fields := by
  classical
  exact match selected before with
  | none => answers
  | some index => Function.update answers
      (SourceComponentLocality.label bound enough pool first pub fits outside
        (contexts before) (values before) (nonces before index)) (words before)

omit [DecidableEq Nonce] in
theorem release_flat (answers : AdaptiveBlocks.Answers Fields) (before : Before) :
    CoordinateWindowGame.patched
      (SourceErasureProbability.release enough pool first pub fits outside contexts values nonces selected words before)
      (PrefixCounting.flat bound pool first pub fits outside answers) =
      PrefixCounting.flat bound pool first pub fits outside
        (updated enough pool first pub fits outside contexts values nonces selected words answers before) := by
  unfold SourceErasureProbability.release updated
  cases chosen : selected before with
  | none => rfl
  | some index => exact CanonicalRelease.patched_eq bound pool first pub fits outside answers _ _

variable (pre : OracleComp (splitSpec bound) Before) (post : Before → OracleComp (splitSpec bound) After)

/-- Instantiate the erasure event from the actual restored post and the
proved fresh-prefix equality. The full Run, scan labels and hidden replies
are derived rather than supplied as semantic evidence. -/
theorem source_bad (answers : AdaptiveBlocks.Answers Fields)
    (shadow : RoutingSafety.Shadow (Outside32 bound) Middle) :
    let table := PrefixCounting.flat bound pool first pub fits outside answers
    let before := RoutingPrefix.observe alpha beta table pre (state (empty _ _))
    let flat := CoordinateWindowGame.patched
      (SourceErasureProbability.release enough pool first pub fits outside contexts values nonces selected words before.1.1) table
    let labels := SourceErasureProbability.scanLabels enough pool first pub fits outside alpha contexts values nonces attempted before.1.1
    let after := RoutingPrefix.observe alpha beta flat (post before.1.1) (replay alpha before.2 labels)
    let hidden := fun index gate => flat (CanonicalBlocks.input bound pool first pub fits
      (SourceComponentLocality.label bound enough pool first pub fits outside
        (contexts before.1.1) (values before.1.1) (nonces before.1.1 index), gate))
    RoutingPrefix.observe alpha beta flat pre (state (empty _ _)) = before →
    shadow = RoutingSafety.replay alpha (RoutingSafety.capture (empty _ _)) (before.1.2.map Sigma.fst ++ labels) →
    (PrefixCounting.observation alpha beta flat (post before.1.1)
      (RestoredPostCache.restore alpha beta flat shadow)).2.failed = false →
    HiddenPrediction (fun query value => (List.ofFn value).IsInfix (CausalByteHistory.inputBytes (by omega : 32 ≤ bound) query))
      (ErasedPostRead.visible before.1.2 ++
        SourceErasureProbability.promoted enough pool first pub fits outside alpha contexts values nonces attempted selected before.1.1 hidden ++
        ErasedPostRead.visible after.1.2) →
    SourceErasureProbability.Bad enough pool first pub fits outside alpha beta contexts values nonces attempted selected words pre post answers := by
  dsimp only
  intro unchanged located good prediction
  let table := PrefixCounting.flat bound pool first pub fits outside answers
  let before := RoutingPrefix.observe alpha beta table pre (state (empty (Outside32 bound) Middle))
  let flat := CoordinateWindowGame.patched
    (SourceErasureProbability.release enough pool first pub fits outside contexts values nonces selected words before.1.1) table
  let labels := SourceErasureProbability.scanLabels enough pool first pub fits outside alpha contexts values nonces attempted before.1.1
  let scanned := RoutingPrefix.observe alpha beta flat (RoutingPrefix.scan labels) before.2
  let after := RoutingPrefix.observe alpha beta flat (post before.1.1) (replay alpha before.2 labels)
  let hidden := fun index gate => flat (CanonicalBlocks.input bound pool first pub fits
    (SourceComponentLocality.label bound enough pool first pub fits outside
      (contexts before.1.1) (values before.1.1) (nonces before.1.1 index), gate))
  obtain ⟨run, alphaEq, betaEq, flatEq, _, whole, labelsEq⟩ :=
    full_run alpha beta table flat pre labels (post before.1.1) unchanged shadow located good
  have included : scanned.1.2 ⊆ run.result.1.2 := by
    intro entry member
    rw [whole]
    exact List.mem_append_left _ (List.mem_append_right _ member)
  have runLabels : scanned.1.2.map Sigma.fst = (attempted before.1.1).flatMap (fun index =>
      SourceScanOrder.candidateLabels enough pool first pub fits run.alpha outside
        (contexts before.1.1) (values before.1.1) (nonces before.1.1 index)) := by
    rw [alphaEq]
    exact labelsEq
  have factored : run.flat = PrefixCounting.flat bound pool first pub fits outside
      (updated enough pool first pub fits outside contexts values nonces selected words answers before.1.1) :=
    flatEq.trans (release_flat enough pool first pub fits outside contexts values nonces selected words answers before.1.1)
  have annotated := FactoredScanAnnotations.scan enough pool first pub fits outside
    (contexts before.1.1) (values before.1.1) run _ factored (nonces before.1.1) (attempted before.1.1)
    scanned.1.2 included runLabels
  have hiddenEq (index : Nonce) : FactoredScanAnnotations.hidden enough pool first pub fits outside
      (contexts before.1.1) (values before.1.1) (nonces before.1.1 index) run = hidden index := by
    funext gate
    exact congrFun flatEq _
  have scanEq : scanned.1.2 = full (SourceErasureProbability.annotations enough pool first pub fits outside alpha
      contexts values nonces attempted before.1.1 hidden) := by
    simpa only [hiddenEq, alphaEq, SourceErasureProbability.annotations] using annotated
  refine ⟨hidden, run, alphaEq, betaEq, flatEq, ?_, prediction⟩
  change run.result.1.2 = before.1.2 ++ full (SourceErasureProbability.annotations enough pool first pub fits outside alpha
    contexts values nonces attempted before.1.1 hidden) ++ after.1.2
  rw [← scanEq]
  exact whole

/-- This event uses the literal replayed full-label shadow and actual
restored post. It has no Run, supplied history, or free hidden-value witness.
The unchanged-pre guard is discharged by the signing freshness lemma. -/
noncomputable def RestoredBad (answers : AdaptiveBlocks.Answers Fields) : Prop :=
  let table := PrefixCounting.flat bound pool first pub fits outside answers
  let before := RoutingPrefix.observe alpha beta table pre (state (empty _ _))
  let flat := CoordinateWindowGame.patched
    (SourceErasureProbability.release enough pool first pub fits outside contexts values nonces selected words before.1.1) table
  let labels := SourceErasureProbability.scanLabels enough pool first pub fits outside alpha contexts values nonces attempted before.1.1
  let shadow := RoutingSafety.replay alpha (RoutingSafety.capture (empty _ _)) (before.1.2.map Sigma.fst ++ labels)
  let after := RoutingPrefix.observe alpha beta flat (post before.1.1) (replay alpha before.2 labels)
  let hidden := fun index gate => flat (CanonicalBlocks.input bound pool first pub fits
    (SourceComponentLocality.label bound enough pool first pub fits outside
      (contexts before.1.1) (values before.1.1) (nonces before.1.1 index), gate))
  RoutingPrefix.observe alpha beta flat pre (state (empty _ _)) = before ∧
  (PrefixCounting.observation alpha beta flat (post before.1.1)
    (RestoredPostCache.restore alpha beta flat shadow)).2.failed = false ∧
  HiddenPrediction (fun query value => (List.ofFn value).IsInfix (CausalByteHistory.inputBytes (by omega : 32 ≤ bound) query))
    (ErasedPostRead.visible before.1.2 ++
      SourceErasureProbability.promoted enough pool first pub fits outside alpha contexts values nonces attempted selected before.1.1 hidden ++
      ErasedPostRead.visible after.1.2)

theorem restored_bad (answers : AdaptiveBlocks.Answers Fields)
    (bad : RestoredBad enough pool first pub fits outside alpha beta contexts values nonces attempted selected words pre post answers) :
    SourceErasureProbability.Bad enough pool first pub fits outside alpha beta contexts values nonces attempted selected words pre post answers := by
  obtain ⟨unchanged, good, prediction⟩ := bad
  exact source_bad enough pool first pub fits outside alpha beta contexts values nonces attempted selected words pre post
    answers _ unchanged rfl good prediction

/-- The actual restored-event charge uses the unchanged pre/post budgets;
the proof-only scan contributes only the explicit finite window capacity. -/
theorem probability_bound (injective : ∀ before, Function.Injective (nonces before))
    (attemptLimit preQueries postQueries : Nat)
    (attemptBound : ∀ before, (attempted before).length ≤ attemptLimit)
    (preBound : IsTotalQueryBound pre preQueries)
    (postBound : ∀ before, IsTotalQueryBound (post before) postQueries) :
    Pr{let answers ← $ᵗ (AdaptiveBlocks.Answers Fields)}[
      RestoredBad enough pool first pub fits outside alpha beta contexts values nonces attempted selected words pre post answers] ≤
      ((preQueries + postQueries : Nat) : ℝ≥0∞) *
        ((((20 * attemptLimit + (preQueries + postQueries)) * (bound + 1 - 32) : Nat) : ℝ≥0∞) / (2 : ℝ≥0∞)^256) := by
  exact (prEvent_mono _
    (RestoredBad enough pool first pub fits outside alpha beta contexts values nonces attempted selected words pre post)
    (SourceErasureProbability.Bad enough pool first pub fits outside alpha beta contexts values nonces attempted selected words pre post)
    (restored_bad enough pool first pub fits outside alpha beta contexts values nonces attempted selected words pre post)).trans
      (SourceErasureProbability.probability_bound enough pool first pub fits outside alpha beta contexts values nonces attempted selected words
        pre post injective attemptLimit preQueries postQueries attemptBound preBound postBound)

end Source

end PQSBImprove.Security.SourceErasureExecution
