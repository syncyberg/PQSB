/- The literal same-run deleted-history exception has the proved finite
coordinate-window bound. Canonical background and released-cache identities,
full scan labels and promoted retained input windows are derived here.
The event still names the exact good run and phase/log equality: it is not an
assumed acceptance implication or a new independent physical sampling law. -/
import PQSBImprove.Security.CanonicalRelease
import PQSBImprove.Security.ErasedCoordinateEvent
import PQSBImprove.Security.SourceCoordinateWindows

namespace PQSBImprove.Security.SourceErasureProbability
open OracleComp OracleSpec Selection Sighash Sighash.CanonicalFields TypedHashChain
open ByteDoubleHash PostRouting CausalErasure CausalByteHistory
open scoped ENNReal

variable {bound : Nat} {Before After Nonce : Type} [DecidableEq Nonce]
    (enough : 520 ≤ bound) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle)
    (contexts : Before → Context) (values : Before → Middle × Middle)
    (nonces : Before → Nonce → SourceByteBounds.Nonce) (attempted : Before → List Nonce)
    (selected : Before → Option Nonce) (words : Before → Generator.SigningWordFibers.WordBlock)

noncomputable def release (before : Before) : Outside32 bound → Option Middle :=
  match selected before with
  | none => fun _ => none
  | some index => CanonicalRelease.cache bound pool first pub fits
      (SourceComponentLocality.label bound enough pool first pub fits outside
        (contexts before) (values before) (nonces before index)) (words before)

noncomputable def scanLabels (before : Before) : List (Outside32 bound ⊕ Middle) :=
  (attempted before).flatMap (fun index => SourceScanOrder.candidateLabels enough pool first pub fits
    alpha outside (contexts before) (values before) (nonces before index))

noncomputable def annotations (before : Before) (hidden : Nonce → Fin 9 → Middle) :
    List (Bool × Sigma (splitSpec bound)) :=
  (attempted before).flatMap (fun index => MinimalScanAnnotations.candidate enough pool first pub fits
    alpha outside (contexts before) (values before) (nonces before index) (hidden index))

noncomputable def promoted (before : Before) (hidden : Nonce → Fin 9 → Middle) :
    List (Bool × Sigma (splitSpec bound)) :=
  (attempted before).flatMap (fun index => ReleasedScanAnnotations.reveal (selected before) index
    (MinimalScanAnnotations.candidate enough pool first pub fits alpha outside
      (contexts before) (values before) (nonces before index) (hidden index)))

omit [DecidableEq Nonce] in
theorem annotation_labels (before : Before) (hidden : Nonce → Fin 9 → Middle) :
    (full (annotations enough pool first pub fits outside alpha contexts values nonces attempted before hidden)).map Sigma.fst =
      scanLabels enough pool first pub fits outside alpha contexts values nonces attempted before := by
  rw [annotations, MinimalScanAnnotations.full_flatMap, List.map_flatMap]
  exact List.flatMap_congr (fun index _ => MinimalScanAnnotations.candidate_labels enough pool first pub fits
    alpha outside (contexts before) (values before) (nonces before index) (hidden index))

omit [DecidableEq Nonce] in
theorem release_rejected (injective : ∀ before, Function.Injective (nonces before))
    (before : Before) (index : Nonce) (rejected : selected before ≠ some index) (gate : Fin 9) :
    release enough pool first pub fits outside contexts values nonces selected words before
      (CanonicalBlocks.input bound pool first pub fits
        (SourceComponentLocality.label bound enough pool first pub fits outside
          (contexts before) (values before) (nonces before index), gate)) = none := by
  unfold release
  cases choice : selected before with
  | none => rfl
  | some chosen =>
    exact CanonicalRelease.rejected bound pool first pub fits enough outside (contexts before) (values before)
      (nonces before) (injective before) chosen index (by intro same; subst index; exact rejected choice) (words before) gate

variable (pre : OracleComp (splitSpec bound) Before) (post : Before → OracleComp (splitSpec bound) After)

/-- The hidden values are only witnesses for the actual complete raw log.
Every query and window in this event belongs to that same good execution.
No probability statement is built into the definition. -/
noncomputable def Bad (answers : AdaptiveBlocks.Answers Fields) : Prop :=
  let table := PrefixCounting.flat bound pool first pub fits outside answers
  let before := RoutingPrefix.observe alpha beta table pre (state (LazyDoubleHash.empty (Outside32 bound) Middle))
  let actual := CoordinateWindowGame.patched
    (release enough pool first pub fits outside contexts values nonces selected words before.1.1) table
  let start := replay alpha before.2 (scanLabels enough pool first pub fits outside alpha contexts values nonces attempted before.1.1)
  let after := RoutingPrefix.observe alpha beta actual (post before.1.1) start
  ∃ hidden : Nonce → Fin 9 → Middle, ∃ run : AllModeSelector.Run bound After,
    run.alpha = alpha ∧ run.beta = beta ∧ run.flat = actual ∧
    run.result.1.2 = before.1.2 ++ full (annotations enough pool first pub fits outside alpha contexts values nonces attempted before.1.1 hidden) ++ after.1.2 ∧
    HiddenPrediction (fun query value => (List.ofFn value).IsInfix (inputBytes (by omega : 32 ≤ bound) query))
      (ErasedPostRead.visible before.1.2 ++
        promoted enough pool first pub fits outside alpha contexts values nonces attempted selected before.1.1 hidden ++
        ErasedPostRead.visible after.1.2)

theorem event (injective : ∀ before, Function.Injective (nonces before))
    (answers : AdaptiveBlocks.Answers Fields)
    (bad : Bad enough pool first pub fits outside alpha beta contexts values nonces attempted selected words pre post answers) :
    CoordinateBackground.Event alpha beta pre (state (LazyDoubleHash.empty (Outside32 bound) Middle))
      (scanLabels enough pool first pub fits outside alpha contexts values nonces attempted)
      (SourceCoordinateWindows.sourceInputs pool first pub fits outside alpha enough contexts values nonces attempted selected)
      (release enough pool first pub fits outside contexts values nonces selected words) post
      (CanonicalBackground.cache bound pool first pub fits outside) (inputBytes (by omega : 32 ≤ bound))
      (PrefixCounting.flat bound pool first pub fits outside answers) := by
  obtain ⟨hidden, run, alphaEq, _, factored, whole, prediction⟩ := bad
  subst alpha
  let table := PrefixCounting.flat bound pool first pub fits outside answers
  let before := RoutingPrefix.observe run.alpha beta table pre (state (LazyDoubleHash.empty (Outside32 bound) Middle))
  have bridge := ErasedCoordinateEvent.source_event enough pool first pub fits outside
    (contexts before.1.1) (values before.1.1) (nonces before.1.1) (injective before.1.1)
    (attempted before.1.1) (selected before.1.1) hidden run beta pre post
    (scanLabels enough pool first pub fits outside run.alpha contexts values nonces attempted)
    (SourceCoordinateWindows.sourceInputs pool first pub fits outside run.alpha enough contexts values nonces attempted selected)
    (release enough pool first pub fits outside contexts values nonces selected words)
    (CanonicalBackground.cache bound pool first pub fits outside) table
  dsimp only at bridge
  rw [CanonicalBackground.overwrite_outside] at bridge
  apply bridge factored whole
  · exact annotation_labels enough pool first pub fits outside run.alpha contexts values nonces attempted before.1.1 hidden
  · exact ReleasedScanInputs.kept_inputs enough pool first pub fits run.alpha outside
      (contexts before.1.1) (values before.1.1) (nonces before.1.1) (selected before.1.1) (attempted before.1.1) hidden
  · intro index _ gate
    exact CanonicalBackground.cache_canonical bound pool first pub fits outside _ gate
  · intro index _ rejected gate
    exact release_rejected enough pool first pub fits outside contexts values nonces selected words injective before.1.1 index rejected gate
  · exact prediction

/-- Actual same-run erasure exceptions are charged under the canonical
sampler. The finite source prefix contributes windows, not oracle calls. -/
theorem probability_bound (injective : ∀ before, Function.Injective (nonces before))
    (attemptLimit preQueries postQueries : Nat)
    (attemptBound : ∀ before, (attempted before).length ≤ attemptLimit)
    (preBound : IsTotalQueryBound pre preQueries)
    (postBound : ∀ before, IsTotalQueryBound (post before) postQueries) :
    Pr{let answers ← $ᵗ (AdaptiveBlocks.Answers Fields)}[
      Bad enough pool first pub fits outside alpha beta contexts values nonces attempted selected words pre post answers] ≤
      ((preQueries + postQueries : Nat) : ℝ≥0∞) *
        ((((20 * attemptLimit + (preQueries + postQueries)) * (bound + 1 - 32) : Nat) : ℝ≥0∞) / (2 : ℝ≥0∞)^256) := by
  refine (prEvent_mono _
    (Bad enough pool first pub fits outside alpha beta contexts values nonces attempted selected words pre post)
    (CoordinateBackground.Event alpha beta pre (state (LazyDoubleHash.empty (Outside32 bound) Middle))
      (scanLabels enough pool first pub fits outside alpha contexts values nonces attempted)
      (SourceCoordinateWindows.sourceInputs pool first pub fits outside alpha enough contexts values nonces attempted selected)
      (release enough pool first pub fits outside contexts values nonces selected words) post
      (CanonicalBackground.cache bound pool first pub fits outside) (inputBytes (by omega : 32 ≤ bound)) ∘
      PrefixCounting.flat bound pool first pub fits outside)
    (event enough pool first pub fits outside alpha beta contexts values nonces attempted selected words pre post injective)).trans ?_
  exact SourceCoordinateWindows.source_bound pool first pub fits outside alpha beta pre
    (state (LazyDoubleHash.empty (Outside32 bound) Middle))
    (scanLabels enough pool first pub fits outside alpha contexts values nonces attempted)
    (release enough pool first pub fits outside contexts values nonces selected words) post
    enough contexts values nonces attempted selected attemptLimit preQueries postQueries attemptBound preBound postBound

end PQSBImprove.Security.SourceErasureProbability
