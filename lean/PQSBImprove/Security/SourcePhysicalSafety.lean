/- Transfer causal safety of the original complete physical scan to its
visible history. Rejected H2 replies are proof witnesses only. The carried
exception consists of an actual post reply and an earlier visible input
window, so it is an event on the released pre/post view. -/
import PQSBImprove.Security.SourceVisibleCollision
import PQSBImprove.Security.SourceExecution
import PQSBImprove.Security.CausalBadBound
import PQSBImprove.Security.SourceTypedHistory

namespace PQSBImprove.Security.SourcePhysicalSafety
open OracleComp OracleSpec Selection Segwit Sighash CanonicalFields TypedHashChain
open ByteDoubleHash LazyDoubleHash PostRouting CausalByteHistory CausalErasure

variable {bound : Nat} {Before Result Nonce : Type} [DecidableEq Nonce]
    (enough : 520 ≤ bound) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
    (context : Context) (values : Middle × Middle) (nonces : Nonce → SourceByteBounds.Nonce)
    (attempted : List Nonce) (selected : Option Nonce) (words : FixedQueries.AllWords)

/-- This implication needs the actual chronological run but no hidden
response in its conclusion. It does not use a no-prediction sublist rule. -/
theorem hidden_visible (injective : Function.Injective nonces)
    (run : AllModeSelector.Run bound Result)
    (before : (Before × QueryLog (splitSpec bound)) × State (Outside32 bound) Middle)
    (postLog : QueryLog (splitSpec bound)) (hidden : Nonce → Fin 9 → Middle)
    (beforeState : before.2 = replay run.alpha (state (empty _ _)) (before.1.2.map Sigma.fst))
    (whole : run.result.1.2 = before.1.2 ++ full (attempted.flatMap (fun index =>
      MinimalScanAnnotations.candidate enough pool first pub fits run.alpha outside context values
        (nonces index) (hidden index))) ++ postLog)
    (prediction : HiddenPrediction (fun query value => (List.ofFn value).IsInfix (inputBytes (by omega : 32 ≤ bound) query))
      (ErasedPostRead.visible before.1.2 ++ attempted.flatMap (fun index => ReleasedScanAnnotations.reveal selected index
        (MinimalScanAnnotations.candidate enough pool first pub fits run.alpha outside context values
          (nonces index) (hidden index))) ++ ErasedPostRead.visible postLog)) :
    ObservableCoordinateEvent.sourceEvent enough pool first pub fits outside run.alpha
      (fun _ : Before => context) (fun _ => values) (fun _ => nonces) (fun _ => attempted)
      (fun _ => selected) (fun _ => words) before postLog := by
  let original := attempted.flatMap (fun index => MinimalScanAnnotations.candidate enough pool first pub fits
    run.alpha outside context values (nonces index) (hidden index))
  let marked := attempted.flatMap (fun index => ReleasedScanAnnotations.reveal selected index
    (MinimalScanAnnotations.candidate enough pool first pub fits run.alpha outside context values (nonces index) (hidden index)))
  obtain ⟨index, member, notReleased, gate, value, earlier, later, postSplit, _, fresh, prior, priorMem, embedded⟩ :=
    ReleasedScanAnnotations.hidden_read enough pool first pub fits run.alpha outside context values nonces injective
      attempted selected hidden run before.1.2 postLog whole _ prediction
  let target := CanonicalBlocks.input bound pool first pub fits
    (SourceComponentLocality.label bound enough pool first pub fits outside context values (nonces index), gate)
  let labels := attempted.flatMap (fun index => SourceScanOrder.candidateLabels enough pool first pub fits
    run.alpha outside context values (nonces index))
  let initial := state (empty (Outside32 bound) Middle)
  let start := replay run.alpha before.2 labels
  have assigned : (⟨Sum.inl target, run.alpha target⟩ : Sigma (splitSpec bound)) ∈ before.1.2 ++ full original ++ earlier := by
    apply List.mem_append_left
    apply List.mem_append_right
    exact List.mem_map.mpr ⟨(true, _), List.mem_flatMap.mpr ⟨index, member,
      ScanAddressSeparation.canonical_receipt enough pool first pub fits run.alpha outside context values (nonces index) (hidden index) gate⟩, rfl⟩
  have splitFull : run.result.1.2 = (before.1.2 ++ full original ++ earlier) ++
      ⟨Sum.inr (run.alpha target), value⟩ :: later := by
    rw [whole, postSplit]
    simp only [List.append_assoc]
    rfl
  have owned := ErasedCoordinateEvent.run_owner_prefix run _ _ splitFull target assigned
  have labelsEq : (full original).map Sigma.fst = labels := by
    exact SourceErasureProbability.annotation_labels enough pool first pub fits outside run.alpha
      (fun _ : Before => context) (fun _ => values) (fun _ => nonces) (fun _ => attempted) before.1.1 hidden
  have owner : (replay run.alpha start (earlier.map Sigma.fst)).owner (run.alpha target) = some target := by
    dsimp only [start]
    rw [beforeState, ← labelsEq, ← replay_append, ← replay_append]
    simpa only [List.map_append, List.append_assoc] using owned
  have absent : ∀ entry ∈ before.1.2 ++ earlier, entry.1 ≠ Sum.inr (run.alpha target) := by
    intro entry present
    apply fresh entry
    rcases List.mem_append.mp present with old | current
    · exact List.mem_append_left _ (List.mem_append_left _ old)
    · exact List.mem_append_right _ current
  have initialCompatible : RoutingCoordinatePrefix.OwnerCompatible run.alpha initial := by
    intro middle outer owned
    cases owned
  have startCompatible : RoutingCoordinatePrefix.OwnerCompatible run.alpha start := by
    dsimp only [start]
    rw [beforeState]
    exact CoordinateReadReceipt.compatible_replay run.alpha _
      (CoordinateReadReceipt.compatible_replay run.alpha initial initialCompatible _) _
  have preFree := RoutingCoordinatePrefix.absent_accessed target run.alpha initial initialCompatible before.1.2
    (fun entry present => absent entry (List.mem_append_left _ present))
  have postFree := RoutingCoordinatePrefix.absent_accessed target run.alpha start startCompatible earlier
    (fun entry present => absent entry (List.mem_append_right _ present))
  have selectedRead : RoutingCoordinatePrefix.reads target (replay run.alpha start (earlier.map Sigma.fst))
      (Sum.inr (run.alpha target)) = true := by simp only [RoutingCoordinatePrefix.reads, owner, decide_true]
  have inputsEq := ReleasedScanInputs.kept_inputs enough pool first pub fits run.alpha outside context values nonces selected attempted hidden
  have window : ∃ input ∈ before.1.2.map (fun entry => inputBytes (by omega : 32 ≤ bound) entry.1) ++
      ReleasedScanInputs.inputs enough pool first pub fits run.alpha outside context values nonces selected attempted ++
      (earlier.map Sigma.fst ++ [Sum.inr (run.alpha target)]).map (inputBytes (by omega : 32 ≤ bound)),
      (List.ofFn value).IsInfix input := by
    refine ⟨inputBytes (by omega) prior.1, ?_, embedded⟩
    have mapped := (List.mem_map (f := fun entry : Sigma (splitSpec bound) => inputBytes (by omega : 32 ≤ bound) entry.1)).mpr ⟨prior, priorMem, rfl⟩
    simpa only [List.map_append, List.map_cons, List.map_nil, List.map_map, Function.comp_def,
      inputsEq, List.append_assoc] using mapped
  refine ⟨target, CanonicalBackground.cache_canonical bound pool first pub fits outside _ gate, preFree, ?_,
    earlier, Sum.inr (run.alpha target), value, later, postSplit, postFree, selectedRead, ?_⟩
  · exact SourceErasureProbability.release_rejected enough pool first pub fits outside
      (fun _ : Before => context) (fun _ => values) (fun _ => nonces) (fun _ => selected) (fun _ => words)
      (fun _ => injective) before.1.1 index notReleased gate
  · exact window

/-- The same complete run supplies the annotations, while the conclusion
contains only its retained receipts and the visible coordinate exception. -/
theorem annotated_safety (injective : Function.Injective nonces)
    (run : AllModeSelector.Run bound Result)
    (before : (Before × QueryLog (splitSpec bound)) × State (Outside32 bound) Middle)
    (postLog : QueryLog (splitSpec bound)) (hidden : Nonce → Fin 9 → Middle)
    (beforeState : before.2 = replay run.alpha (state (empty _ _)) (before.1.2.map Sigma.fst))
    (whole : run.result.1.2 = before.1.2 ++ full (attempted.flatMap (fun index =>
      MinimalScanAnnotations.candidate enough pool first pub fits run.alpha outside context values
        (nonces index) (hidden index))) ++ postLog)
    (released : ∀ index ∈ attempted, selected = some index →
      hidden index = fun gate => CanonicalBlocks.responseEquiv.symm (words gate))
    (safe : ¬ CausalBadBound.Bad (unlabel (by omega : 32 ≤ bound) run.result.1.2)) :
    let visible := before.1.2 ++ SourceRetainedHistory.visibleScan enough pool first pub fits run.alpha outside
      context values nonces attempted selected words ++ postLog
    ¬ ObservedCompletion.RawCollision (unlabel (by omega : 32 ≤ bound) visible) ∧
      (¬ PastInputPrediction.Prediction bytes (unlabel (by omega : 32 ≤ bound) visible) ∨
        ObservableCoordinateEvent.sourceEvent enough pool first pub fits outside run.alpha
          (fun _ : Before => context) (fun _ => values) (fun _ => nonces) (fun _ => attempted)
          (fun _ => selected) (fun _ => words) before postLog) := by
  let marked := attempted.flatMap (fun index => ReleasedScanAnnotations.reveal selected index
    (MinimalScanAnnotations.candidate enough pool first pub fits run.alpha outside context values (nonces index) (hidden index)))
  let entries := ErasedPostRead.visible before.1.2 ++ marked ++ ErasedPostRead.visible postLog
  have original : full entries = run.result.1.2 := by
    rw [whole]
    simp only [entries, full, List.map_append, ErasedPostRead.visible, List.map_map, Function.comp_def]
    simp only [show (fun entry : Sigma (splitSpec bound) => entry) = id from rfl, List.map_id]
    apply congrArg (fun log => before.1.2 ++ log ++ postLog)
    exact ReleasedScanAnnotations.full_revealed selected attempted _
  have visible : kept entries = before.1.2 ++ SourceRetainedHistory.visibleScan enough pool first pub fits run.alpha outside
      context values nonces attempted selected words ++ postLog := by
    simp only [entries, kept_append, ErasedPostRead.kept_visible]
    rw [SourceRetainedHistory.visible_kept enough pool first pub fits run.alpha outside context values nonces attempted selected words hidden released]
  have included : kept entries ⊆ run.result.1.2 := by
    rw [← original]
    exact SourceVisibleCollision.kept_subset entries
  dsimp only
  constructor
  · intro collision
    rw [← visible] at collision
    exact safe (Or.inr (SourceVisibleCollision.raw_collision_mono
      (SourceVisibleCollision.unlabel_subset (by omega) included) collision))
  · by_cases noPrediction : ¬ PastInputPrediction.Prediction bytes (unlabel (by omega : 32 ≤ bound) (kept entries))
    · exact Or.inl (by rw [← visible]; exact noPrediction)
    · right
      have cached : ∀ entry ∈ full entries, run.result.2.raw entry.1 = some entry.2 := by
        rw [original]
        exact CausalAliases.actual_cached run.flat run.client run.result run.supported run.good
      rcases SourceRetainedHistory.raw_prediction_or_hidden (by omega : 32 ≤ bound) entries run.result.2 cached
        (Classical.not_not.mp noPrediction) with originalPrediction | erased
      · apply False.elim
        apply safe
        apply Or.inl
        rw [← original]
        exact originalPrediction
      · exact hidden_visible enough pool first pub fits outside context values nonces attempted selected words injective
          run before postLog hidden beforeState whole erased

section Physical
variable {count : Nat} {Payload After X V K P N S : Type} {componentsCount : Nat}

def positions : SourceExecution.Release count Payload → List (Fin count)
  | none => List.ofFn id
  | some (index, _, _) => (List.ofFn id).take (index.val + 1)

def chosen (released : SourceExecution.Release count Payload) : Option (Fin count) := released.map Prod.fst

def releasedWords : SourceExecution.Release count Payload → FixedQueries.AllWords
  | none => fun _ => 0
  | some (_, _, words) => words

theorem consumed_positions (attempts : Fin count → List (Outside32 bound ⊕ Middle))
    (released : SourceExecution.Release count Payload) :
    SourcePostRouting.consumed attempts released = (positions released).flatMap attempts := by
  cases released <;> simp only [SourcePostRouting.consumed, positions, List.flatMap, List.map_take,
    List.map_ofFn, Function.comp_def, id_eq]

theorem outcome_words (construction : Introspection.Script.Construction X V K P N S componentsCount
    FixedQueries.AllWords Payload) (oracle : X → V) (key : K)
    (indices : Fin count → Fields) (answers : AdaptiveBlocks.Answers Fields) (index : Fin count)
    (selected : chosen (SigningPostGame.outcome construction oracle key indices answers) = some index) :
    answers (indices index) = releasedWords (SigningPostGame.outcome construction oracle key indices answers) := by
  cases returned : SigningPostGame.outcome construction oracle key indices answers with
  | none => simp only [returned, chosen, Option.map_none, reduceCtorEq] at selected
  | some result =>
    rcases result with ⟨actual, payload, words⟩
    have same : actual = index := by simpa only [returned, chosen, Option.map_some, Option.some.injEq] using selected
    subst actual
    exact ((FirstSuccessResidual.rounds_eq_some_iff construction oracle key (fun index => index)
      Function.injective_id (fun index => answers (indices index)) index words payload).mp returned).1

def beforeRecord (enough : 32 ≤ bound)
    (view : SourceExecution.View bound count Before After Payload) :
    (SourceExecution.Prior bound Before × QueryLog (splitSpec bound)) × State (Outside32 bound) Middle :=
  ((view.1.1, SourceTypedHistory.typedRawLog enough view.1.1.2), state view.1.2)

/-- This predicate has no full canonical table or rejected-word input. -/
noncomputable def SafeView (alpha : Outside32 bound → Middle) (contexts : Before → Context)
    (nonces : Fin count → SourceByteBounds.Nonce)
    (view : SourceExecution.View bound count Before After Payload) : Prop :=
  let before := beforeRecord (by omega : 32 ≤ bound) view
  let context := contexts before.1.1.1.1
  let values := before.1.1.1.2
  let visible := before.1.2 ++ SourceRetainedHistory.visibleScan enough pool first pub fits alpha outside context values
    nonces (positions view.2.1) (chosen view.2.1) (releasedWords view.2.1) ++ view.2.2.1.2
  ¬ ObservedCompletion.RawCollision (unlabel (by omega : 32 ≤ bound) visible) ∧
    (¬ PastInputPrediction.Prediction bytes (unlabel (by omega : 32 ≤ bound) visible) ∨
      ObservableCoordinateEvent.sourceEvent enough pool first pub fits outside alpha
        (fun _ : SourceExecution.Prior bound Before => context) (fun _ => values) (fun _ => nonces)
        (fun _ => positions view.2.1) (fun _ => chosen view.2.1) (fun _ => releasedWords view.2.1)
        before view.2.2.1.2)

theorem physical_safety
    (contexts : Before → Context)
    (components : ∀ before, FullChallengeProgram.ComponentFits bound (contexts before))
    (pre : OracleComp (SharedBaseQueries.RawSpec bound) Before)
    (accept : FixedQueries.AllWords → Option Payload) (nonces : Fin count → SourceByteBounds.Nonce)
    (injective : Function.Injective nonces)
    (post : SourceExecution.Prior bound Before → SourceExecution.Release count Payload →
      OracleComp (SharedBaseQueries.RawSpec bound) After)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (terminal : Input bound → Terminal)
    (answers : AdaptiveBlocks.Answers Fields)
    (construction : Introspection.Script.Construction UpstreamInput Item K P N S componentsCount FixedQueries.AllWords Payload)
    (oracle : UpstreamTable) (key : K) (search : accept = construction.search oracle key)
    (good : (PrefixCounting.observation alpha beta (PrefixCounting.flat bound pool first pub fits outside answers)
      (SourceExecution.compileTyped enough terminal
        (SourceExecution.client enough pool first pub fits contexts components pre accept nonces post)) (empty _ _)).2.failed = false)
    (safe : ¬ CausalBadBound.Bad (unlabel (by omega : 32 ≤ bound)
      (PrefixCounting.observation alpha beta (PrefixCounting.flat bound pool first pub fits outside answers)
        (SourceExecution.compileTyped enough terminal
          (SourceExecution.client enough pool first pub fits contexts components pre accept nonces post)) (empty _ _)).1.2)) :
    SafeView enough pool first pub fits outside alpha contexts nonces
      (SourceExecution.physicalView enough pool first pub fits contexts components pre accept nonces post
        alpha beta outside terminal answers) := by
  let flat := PrefixCounting.flat bound pool first pub fits outside answers
  let client := SourceExecution.compileTyped enough terminal
    (SourceExecution.client enough pool first pub fits contexts components pre accept nonces post)
  let run := SourceExecution.fullRun alpha beta flat client good
  let before := SourceExecution.beforePhase enough pool first pub fits contexts components pre alpha beta outside terminal answers
  let scanned := SourceExecution.scanPhase enough pool first pub fits contexts components pre accept nonces alpha beta outside terminal answers
  let after := SourceExecution.postPhase enough pool first pub fits contexts components pre accept nonces post alpha beta outside terminal answers
  let record := ((before.1.1, before.1.2), state before.2)
  let hidden := fun index => FactoredScanAnnotations.hidden enough pool first pub fits outside
    (contexts before.1.1.1.1) before.1.1.1.2 (nonces index) run
  have phases := SourceExecution.client_phases enough pool first pub fits contexts components pre accept nonces post
    alpha beta outside terminal answers
  have whole : run.result.1.2 = before.1.2 ++ scanned.1.2 ++ after.1.2 :=
    congrArg (fun result => result.1.2) phases
  have refinement := SourceExecution.scan_refinement enough pool first pub fits contexts components pre accept nonces post
    alpha beta outside terminal answers construction oracle key search good
  have included : scanned.1.2 ⊆ run.result.1.2 := by
    rw [whole]
    exact fun entry member => List.mem_append_left _ (List.mem_append_right _ member)
  have labels : scanned.1.2.map Sigma.fst = (positions scanned.1.1).flatMap (fun index =>
      SourceScanOrder.candidateLabels enough pool first pub fits run.alpha outside (contexts before.1.1.1.1)
        before.1.1.1.2 (nonces index)) := refinement.2.trans (consumed_positions _ _)
  have annotated := FactoredScanAnnotations.scan enough pool first pub fits outside
    (contexts before.1.1.1.1) before.1.1.1.2 run answers rfl nonces (positions scanned.1.1)
    scanned.1.2 included labels
  have stateEq : record.2 = replay run.alpha (state (empty _ _)) (record.1.2.map Sigma.fst) :=
    PostRouting.replay_observation alpha beta flat
      (SourceExecution.compileTyped enough terminal (SourceSigningPrephase.enrich enough contexts components pre).withQueryLog) (empty _ _)
  have released : ∀ index ∈ positions scanned.1.1, chosen scanned.1.1 = some index →
      hidden index = fun gate => CanonicalBlocks.responseEquiv.symm (releasedWords scanned.1.1 gate) := by
    intro index _ selected
    have wordEq := outcome_words construction oracle key
      (fun index => SourceComponentLocality.label bound enough pool first pub fits outside
        (contexts before.1.1.1.1) before.1.1.1.2 (nonces index)) answers index
      (by rw [← refinement.1]; exact selected)
    rw [← refinement.1] at wordEq
    funext gate
    change flat _ = _
    dsimp only [flat]
    rw [PrefixCounting.flat_at, wordEq]
  have transferred := annotated_safety enough pool first pub fits outside (contexts before.1.1.1.1) before.1.1.1.2
    nonces (positions scanned.1.1) (chosen scanned.1.1) (releasedWords scanned.1.1) injective
    run record after.1.2 hidden stateEq (whole.trans (by rw [annotated])) released safe
  unfold SafeView beforeRecord
  dsimp only [SourceExecution.physicalView]
  rw [← SourceTypedHistory.before_phase enough pool first pub fits contexts components pre alpha beta outside terminal answers]
  exact transferred

end Physical
end PQSBImprove.Security.SourcePhysicalSafety
