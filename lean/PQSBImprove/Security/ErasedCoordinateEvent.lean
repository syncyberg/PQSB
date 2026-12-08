/- Assemble a deletion-induced prediction from one actual good execution
into the coordinate-window event. Owner provenance comes from the same
scan H1 receipt and exact raw-prefix replay; no new security predicate or
independence premise is introduced. -/
import PQSBImprove.Security.CoordinateReadReceipt
import PQSBImprove.Security.ReleasedScanInputs

namespace PQSBImprove.Security.ErasedCoordinateEvent
open OracleComp OracleSpec LazyDoubleHash PostRouting TypedHashChain Selection
open ByteDoubleHash CausalErasure CausalByteHistory Sighash Sighash.CanonicalFields

section Generic
variable {Outer Value Result : Type} [DecidableEq Outer] [DecidableEq Value]

theorem raw_state_step (alpha : Outer → Value) (cache : Cache Outer Value)
    (entry : Sigma (spec Outer Value))
    (first : ∀ outer, entry.1 = Sum.inl outer → entry.2 = alpha outer) :
    state (PrefixCache.update cache entry) = advance alpha (state cache) entry.1 := by
  rcases entry with ⟨query, value⟩
  cases query with
  | inl outer =>
    have same := first outer rfl
    dsimp only at same
    subst value
    cases known : cache.first outer with
    | none =>
      simp only [PrefixCache.update, known, advance, state, Option.isSome_none, Bool.false_eq_true, ite_false]
      exact state_first cache outer (alpha outer)
    | some value => simp only [PrefixCache.update, known, advance, state, Option.isSome_some, ite_true]
  | inr middle =>
    simp only [PrefixCache.update, advance]
    cases owned : cache.owner middle with
    | none => cases cache.second middle <;> rfl
    | some outer => cases known : cache.flat outer <;> simp only [known]; rfl

theorem raw_state_replay (alpha : Outer → Value) (cache : Cache Outer Value)
    (log : QueryLog (spec Outer Value))
    (first : ∀ entry ∈ log, ∀ outer, entry.1 = Sum.inl outer → entry.2 = alpha outer) :
    state (PrefixCache.replay cache log) = replay alpha (state cache) (log.map Sigma.fst) := by
  induction log generalizing cache with
  | nil => rfl
  | cons entry rest ih =>
    change state (PrefixCache.replay (PrefixCache.update cache entry) rest) =
      replay alpha (advance alpha (state cache) entry.1) (rest.map Sigma.fst)
    rw [ih (PrefixCache.update cache entry)
      (fun item member => first item (List.mem_cons_of_mem _ member))]
    rw [raw_state_step alpha cache entry (first entry List.mem_cons_self)]

theorem routing_replay (alpha : Outer → Value) (beta : Value → Value) (flat : Outer → Value)
    (client : OracleComp (spec Outer Value) Result) (routing : State Outer Value) :
    (RoutingPrefix.observe alpha beta flat client routing).2 =
      replay alpha routing ((RoutingPrefix.observe alpha beta flat client routing).1.2.map Sigma.fst) := by
  induction client using OracleComp.inductionOn generalizing routing with
  | pure result => rfl
  | query_bind query next ih =>
    rw [RoutingPrefix.observe_query]
    exact ih _ _

variable [SampleableType Value]

theorem steps_append (initial middle final : Cache Outer Value)
    (left right : QueryLog (spec Outer Value))
    (firstLog secondLog : QueryLog (LazyDoubleHashFlat.externalSpec Outer Value))
    (first : ExternalPrefix.Steps initial left firstLog middle)
    (second : ExternalPrefix.Steps middle right secondLog final) :
    ExternalPrefix.Steps initial (left ++ right) (firstLog ++ secondLog) final := by
  induction first with
  | nil cache => exact second
  | cons cache query value next head raw rest final step tail ih =>
    simpa only [List.cons_append, List.append_assoc] using
      ExternalPrefix.Steps.cons cache query value next head (raw ++ right) (rest ++ secondLog) _ step (ih second)

end Generic

variable {bound : Nat} {Result : Type}

/-- Any actual assigning receipt before a chosen post query determines the
owner at that same boundary. The arbitrary selector cut stored in Run is
recombined and cut again, retaining its exact full raw execution. -/
theorem run_owner_prefix (run : AllModeSelector.Run bound Result)
    (before after : QueryLog (splitSpec bound))
    (split : run.result.1.2 = before ++ after) (target : Outside32 bound)
    (assigned : (⟨Sum.inl target, run.alpha target⟩ : Sigma (splitSpec bound)) ∈ before) :
    (replay run.alpha (state (empty (Outside32 bound) Middle)) (before.map Sigma.fst)).owner
      (run.alpha target) = some target := by
  have whole := steps_append _ _ _ _ _ _ _ run.head run.tail
  rw [← run.sameRun, split] at whole
  obtain ⟨boundary, left, right, _, head, tail⟩ := ExternalPrefix.split_steps _ _ before after _ whole
  have owned := EarlyInnerOwners.owner_at_boundary boundary run.result.2 before after left right head tail
    run.good target (run.alpha target) assigned
  have first : ∀ entry ∈ before, ∀ outer, entry.1 = Sum.inl outer → entry.2 = run.alpha outer := by
    intro entry member outer query
    have stored := CausalAliases.actual_cached run.flat run.client run.result run.supported run.good entry
      (by rw [split]; exact List.mem_append_left _ member)
    have known : run.result.2.first outer = some entry.2 := by
      change run.result.2.raw (Sum.inl outer) = some entry.2
      rw [← query]
      exact stored
    exact (run.consistent.first outer entry.2 known).symm
  have replayed := PrefixCache.boundary_replay boundary before left head
  have states := raw_state_replay run.alpha (empty (Outside32 bound) Middle) before first
  rw [← states, ← replayed]
  exact owned

/-- The concrete source annotation exception implies the same adaptive
pre/post window event. Every alignment premise is an exact raw execution,
label or byte-list identity; the target and current owner are extracted
from that execution rather than supplied as an outcome implication. -/
theorem source_event {Before After Nonce : Type} [DecidableEq Nonce]
    (enough : 520 ≤ bound) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
    (context : Context) (values : Middle × Middle) (nonces : Nonce → SourceByteBounds.Nonce)
    (injective : Function.Injective nonces) (attempted : List Nonce) (released : Option Nonce)
    (hidden : Nonce → Fin 9 → Middle) (run : AllModeSelector.Run bound Result)
    (beta : Middle → Middle) (pre : OracleComp (splitSpec bound) Before)
    (post : Before → OracleComp (splitSpec bound) After)
    (scanLabels : Before → List (Outside32 bound ⊕ Middle)) (scanInputs : Before → List Bytes)
    (release : Before → Outside32 bound → Option Middle) (background : Outside32 bound → Option Middle)
    (table : Outside32 bound → Middle) :
    let initial := state (empty (Outside32 bound) Middle)
    let actual := CoordinateWindowGame.patched background table
    let before := RoutingPrefix.observe run.alpha beta actual pre initial
    let start := replay run.alpha before.2 (scanLabels before.1.1)
    let after := RoutingPrefix.observe run.alpha beta (CoordinateWindowGame.patched (release before.1.1) actual) (post before.1.1) start
    let original := attempted.flatMap (fun n => MinimalScanAnnotations.candidate enough pool first pub fits
      run.alpha outside context values (nonces n) (hidden n))
    let marked := attempted.flatMap (fun n => ReleasedScanAnnotations.reveal released n
      (MinimalScanAnnotations.candidate enough pool first pub fits run.alpha outside context values (nonces n) (hidden n)))
    run.flat = CoordinateWindowGame.patched (release before.1.1) actual →
    run.result.1.2 = before.1.2 ++ full original ++ after.1.2 →
    (full original).map Sigma.fst = scanLabels before.1.1 →
    (kept marked).map (fun entry => inputBytes (by omega : 32 ≤ bound) entry.1) = scanInputs before.1.1 →
    (∀ n ∈ attempted, ∀ gate : Fin 9, background (CanonicalBlocks.input bound pool first pub fits
      (SourceComponentLocality.label bound enough pool first pub fits outside context values (nonces n), gate)) = none) →
    (∀ n ∈ attempted, released ≠ some n → ∀ gate : Fin 9, release before.1.1 (CanonicalBlocks.input bound pool first pub fits
      (SourceComponentLocality.label bound enough pool first pub fits outside context values (nonces n), gate)) = none) →
    HiddenPrediction (fun query value => (List.ofFn value).IsInfix (inputBytes (by omega : 32 ≤ bound) query))
      (ErasedPostRead.visible before.1.2 ++ marked ++ ErasedPostRead.visible after.1.2) →
    CoordinateBackground.Event run.alpha beta pre initial scanLabels scanInputs release post background (inputBytes (by omega)) table := by
  dsimp only
  intro factored whole labelsEqual inputsEqual outsideFresh releasedFresh prediction
  let initial := state (empty (Outside32 bound) Middle)
  let actual := CoordinateWindowGame.patched background table
  let before := RoutingPrefix.observe run.alpha beta actual pre initial
  let start := replay run.alpha before.2 (scanLabels before.1.1)
  let after := RoutingPrefix.observe run.alpha beta (CoordinateWindowGame.patched (release before.1.1) actual) (post before.1.1) start
  let original := attempted.flatMap (fun n => MinimalScanAnnotations.candidate enough pool first pub fits
    run.alpha outside context values (nonces n) (hidden n))
  let marked := attempted.flatMap (fun n => ReleasedScanAnnotations.reveal released n
    (MinimalScanAnnotations.candidate enough pool first pub fits run.alpha outside context values (nonces n) (hidden n)))
  obtain ⟨index, member, notReleased, gate, value, earlier, later, postSplit, reply, fresh, prior, priorMem, embedded⟩ :=
    ReleasedScanAnnotations.hidden_read enough pool first pub fits run.alpha outside context values nonces injective
      attempted released hidden run before.1.2 after.1.2 whole _ prediction
  let target := CanonicalBlocks.input bound pool first pub fits
    (SourceComponentLocality.label bound enough pool first pub fits outside context values (nonces index), gate)
  have backgroundNone : background target = none := outsideFresh index member gate
  have releaseNone : release before.1.1 target = none := releasedFresh index member notReleased gate
  have targetReply : value = actual target := by
    rw [factored] at reply
    change CoordinateWindowGame.patched (release before.1.1) actual target = value at reply
    rw [CoordinateWindowGame.patched, releaseNone, Option.getD_none] at reply
    exact reply.symm
  have assigned : (⟨Sum.inl target, run.alpha target⟩ : Sigma (splitSpec bound)) ∈ before.1.2 ++ full original ++ earlier := by
    apply List.mem_append_left
    apply List.mem_append_right
    apply List.mem_map.mpr
    refine ⟨(true, ⟨Sum.inl target, run.alpha target⟩), List.mem_flatMap.mpr ⟨index, member, ?_⟩, rfl⟩
    exact ScanAddressSeparation.canonical_receipt enough pool first pub fits run.alpha outside context values (nonces index) (hidden index) gate
  have splitFull : run.result.1.2 = (before.1.2 ++ full original ++ earlier) ++ ⟨Sum.inr (run.alpha target), value⟩ :: later := by
    change run.result.1.2 = (before.1.2 ++ full original ++ earlier) ++ _
    change run.result.1.2 = before.1.2 ++ full original ++ after.1.2 at whole
    change after.1.2 = earlier ++ ⟨Sum.inr (run.alpha target), value⟩ :: later at postSplit
    rw [whole, postSplit]
    simp only [List.append_assoc]
  have owned := run_owner_prefix run (before.1.2 ++ full original ++ earlier) _ splitFull target assigned
  have preState : before.2 = replay run.alpha initial (before.1.2.map Sigma.fst) :=
    routing_replay run.alpha beta actual pre initial
  have owner : (replay run.alpha start (earlier.map Sigma.fst)).owner (run.alpha target) = some target := by
    change (replay run.alpha (replay run.alpha before.2 (scanLabels before.1.1)) (earlier.map Sigma.fst)).owner _ = _
    rw [preState, ← labelsEqual, ← replay_append, ← replay_append]
    simpa only [List.map_append, List.append_assoc] using owned
  have absent : ∀ entry ∈ before.1.2 ++ earlier, entry.1 ≠ Sum.inr (run.alpha target) := by
    intro entry present
    apply fresh entry
    rcases List.mem_append.mp present with old | new
    · exact List.mem_append_left _ (List.mem_append_left _ old)
    · exact List.mem_append_right _ new
  have window : ∃ input ∈ before.1.2.map (fun entry => inputBytes (by omega : 32 ≤ bound) entry.1) ++ scanInputs before.1.1 ++
      (earlier.map Sigma.fst ++ [Sum.inr (run.alpha target)]).map (inputBytes (by omega : 32 ≤ bound)),
      (List.ofFn value).IsInfix input := by
    refine ⟨inputBytes (by omega) prior.1, ?_, embedded⟩
    have mapped := (List.mem_map (f := fun entry : Sigma (splitSpec bound) => inputBytes (by omega : 32 ≤ bound) entry.1)).mpr
      ⟨prior, priorMem, rfl⟩
    simpa only [List.map_append, List.map_cons, List.map_nil, List.map_map, Function.comp_def, inputsEqual,
      List.append_assoc] using mapped
  apply CoordinateReadReceipt.event_of_receipt run.alpha beta pre initial scanLabels scanInputs release post background
    (inputBytes (by omega : 32 ≤ bound)) table _ target value earlier later backgroundNone releaseNone postSplit absent owner targetReply window
  intro middle outer owned
  change none = some outer at owned
  cases owned

end PQSBImprove.Security.ErasedCoordinateEvent
