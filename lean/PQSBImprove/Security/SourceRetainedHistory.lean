/- Identify the retained visible history with the actual promoted source
annotations. The equalities are chronological and preserve repeats. Any
prediction comparison across deletion must use the explicit hidden-copy
exception; this module does not assume its monotonicity or move an event
involving unobserved rejected replies through source simulation. -/
import PQSBImprove.Security.RetainedCountedSpend
import PQSBImprove.Security.SourceErasureExecution

namespace PQSBImprove.Security.SourceRetainedHistory
open OracleComp OracleSpec LazyDoubleHash PostRouting CausalErasure

section Generic
variable {Outer Middle Result : Type} [DecidableEq Outer] [DecidableEq Middle]

def marks (entries : List (Bool × Sigma (spec Outer Middle))) : List (Bool × (Outer ⊕ Middle)) :=
  entries.map (fun entry => (entry.1, entry.2.1))

omit [DecidableEq Outer] [DecidableEq Middle] in
theorem mark_labels (entries : List (Bool × Sigma (spec Outer Middle))) :
    (marks entries).map Prod.snd = (full entries).map Sigma.fst := by
  simp only [marks, full, List.map_map, Function.comp_def]

/-- Actual full-scan replies determine the marked history exactly. No
source-function agreement at a query absent from the full scan is needed. -/
theorem observed (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (post : OracleComp (spec Outer Middle) Result)
    (entries : List (Bool × Sigma (spec Outer Middle))) (routing : State Outer Middle)
    (recorded : (RoutingPrefix.observe alpha beta flat
      (RoutingPrefix.scan ((full entries).map Sigma.fst)) routing).1.2 = full entries) :
    let later := RoutingPrefix.observe alpha beta flat post (replay alpha routing ((full entries).map Sigma.fst))
    RetainedScanPrefix.observe alpha beta flat post (marks entries) routing =
      ((later.1.1, kept entries ++ later.1.2), later.2) := by
  induction entries generalizing routing with
  | nil => rfl
  | cons entry rest ih =>
    rcases entry with ⟨keep, query, value⟩
    simp only [full, List.map_cons, RoutingPrefix.scan, RoutingPrefix.observe_query] at recorded
    have equal := List.cons.inj recorded
    have responseEq := congrArg (fun entry : Sigma (spec Outer Middle) => entry.2) equal.1
    change response alpha beta flat routing query = value at responseEq
    have tail := ih (advance alpha routing query) equal.2
    simp only [marks, full, List.map_cons] at tail ⊢
    rw [RetainedScanPrefix.observe, tail]
    cases keep <;> simp only [kept, Bool.false_eq_true, ite_false, ite_true,
      List.cons_append, replay, List.foldl_cons, responseEq]

end Generic

section Source
open Selection Segwit Sighash Sighash.CanonicalFields TypedHashChain ByteDoubleHash
variable {bound : Nat} {Nonce : Type} [DecidableEq Nonce]
    (enough : 520 ≤ bound) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound) (alpha : Outside32 bound → Middle)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
    (context : Context) (values : Middle × Middle)

omit [DecidableEq Nonce] in
theorem candidate_marks (nonce : SourceByteBounds.Nonce) (left right : Fin 9 → Middle) :
    marks (MinimalScanAnnotations.candidate enough pool first pub fits alpha outside context values nonce left) =
      marks (MinimalScanAnnotations.candidate enough pool first pub fits alpha outside context values nonce right) := by
  simp only [marks, MinimalScanAnnotations.candidate, List.map_append, List.map_cons,
    List.map_nil, List.map_flatten, List.map_ofFn, Function.comp_def]

theorem reveal_marks {Outer Value : Type} (released : Option Nonce) (index : Nonce)
    (entries : List (Bool × Sigma (spec Outer Value))) :
    marks (ReleasedScanAnnotations.reveal released index entries) =
      if released = some index then ErasedPostRead.visible ((marks entries).map Prod.snd) else marks entries := by
  unfold ReleasedScanAnnotations.reveal
  split
  · simp only [marks, ErasedPostRead.visible, full, List.map_map, Function.comp_def]
  · rfl

noncomputable def sourceMarks (nonces : Nonce → SourceByteBounds.Nonce) (attempted : List Nonce)
    (released : Option Nonce) : List (Bool × (Outside32 bound ⊕ Middle)) :=
  marks (attempted.flatMap fun index => ReleasedScanAnnotations.reveal released index
    (MinimalScanAnnotations.candidate enough pool first pub fits alpha outside context values (nonces index) (fun _ => Sighash.zeroHash)))

theorem source_marks (nonces : Nonce → SourceByteBounds.Nonce) (attempted : List Nonce)
    (released : Option Nonce) (hidden : Nonce → Fin 9 → Middle) :
    sourceMarks enough pool first pub fits alpha outside context values nonces attempted released =
      marks (attempted.flatMap fun index => ReleasedScanAnnotations.reveal released index
        (MinimalScanAnnotations.candidate enough pool first pub fits alpha outside context values (nonces index) (hidden index))) := by
  unfold sourceMarks
  simp only [marks, List.map_flatMap]
  apply List.flatMap_congr
  intro index member
  change marks _ = marks _
  rw [reveal_marks, reveal_marks, candidate_marks enough pool first pub fits alpha outside context values (nonces index) (fun _ => Sighash.zeroHash) (hidden index)]

theorem source_labels (nonces : Nonce → SourceByteBounds.Nonce) (attempted : List Nonce)
    (released : Option Nonce) :
    (sourceMarks enough pool first pub fits alpha outside context values nonces attempted released).map Prod.snd =
      attempted.flatMap (fun index => SourceScanOrder.candidateLabels enough pool first pub fits alpha outside context values (nonces index)) := by
  rw [sourceMarks, mark_labels, ReleasedScanAnnotations.full_revealed, MinimalScanAnnotations.full_flatMap, List.map_flatMap]
  exact List.flatMap_congr (fun index _ => MinimalScanAnnotations.candidate_labels enough pool first pub fits alpha outside context values (nonces index) _)

theorem source_keeps (nonces : Nonce → SourceByteBounds.Nonce) (attempted : List Nonce)
    (released : Option Nonce) :
    RetainedScanPrefix.KeepsOuter (sourceMarks enough pool first pub fits alpha outside context values nonces attempted released) := by
  simp only [sourceMarks, marks, List.map_flatMap]
  apply RetainedScanPrefix.flatMap_keeps_outer
  intro index member
  apply RetainedScanPrefix.reveal_keeps_outer
  exact RetainedScanPrefix.candidate_keeps_outer enough pool first pub fits alpha outside context values (nonces index) _

/-- The actual twenty-receipt scan supplies all annotations; the result
retains eleven receipts for rejected attempts and all twenty for release.
Hidden replies occur only in the proof annotation and are removed exactly. -/
theorem source_observed {Result : Type} (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (post : OracleComp (splitSpec bound) Result) (routing : State (Outside32 bound) Middle)
    (nonces : Nonce → SourceByteBounds.Nonce) (attempted : List Nonce) (released : Option Nonce)
    (hidden : Nonce → Fin 9 → Middle)
    (recorded : (RoutingPrefix.observe alpha beta flat (RoutingPrefix.scan
      (attempted.flatMap fun index => SourceScanOrder.candidateLabels enough pool first pub fits alpha outside context values (nonces index))) routing).1.2 =
      full (attempted.flatMap fun index => MinimalScanAnnotations.candidate enough pool first pub fits alpha outside context values (nonces index) (hidden index))) :
    let labels := attempted.flatMap fun index => SourceScanOrder.candidateLabels enough pool first pub fits alpha outside context values (nonces index)
    let later := RoutingPrefix.observe alpha beta flat post (replay alpha routing labels)
    RetainedScanPrefix.observe alpha beta flat post
      (sourceMarks enough pool first pub fits alpha outside context values nonces attempted released) routing =
      ((later.1.1, kept (attempted.flatMap fun index => ReleasedScanAnnotations.reveal released index
        (MinimalScanAnnotations.candidate enough pool first pub fits alpha outside context values (nonces index) (hidden index))) ++ later.1.2), later.2) := by
  let entries := attempted.flatMap fun index => ReleasedScanAnnotations.reveal released index
    (MinimalScanAnnotations.candidate enough pool first pub fits alpha outside context values (nonces index) (hidden index))
  have labelsEq : (full entries).map Sigma.fst = attempted.flatMap (fun index =>
      SourceScanOrder.candidateLabels enough pool first pub fits alpha outside context values (nonces index)) := by
    rw [← mark_labels, ← source_marks]
    exact source_labels enough pool first pub fits alpha outside context values nonces attempted released
  have actual : (RoutingPrefix.observe alpha beta flat (RoutingPrefix.scan ((full entries).map Sigma.fst)) routing).1.2 = full entries := by
    rw [labelsEq, recorded]
    exact (ReleasedScanAnnotations.full_revealed released attempted _).symm
  have result := observed alpha beta flat post entries routing actual
  rw [labelsEq, ← source_marks] at result
  exact result

/-- The annotation premise of source_observed is discharged by actual
same-run cache receipts, retaining arbitrary nonce-list repetitions. -/
theorem from_run {Result PostResult : Type} (run : AllModeSelector.Run bound Result)
    (sameAlpha : run.alpha = alpha) (answers : AdaptiveBlocks.Answers Fields)
    (factored : run.flat = PrefixCounting.flat bound pool first pub fits outside answers)
    (post : OracleComp (splitSpec bound) PostResult) (routing : State (Outside32 bound) Middle)
    (nonces : Nonce → SourceByteBounds.Nonce) (attempted : List Nonce) (released : Option Nonce)
    (included : (RoutingPrefix.observe alpha run.beta run.flat (RoutingPrefix.scan
      (attempted.flatMap fun index => SourceScanOrder.candidateLabels enough pool first pub fits alpha outside context values (nonces index))) routing).1.2 ⊆ run.result.1.2) :
    let labels := attempted.flatMap fun index => SourceScanOrder.candidateLabels enough pool first pub fits alpha outside context values (nonces index)
    let later := RoutingPrefix.observe alpha run.beta run.flat post (replay alpha routing labels)
    let hidden := fun index => FactoredScanAnnotations.hidden enough pool first pub fits outside context values (nonces index) run
    RetainedScanPrefix.observe alpha run.beta run.flat post
      (sourceMarks enough pool first pub fits alpha outside context values nonces attempted released) routing =
      ((later.1.1, kept (attempted.flatMap fun index => ReleasedScanAnnotations.reveal released index
        (MinimalScanAnnotations.candidate enough pool first pub fits alpha outside context values (nonces index) (hidden index))) ++ later.1.2), later.2) := by
  subst alpha
  apply source_observed
  apply FactoredScanAnnotations.scan enough pool first pub fits outside context values run answers factored nonces attempted _ included
  exact RoutingPrefix.scan_labels _ _ _ _ _


/-- The observable scan history uses only fixed alpha/outside data and the
released word block. Rejected second-layer replies are absent by definition. -/
noncomputable def visibleScan (nonces : Nonce → SourceByteBounds.Nonce) (attempted : List Nonce)
    (released : Option Nonce) (words : FixedQueries.AllWords) : QueryLog (splitSpec bound) :=
  kept (attempted.flatMap fun index => ReleasedScanAnnotations.reveal released index
    (MinimalScanAnnotations.candidate enough pool first pub fits alpha outside context values (nonces index)
      (fun gate => CanonicalBlocks.responseEquiv.symm (words gate))))

theorem visible_kept (nonces : Nonce → SourceByteBounds.Nonce) (attempted : List Nonce)
    (released : Option Nonce) (words : FixedQueries.AllWords) (hidden : Nonce → Fin 9 → Middle)
    (agrees : ∀ index ∈ attempted, released = some index →
      hidden index = fun gate => CanonicalBlocks.responseEquiv.symm (words gate)) :
    kept (attempted.flatMap fun index => ReleasedScanAnnotations.reveal released index
      (MinimalScanAnnotations.candidate enough pool first pub fits alpha outside context values (nonces index) (hidden index))) =
      visibleScan enough pool first pub fits alpha outside context values nonces attempted released words := by
  simp only [visibleScan, MinimalScanAnnotations.kept_flatMap]
  apply List.flatMap_congr
  intro index visited
  rw [ReleasedScanAnnotations.reveal_kept, ReleasedScanAnnotations.reveal_kept]
  by_cases selected : released = some index
  · rw [ite_eq_left selected, ite_eq_left selected, agrees index visited selected]
  · rw [ite_eq_right selected, ite_eq_right selected, MinimalScanAnnotations.candidate_kept, MinimalScanAnnotations.candidate_kept]

theorem visible_factored (nonces : Nonce → SourceByteBounds.Nonce) (attempted : List Nonce)
    (released : Option Nonce) (words : FixedQueries.AllWords) (answers : AdaptiveBlocks.Answers Fields)
    (selected : ∀ index ∈ attempted, released = some index →
      answers (SourceComponentLocality.label bound enough pool first pub fits outside context values (nonces index)) = words) :
    kept (attempted.flatMap fun index => ReleasedScanAnnotations.reveal released index
      (MinimalScanAnnotations.candidate enough pool first pub fits alpha outside context values (nonces index)
        (fun gate => PrefixCounting.flat bound pool first pub fits outside answers
          (CanonicalBlocks.input bound pool first pub fits
            (SourceComponentLocality.label bound enough pool first pub fits outside context values (nonces index), gate))))) =
      visibleScan enough pool first pub fits alpha outside context values nonces attempted released words := by
  apply visible_kept
  intro index visited chosen
  funext gate
  rw [PrefixCounting.flat_at, selected index visited chosen]

end Source

section Counting
open Selection Segwit Sighash Sighash.CanonicalFields TypedHashChain ByteDoubleHash VirtualScanPrefix
variable {bound : Nat} {Before After Nonce : Type} [DecidableEq Nonce]
    (enough : 520 ≤ bound) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound) (alpha : Outside32 bound → Middle) (beta : Middle → Middle)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
    (pre : OracleComp (splitSpec bound) Before)
    (labels : Observation bound Before → List (Bool × (Outside32 bound ⊕ Middle)))
    (released : Observation bound Before → Fields) (post : Observation bound Before → OracleComp (splitSpec bound) After)
    (offered : FixedQueries.AllWords) (answers : AdaptiveBlocks.Answers Fields)
    (context : Context) (values : Middle × Middle) (nonces : Nonce → SourceByteBounds.Nonce)
    (attempted : List Nonce) (selected : Option Nonce)

/-- The counted selector's raw log is exactly the visible prephase,
promoted retained scan and actual post. The execution equality and source
marks are proved separately; no equality of context selectors is assumed. -/
theorem counting_log (retained : ∀ prior, RetainedScanPrefix.KeepsOuter (labels prior))
    (unchanged : RoutingPrefix.observe alpha beta
      (PrefixCounting.flat bound pool first pub fits outside (patched bound pool first pub fits alpha beta outside pre released offered answers))
      pre (PostRouting.state (empty _ _)) = before bound pool first pub fits alpha beta outside pre answers)
    (marksEq : labels (before bound pool first pub fits alpha beta outside pre answers) =
      sourceMarks enough pool first pub fits alpha outside context values nonces attempted selected)
    (hidden : Nonce → Fin 9 → Middle)
    (recorded : (RoutingPrefix.observe alpha beta
      (PrefixCounting.flat bound pool first pub fits outside (patched bound pool first pub fits alpha beta outside pre released offered answers))
      (RoutingPrefix.scan (attempted.flatMap fun index => SourceScanOrder.candidateLabels enough pool first pub fits alpha outside context values (nonces index)))
      (before bound pool first pub fits alpha beta outside pre answers).2).1.2 =
      full (attempted.flatMap fun index => MinimalScanAnnotations.candidate enough pool first pub fits alpha outside context values (nonces index) (hidden index))) :
    let flat := PrefixCounting.flat bound pool first pub fits outside (patched bound pool first pub fits alpha beta outside pre released offered answers)
    let prior := before bound pool first pub fits alpha beta outside pre answers
    let later := RoutingPrefix.observe alpha beta flat (post prior) (replay alpha prior.2
      (attempted.flatMap fun index => SourceScanOrder.candidateLabels enough pool first pub fits alpha outside context values (nonces index)))
    (PrefixCounting.observation alpha beta flat
      (RetainedCountingRun.client bound pool first pub fits alpha beta outside pre labels post answers) (empty _ _)).1.2 =
      prior.1.2 ++ kept (attempted.flatMap fun index => ReleasedScanAnnotations.reveal selected index
        (MinimalScanAnnotations.candidate enough pool first pub fits alpha outside context values (nonces index) (hidden index))) ++ later.1.2 := by
  have actual := RetainedCountingRun.observation bound pool first pub fits alpha beta outside pre labels released post offered retained answers unchanged
  have logEq := congrArg (fun result => result.1.2) actual
  dsimp only at logEq
  have source := source_observed enough pool first pub fits alpha outside context values beta
    (PrefixCounting.flat bound pool first pub fits outside (patched bound pool first pub fits alpha beta outside pre released offered answers))
    (post (before bound pool first pub fits alpha beta outside pre answers))
    (before bound pool first pub fits alpha beta outside pre answers).2 nonces attempted selected hidden recorded
  simp only [RetainedScanCounting.retained, marksEq, source] at logEq
  simpa only [List.append_assoc] using logEq

end Counting
section Prediction
open Selection TypedHashChain ByteDoubleHash CausalByteHistory
variable {bound : Nat}

/-- Convert the literal byte event to the occurrence-preserving split
representation using actual response consistency, including repeated labels. -/
theorem prediction_relabel (enough : 32 ≤ bound) (raw : QueryLog (byteSpec bound))
    (source : Input bound → Middle) (consistent : ∀ entry ∈ raw, source entry.1 = entry.2)
    (prediction : PastInputPrediction.Prediction bytes raw) :
    CausalAliases.Prediction (contains enough) (relabel enough raw) := by
  obtain ⟨query, member, prior, earlier, embedded⟩ := prediction
  obtain ⟨before, first⟩ := first_relabel enough raw source consistent query.1 query.2 member
  obtain ⟨after, split, fresh⟩ := first_unlabel enough raw _ _ before first
  have inverse : (queryEquiv bound enough).symm (queryEquiv bound enough query.1) = query.1 :=
    (queryEquiv bound enough).symm_apply_apply query.1
  rw [inverse] at split fresh
  rw [split, PastInputPrediction.through_eq_of_first _ _ _ _ fresh] at earlier
  refine ⟨queryEquiv bound enough query.1, query.2, before, first, ?_⟩
  rcases List.mem_append.mp earlier with previous | current
  · obtain ⟨entry, present, same⟩ := List.mem_map.mp previous
    obtain ⟨original, originalMem, rfl⟩ := List.mem_map.mp present
    change (queryEquiv bound enough).symm original.1 = prior at same
    refine ⟨original, List.mem_append_left _ originalMem, ?_⟩
    simpa only [contains, inputBytes, same] using embedded
  · have equal := List.mem_singleton.mp current
    subst prior
    refine ⟨⟨queryEquiv bound enough query.1, query.2⟩, List.mem_append_right _ List.mem_cons_self, ?_⟩
    simpa only [contains, inputBytes, Equiv.symm_apply_apply] using embedded

/-- The exact deletion exception, with the full event still explicitly a
full-log event. No source-comparison measurability or probability statement
is inferred for that first branch. -/
theorem raw_prediction_or_hidden (enough : 32 ≤ bound)
    (entries : List (Bool × Sigma (splitSpec bound))) (cache : Cache (Outside32 bound) Middle)
    (cached : ∀ entry ∈ full entries, cache.raw entry.1 = some entry.2)
    (prediction : PastInputPrediction.Prediction bytes (unlabel enough (kept entries))) :
    PastInputPrediction.Prediction bytes (unlabel enough (full entries)) ∨
      HiddenPrediction (contains enough) entries := by
  have consistent : ∀ entry ∈ unlabel enough (kept entries),
      CompletionExecution.byteSource enough cache entry.1 = entry.2 := by
    intro entry member
    obtain ⟨original, selected, rfl⟩ := List.mem_map.mp member
    have present : original ∈ full entries :=
      List.mem_map.mpr ⟨(true, original), (kept_member entries original).mp selected, rfl⟩
    change CompletionExecution.recovered Sighash.zeroHash cache
      (queryEquiv bound enough ((queryEquiv bound enough).symm original.1)) = original.2
    rw [Equiv.apply_symm_apply]
    change (_ : Option Middle).getD Sighash.zeroHash = _
    rw [cached original present]
    rfl
  have split := prediction_relabel enough _ (CompletionExecution.byteSource enough cache) consistent prediction
  rw [show relabel enough (unlabel enough _) = _ from rename_inverse (queryEquiv bound enough).symm _] at split
  rcases CausalErasure.prediction_or_hidden (contains enough) entries cache cached split with original | hidden
  · left
    apply prediction_unlabel enough
    rw [show relabel enough (unlabel enough _) = _ from rename_inverse (queryEquiv bound enough).symm _]
    exact original
  · exact Or.inr hidden

end Prediction
end PQSBImprove.Security.SourceRetainedHistory
