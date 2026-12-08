/- Occurrence annotations for the actual source scan. Exactly the nine
canonical second-SHA receipts are hidden; sequence receipts and canonical
first-SHA receipts remain. The actual hidden values are retained only in
the proof annotation, not in the minimal history available to a tester. -/
import PQSBImprove.Security.MinimalScanReceipts
import PQSBImprove.Security.CausalErasure

namespace PQSBImprove.Security.MinimalScanAnnotations
open OracleComp OracleSpec Selection Sighash Sighash.CanonicalFields TypedHashChain
open ByteDoubleHash ByteOracleDomains CausalByteHistory SourceScan SourceScanTrace
open SourceScanOrder SourceComponentLocality
open CausalErasure

section Lists
variable {Label Value : Type}

/-- In a consistent receipt list the ordered labels determine every
response. This does not supply a sampling law or query freshness. -/
theorem by_labels (source : Label → Value) (log : QueryLog (Label →ₒ Value))
    (consistent : ∀ entry ∈ log, source entry.1 = entry.2) :
    log = (log.map Sigma.fst).map (fun input => (⟨input, source input⟩ : Sigma (Label →ₒ Value))) := by
  rw [List.map_map]
  conv_lhs => rw [← List.map_id log]
  apply List.map_congr_left
  intro entry member
  rcases entry with ⟨input, value⟩
  exact congrArg (fun reply => (⟨input, reply⟩ : Sigma (Label →ₒ Value))) (consistent ⟨input, value⟩ member).symm

end Lists

variable {bound : Nat} {A Result : Type}

theorem relabel_consistent (enough : 32 ≤ bound) (tables : FullTables bound)
    (client : OracleComp (SharedBaseQueries.RawSpec bound) A) :
    ∀ entry ∈ relabel enough (rawLog tables client),
      splitTable bound enough tables.1 entry.1 = entry.2 := by
  intro entry member
  obtain ⟨original, present, rfl⟩ := List.mem_map.mp member
  simpa only [splitTable, Function.comp_apply, Equiv.symm_apply_apply] using
    ObservedCompletion.raw_receipts (OracleScript.compile tables.2 client) tables.1 original present

noncomputable def candidate (enough : 520 ≤ bound) (pool : Bytecode.CommitmentPool)
    (first : Nat) (pub : Bytes) (fits : blockBound pool first pub ≤ bound)
    (alpha : Outside32 bound → Middle)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
    (context : Context) (values : Middle × Middle) (nonce : SourceByteBounds.Nonce)
    (hidden : Fin 9 → Middle) : List (Bool × Sigma (splitSpec bound)) :=
  [(true, ⟨.inl (sequenceInput enough nonce.1), alpha (sequenceInput enough nonce.1)⟩),
    (true, ⟨.inr (alpha (sequenceInput enough nonce.1)), sequenceDigest bound enough pool first pub fits outside nonce.1⟩)] ++
    (List.ofFn (fun gate : Fin 9 =>
      let input := CanonicalBlocks.input bound pool first pub fits
        (label bound enough pool first pub fits outside context values nonce, gate)
      [(true, ⟨.inl input, alpha input⟩), (false, ⟨.inr (alpha input), hidden gate⟩)])).flatten

theorem candidate_kept (enough : 520 ≤ bound) (pool : Bytecode.CommitmentPool)
    (first : Nat) (pub : Bytes) (fits : blockBound pool first pub ≤ bound)
    (alpha : Outside32 bound → Middle)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
    (context : Context) (values : Middle × Middle) (nonce : SourceByteBounds.Nonce)
    (hidden : Fin 9 → Middle) :
    kept (candidate enough pool first pub fits alpha outside context values nonce hidden) =
      MinimalScanReceipts.candidate enough pool first pub fits alpha outside context values nonce := by
  have flatten_kept {Entry : Type} (lists : List (List (Bool × Entry))) :
      kept lists.flatten = (lists.map kept).flatten := by
    induction lists with
    | nil => rfl
    | cons head rest ih => simp only [List.flatten_cons, List.map_cons, kept_append, ih]
  simp only [candidate, MinimalScanReceipts.candidate, kept_append, kept, ite_true,
    flatten_kept, List.map_ofFn, Function.comp_def, Bool.false_eq_true, ite_false]
  have singles := List.flatMap_singleton' (List.ofFn (fun gate : Fin 9 =>
    (⟨Sum.inl (CanonicalBlocks.input bound pool first pub fits
      (label bound enough pool first pub fits outside context values nonce, gate)),
      alpha (CanonicalBlocks.input bound pool first pub fits
        (label bound enough pool first pub fits outside context values nonce, gate))⟩ : Sigma (splitSpec bound))))
  simpa only [List.flatMap, List.map_ofFn, Function.comp_def] using congrArg
    (fun tail => [⟨Sum.inl (sequenceInput enough nonce.1), alpha (sequenceInput enough nonce.1)⟩,
      ⟨Sum.inr (alpha (sequenceInput enough nonce.1)), sequenceDigest bound enough pool first pub fits outside nonce.1⟩] ++ tail) singles

theorem candidate_labels (enough : 520 ≤ bound) (pool : Bytecode.CommitmentPool)
    (first : Nat) (pub : Bytes) (fits : blockBound pool first pub ≤ bound)
    (alpha : Outside32 bound → Middle)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
    (context : Context) (values : Middle × Middle) (nonce : SourceByteBounds.Nonce)
    (hidden : Fin 9 → Middle) :
    (full (candidate enough pool first pub fits alpha outside context values nonce hidden)).map Sigma.fst =
      candidateLabels enough pool first pub fits alpha outside context values nonce := by
  simp only [full, candidate, candidateLabels, List.map_append, List.map_cons, List.map_nil,
    List.map_flatten, List.map_ofFn, Function.comp_def]

/-- Every erased occurrence is a second-SHA query of one of the same
attempt's nine canonical coordinates, with its actual hidden response. -/
theorem candidate_deleted (enough : 520 ≤ bound) (pool : Bytecode.CommitmentPool)
    (first : Nat) (pub : Bytes) (fits : blockBound pool first pub ≤ bound)
    (alpha : Outside32 bound → Middle)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
    (context : Context) (values : Middle × Middle) (nonce : SourceByteBounds.Nonce)
    (hidden : Fin 9 → Middle) (entry : Sigma (splitSpec bound))
    (deleted : (false, entry) ∈ candidate enough pool first pub fits alpha outside context values nonce hidden) :
    ∃ gate, entry = ⟨Sum.inr (alpha (CanonicalBlocks.input bound pool first pub fits
      (label bound enough pool first pub fits outside context values nonce, gate))), hidden gate⟩ := by
  simp only [candidate, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq, Bool.false_eq_true, false_and, false_or] at deleted
  obtain ⟨entries, member, present⟩ := List.mem_flatten.mp deleted
  obtain ⟨gate, rfl⟩ := List.mem_ofFn.mp member
  refine ⟨gate, ?_⟩
  simpa using present

/-- The annotation's complete projection is the same actual physical
candidate log. Its retained projection is independent of the hidden nine
values; the values are witnesses extracted from that actual execution. -/
theorem afterPreread_annotation (enough : 520 ≤ bound) (tables : FullTables bound)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound) (context : Context)
    (values : Middle × Middle) (nonce : SourceByteBounds.Nonce)
    (ambient : OracleComp (SharedBaseQueries.RawSpec bound) A)
    (included : rawLog tables (afterPreread enough pool first pub fits context values nonce) ⊆ rawLog tables ambient)
    (run : AllModeSelector.Run bound Result)
    (sameLog : run.result.1.2 = relabel (by omega : 32 ≤ bound) (rawLog tables ambient))
    (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
    (answers : AdaptiveBlocks.Answers Fields)
    (factored : run.flat = PrefixCounting.flat bound pool first pub fits outside answers) :
    ∃ hidden : Fin 9 → Middle,
      full (candidate enough pool first pub fits run.alpha outside context values nonce hidden) =
        relabel (by omega : 32 ≤ bound) (rawLog tables (afterPreread enough pool first pub fits context values nonce)) ∧
      kept (candidate enough pool first pub fits run.alpha outside context values nonce hidden) =
        MinimalScanReceipts.candidate enough pool first pub fits run.alpha outside context values nonce := by
  let source := splitTable bound (by omega : 32 ≤ bound) tables.1
  let hidden : Fin 9 → Middle := fun gate => source (.inr (run.alpha (CanonicalBlocks.input bound pool first pub fits
    (label bound enough pool first pub fits outside context values nonce, gate))))
  let marked := candidate enough pool first pub fits run.alpha outside context values nonce hidden
  let actual := relabel (by omega : 32 ≤ bound) (rawLog tables (afterPreread enough pool first pub fits context values nonce))
  have actualConsistent : ∀ entry ∈ actual, source entry.1 = entry.2 := relabel_consistent (by omega) tables _
  have retained := MinimalScanReceipts.afterPreread_sublist enough tables pool first pub fits context values nonce
    ambient included run sameLog outside answers factored
  have retainedConsistent : ∀ entry ∈ kept marked, source entry.1 = entry.2 := by
    intro entry member
    rw [candidate_kept] at member
    exact actualConsistent entry (retained.subset member)
  have markedConsistent : ∀ entry ∈ full marked, source entry.1 = entry.2 := by
    intro entry member
    obtain ⟨⟨keep, original⟩, present, same⟩ := List.mem_map.mp member
    dsimp only at same
    subst entry
    cases keep with
    | true => exact retainedConsistent original ((kept_member marked original).mpr present)
    | false =>
      obtain ⟨gate, rfl⟩ := candidate_deleted enough pool first pub fits run.alpha outside context values nonce hidden original present
      rfl
  refine ⟨hidden, ?_, candidate_kept enough pool first pub fits run.alpha outside context values nonce hidden⟩
  calc
    full marked = ((full marked).map Sigma.fst).map (fun input => (⟨input, source input⟩ : Sigma (splitSpec bound))) :=
      by_labels source (full marked) markedConsistent
    _ = (actual.map Sigma.fst).map (fun input => (⟨input, source input⟩ : Sigma (splitSpec bound))) := by
      change (SourceScanOrder.candidateLabels enough pool first pub fits run.alpha outside context values nonce).map _ = _
      rw [← SourceScanOrder.afterPreread_labels enough tables pool first pub fits context values nonce ambient
        included run sameLog outside answers factored]
      rfl
    _ = actual := (by_labels source actual actualConsistent).symm

theorem full_flatMap {Index Entry : Type} (indices : List Index) (logs : Index → List (Bool × Entry)) :
    full (indices.flatMap logs) = indices.flatMap (fun index => full (logs index)) := by
  simp only [full, List.map_flatMap]

theorem kept_flatMap {Index Entry : Type} (indices : List Index) (logs : Index → List (Bool × Entry)) :
    kept (indices.flatMap logs) = indices.flatMap (fun index => kept (logs index)) := by
  induction indices with
  | nil => rfl
  | cons index rest ih => simp only [List.flatMap_cons, kept_append, ih]

/-- Every visited physical attempt has one exact annotation. Their ordered
concatenation keeps the accepted attempt or exhaustion, and the only erased
addresses are canonical H2 cells of those same visited attempts. -/
theorem scan_annotation {Nonce Payload : Type} (enough : 520 ≤ bound) (tables : FullTables bound)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound) (context : Context) (values : Middle × Middle)
    (accept : Generator.SigningWordFibers.WordBlock → Option Payload)
    (nonces : Nonce → SourceByteBounds.Nonce) (schedule : List Nonce)
    (ambient : OracleComp (SharedBaseQueries.RawSpec bound) A)
    (included : rawLog tables (scan accept
      (fun n => afterPreread enough pool first pub fits context values (nonces n)) schedule) ⊆ rawLog tables ambient)
    (run : AllModeSelector.Run bound Result)
    (sameLog : run.result.1.2 = relabel (by omega : 32 ≤ bound) (rawLog tables ambient))
    (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
    (answers : AdaptiveBlocks.Answers Fields)
    (factored : run.flat = PrefixCounting.flat bound pool first pub fits outside answers) :
    let attempted := visited accept (fun n => evalWithAnswerFn (QueryImpl.ofFn (liftFull tables))
      (afterPreread enough pool first pub fits context values (nonces n))) schedule
    ∃ hidden : Nonce → Fin 9 → Middle,
      let annotated := attempted.flatMap (fun n => candidate enough pool first pub fits run.alpha outside context values (nonces n) (hidden n))
      full annotated = relabel (by omega : 32 ≤ bound) (rawLog tables (scan accept
        (fun n => afterPreread enough pool first pub fits context values (nonces n)) schedule)) ∧
      kept annotated = attempted.flatMap (fun n => MinimalScanReceipts.candidate enough pool first pub fits run.alpha outside context values (nonces n)) ∧
      ∀ entry, (false, entry) ∈ annotated → ∃ n ∈ attempted, ∃ gate : Fin 9,
        entry.1 = Sum.inr (run.alpha (CanonicalBlocks.input bound pool first pub fits
          (label bound enough pool first pub fits outside context values (nonces n), gate))) := by
  classical
  dsimp only
  let attempted := visited accept (fun n => evalWithAnswerFn (QueryImpl.ofFn (liftFull tables))
    (afterPreread enough pool first pub fits context values (nonces n))) schedule
  have each (n : Nonce) (member : n ∈ attempted) := afterPreread_annotation enough tables pool first pub fits context values
    (nonces n) ambient (fun entry present => included (rawLog_mono tables _ _ (visited_log accept _ (liftFull tables)
      schedule n member) present)) run sameLog outside answers factored
  let hidden (n : Nonce) : Fin 9 → Middle := if member : n ∈ attempted then Classical.choose (each n member) else fun _ => zeroHash
  refine ⟨hidden, ?_, ?_, ?_⟩
  · rw [full_flatMap, MinimalScanReceipts.scan_receipts enough]
    apply List.flatMap_congr
    intro n member
    have present : n ∈ attempted := member
    change full (candidate enough pool first pub fits run.alpha outside context values (nonces n) (hidden n)) = _
    rw [show hidden n = Classical.choose (each n present) from dite_eq_left present]
    exact (Classical.choose_spec (each n present)).1
  · rw [kept_flatMap]
    apply List.flatMap_congr
    intro n _
    exact candidate_kept enough pool first pub fits run.alpha outside context values (nonces n) (hidden n)
  · intro entry deleted
    obtain ⟨n, member, localDeleted⟩ := List.mem_flatMap.mp deleted
    obtain ⟨gate, equal⟩ := candidate_deleted enough pool first pub fits run.alpha outside context values (nonces n) (hidden n) entry localDeleted
    exact ⟨n, member, gate, congrArg Sigma.fst equal⟩

end PQSBImprove.Security.MinimalScanAnnotations
