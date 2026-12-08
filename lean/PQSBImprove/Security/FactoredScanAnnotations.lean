/- Exact source annotations for a literal label scan in a good factored
execution. The same final cache supplies every H1/H2 reply. Hidden values
are the actual canonical flat answers; sequence replies are derived from
the fixed outside table. No fresh-query, physical sampling or prediction
property is inferred for this proof-only scan. -/
import PQSBImprove.Security.SourceErasureProbability
import PQSBImprove.Security.RetainedSelectorRun

namespace PQSBImprove.Security.FactoredScanAnnotations
open OracleComp OracleSpec Selection Sighash Sighash.CanonicalFields TypedHashChain
open ByteDoubleHash CausalErasure CausalByteHistory SourceComponentLocality

variable {bound : Nat} {Result : Type}

theorem cached_label (run : AllModeSelector.Run bound Result) (log : QueryLog (splitSpec bound))
    (included : log ⊆ run.result.1.2) (query : Outside32 bound ⊕ Middle)
    (present : query ∈ log.map Sigma.fst) :
    ∃ value, run.result.2.raw query = some value := by
  obtain ⟨entry, member, same⟩ := List.mem_map.mp present
  refine ⟨entry.2, ?_⟩
  rw [← same]
  exact CausalAliases.actual_cached run.flat run.client run.result run.supported run.good entry (included member)

theorem first (run : AllModeSelector.Run bound Result) (log : QueryLog (splitSpec bound))
    (included : log ⊆ run.result.1.2) (outer : Outside32 bound)
    (present : Sum.inl outer ∈ log.map Sigma.fst) :
    CompletionExecution.recovered zeroHash run.result.2 (.inl outer) = run.alpha outer := by
  obtain ⟨value, known⟩ := cached_label run log included (.inl outer) present
  have same := run.consistent.first outer value known
  change (_ : Option Middle).getD zeroHash = _
  rw [known, Option.getD_some, same]

theorem second (run : AllModeSelector.Run bound Result) (log : QueryLog (splitSpec bound))
    (included : log ⊆ run.result.1.2) (outer : Outside32 bound)
    (firstPresent : Sum.inl outer ∈ log.map Sigma.fst)
    (secondPresent : Sum.inr (run.alpha outer) ∈ log.map Sigma.fst) :
    CompletionExecution.recovered zeroHash run.result.2 (.inr (run.alpha outer)) = run.flat outer := by
  obtain ⟨value, known⟩ := cached_label run log included (.inl outer) firstPresent
  have same := run.consistent.first outer value known
  rw [← same] at known
  have owned := ((MinimalScanRestore.run_invariant run run.good).inverse outer (run.alpha outer)).mp known
  obtain ⟨reply, stored⟩ := cached_label run log included (.inr (run.alpha outer)) secondPresent
  have flatKnown : run.result.2.flat outer = some reply :=
    ((MinimalScanRestore.run_invariant run run.good).mirror (run.alpha outer) outer owned).trans stored
  have flatSame := run.consistent.flat outer reply flatKnown
  change (_ : Option Middle).getD zeroHash = _
  rw [stored, Option.getD_some, flatSame]

variable (enough : 520 ≤ bound) (pool : Bytecode.CommitmentPool) (firstIndex : Nat) (pub : Bytes)
    (fits : blockBound pool firstIndex pub ≤ bound)
    (outside : CanonicalBlocks.Other bound pool firstIndex pub fits → Curve.DigestSampling.Word)
    (context : Context) (values : Middle × Middle) (nonce : SourceByteBounds.Nonce)
    (run : AllModeSelector.Run bound Result) (answers : AdaptiveBlocks.Answers Fields)
    (factored : run.flat = PrefixCounting.flat bound pool firstIndex pub fits outside answers)

noncomputable def hidden (gate : Fin 9) : Middle := run.flat
  (CanonicalBlocks.input bound pool firstIndex pub fits
    (label bound enough pool firstIndex pub fits outside context values nonce, gate))

include factored in
/-- Chronological labels plus the actual coherent cache determine the
complete twenty-receipt candidate, including repeated labels. -/
theorem candidate (log : QueryLog (splitSpec bound)) (included : log ⊆ run.result.1.2)
    (labels : log.map Sigma.fst = SourceScanOrder.candidateLabels enough pool firstIndex pub fits
      run.alpha outside context values nonce) :
    log = full (MinimalScanAnnotations.candidate enough pool firstIndex pub fits run.alpha outside context values nonce
      (hidden enough pool firstIndex pub fits outside context values nonce run)) := by
  let annotated := MinimalScanAnnotations.candidate enough pool firstIndex pub fits run.alpha outside context values nonce
    (hidden enough pool firstIndex pub fits outside context values nonce run)
  let source := CompletionExecution.recovered zeroHash run.result.2
  have labelsEq : (full annotated).map Sigma.fst = log.map Sigma.fst :=
    (MinimalScanAnnotations.candidate_labels enough pool firstIndex pub fits run.alpha outside context values nonce _).trans labels.symm
  have actual : ∀ entry ∈ log, source entry.1 = entry.2 := by
    intro entry member
    change (_ : Option Middle).getD zeroHash = _
    rw [CausalAliases.actual_cached run.flat run.client run.result run.supported run.good entry (included member)]
    rfl
  have present (entry : Sigma (splitSpec bound)) (member : entry ∈ full annotated) : entry.1 ∈ log.map Sigma.fst := by
    rw [← labelsEq]
    exact List.mem_map.mpr ⟨entry, member, rfl⟩
  have firstSequence : Sum.inl (SourceScanOrder.sequenceInput enough nonce.1) ∈ log.map Sigma.fst := by
    apply present ⟨.inl (SourceScanOrder.sequenceInput enough nonce.1), run.alpha (SourceScanOrder.sequenceInput enough nonce.1)⟩
    exact List.mem_map.mpr ⟨_, ScanAddressSeparation.sequence_receipt enough pool firstIndex pub fits run.alpha outside context values nonce _, rfl⟩
  have firstCanonical (gate : Fin 9) : Sum.inl (CanonicalBlocks.input bound pool firstIndex pub fits
      (label bound enough pool firstIndex pub fits outside context values nonce, gate)) ∈ log.map Sigma.fst := by
    apply present ⟨.inl (CanonicalBlocks.input bound pool firstIndex pub fits
      (label bound enough pool firstIndex pub fits outside context values nonce, gate)),
      run.alpha (CanonicalBlocks.input bound pool firstIndex pub fits
        (label bound enough pool firstIndex pub fits outside context values nonce, gate))⟩
    exact List.mem_map.mpr ⟨_, ScanAddressSeparation.canonical_receipt enough pool firstIndex pub fits run.alpha outside context values nonce _ gate, rfl⟩
  have consistent : ∀ entry ∈ full annotated, source entry.1 = entry.2 := by
    intro entry member
    have queryPresent := present entry member
    simp only [annotated, MinimalScanAnnotations.candidate, full, List.map_append, List.map_cons, List.map_nil,
      List.map_flatten, List.map_ofFn, Function.comp_def, List.mem_append] at member
    rcases member with head | tail
    · rcases List.mem_cons.mp head with rfl | rest
      · exact first run log included _ queryPresent
      · have equal := List.mem_singleton.mp rest
        subst entry
        change CompletionExecution.recovered zeroHash run.result.2 (.inr (run.alpha (SourceScanOrder.sequenceInput enough nonce.1))) = _
        rw [second run log included _ firstSequence queryPresent, factored]
        exact short_flat bound pool firstIndex pub fits outside answers (littleEndian 4 nonce.1.toNat)
          (by simpa only [littleEndian_length] using (show 4 ≤ bound by omega)) (by simp) (by simp)
    · obtain ⟨entries, member, entryMem⟩ := List.mem_flatten.mp tail
      obtain ⟨gate, rfl⟩ := List.mem_ofFn.mp member
      rcases List.mem_cons.mp entryMem with rfl | rest
      · exact first run log included _ queryPresent
      · have equal := List.mem_singleton.mp rest
        subst entry
        exact second run log included _ (firstCanonical gate) queryPresent
  calc
    log = (log.map Sigma.fst).map (fun query => (⟨query, source query⟩ : Sigma (splitSpec bound))) :=
      MinimalScanAnnotations.by_labels source log actual
    _ = ((full annotated).map Sigma.fst).map (fun query => (⟨query, source query⟩ : Sigma (splitSpec bound))) := by rw [labelsEq]
    _ = full annotated := (MinimalScanAnnotations.by_labels source (full annotated) consistent).symm

include factored in
/-- An arbitrary finite ordered attempt list, with repetitions preserved,
has exactly the concatenated source annotations. All values are read from
the same actual final cache; no extra oracle call is performed. -/
theorem scan {Nonce : Type} (nonces : Nonce → SourceByteBounds.Nonce) (attempted : List Nonce)
    (log : QueryLog (splitSpec bound)) (included : log ⊆ run.result.1.2)
    (labels : log.map Sigma.fst = attempted.flatMap (fun index =>
      SourceScanOrder.candidateLabels enough pool firstIndex pub fits run.alpha outside context values (nonces index))) :
    log = full (attempted.flatMap (fun index => MinimalScanAnnotations.candidate enough pool firstIndex pub fits
      run.alpha outside context values (nonces index)
      (hidden enough pool firstIndex pub fits outside context values (nonces index) run))) := by
  let source := CompletionExecution.recovered zeroHash run.result.2
  have actual : ∀ entry ∈ log, source entry.1 = entry.2 := by
    intro entry member
    change (_ : Option Middle).getD zeroHash = _
    rw [CausalAliases.actual_cached run.flat run.client run.result run.supported run.good entry (included member)]
    rfl
  rw [MinimalScanAnnotations.by_labels source log actual, labels, List.map_flatMap, MinimalScanAnnotations.full_flatMap]
  apply List.flatMap_congr
  intro index visited
  let localLog := (SourceScanOrder.candidateLabels enough pool firstIndex pub fits run.alpha outside context values (nonces index)).map
    (fun query => (⟨query, source query⟩ : Sigma (splitSpec bound)))
  have localIncluded : localLog ⊆ run.result.1.2 := by
    intro entry member
    obtain ⟨query, present, rfl⟩ := List.mem_map.mp member
    have queryMem : query ∈ log.map Sigma.fst := by
      rw [labels]
      exact List.mem_flatMap.mpr ⟨index, visited, present⟩
    obtain ⟨known, knownMem, same⟩ := List.mem_map.mp queryMem
    subst query
    have equal : (⟨known.1, source known.1⟩ : Sigma (splitSpec bound)) = known := by
      rw [actual known knownMem]
    rw [equal]
    exact included knownMem
  exact candidate enough pool firstIndex pub fits outside context values (nonces index) run answers factored localLog localIncluded
    (by simp only [localLog, List.map_map, Function.comp_def];
        exact congrFun List.map_id_fun _)

end PQSBImprove.Security.FactoredScanAnnotations
