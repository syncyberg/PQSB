/- An actually coherent label-scan transcript determines the corresponding
public physical SHA scan. Static query-log equality is proved from the same
receipts, then replayed through the original stateful handler. No hidden
alpha/outside function is provided to the physical scan program. -/
import PQSBImprove.Security.LabelReplay
import PQSBImprove.Security.FactoredScanAnnotations
import PQSBImprove.Security.DummyPrefix

namespace PQSBImprove.Security.PhysicalDummyScan
open OracleComp OracleSpec Selection Segwit Sighash CanonicalFields TypedHashChain
open ByteDoubleHash ByteOracleDomains CausalByteHistory CausalErasure
open SourceScan SourceScanTrace SourceScanOrder SourceComponentLocality

variable {bound : Nat}

theorem relabel_append (enough : 32 ≤ bound) (left right : QueryLog (byteSpec bound)) :
    relabel enough (left ++ right) = relabel enough left ++ relabel enough right := List.map_append

theorem relabel_flatten (enough : 32 ≤ bound) (logs : List (QueryLog (byteSpec bound))) :
    relabel enough logs.flatten = (logs.map (relabel enough)).flatten := by
  simp only [relabel, rename, List.map_flatten]
  rfl

/-- A two-access physical digest follows the given actual receipt pair. -/
theorem digest_log (enough : 520 ≤ bound) (tables : FullTables bound) (input : Outside32 bound)
    (middle value : Middle) (first : tables.1 input.val = middle)
    (second : tables.1 (encoded (by omega : 32 ≤ bound) middle) = value) :
    relabel (by omega : 32 ≤ bound) (rawLog tables (FullChallengeProgram.digest enough input.val)) =
      [⟨.inl input, middle⟩, ⟨.inr middle, value⟩] := by
  rw [MinimalScanReceipts.digest_relabel, first, second]

variable (enough : 520 ≤ bound) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound) (alpha : Outside32 bound → Middle)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
    (context : Context) (values : Middle × Middle) (nonce : SourceByteBounds.Nonce)
    (hidden : Fin 9 → Middle) (tables : FullTables bound)

/-- Agreement is needed only at the candidate's actual twenty receipts.
It determines the sequence digest, all nine addresses and both replies. -/
theorem candidate_log
    (agrees : ∀ entry ∈ full (MinimalScanAnnotations.candidate enough pool first pub fits alpha outside context values nonce hidden),
      splitTable bound (by omega : 32 ≤ bound) tables.1 entry.1 = entry.2) :
    relabel (by omega : 32 ≤ bound) (rawLog tables (afterPreread enough pool first pub fits context values nonce)) =
      full (MinimalScanAnnotations.candidate enough pool first pub fits alpha outside context values nonce hidden) := by
  let sequence := sequenceInput enough nonce.1
  let fields := label bound enough pool first pub fits outside context values nonce
  let canonical := fun gate : Fin 9 => CanonicalBlocks.input bound pool first pub fits (fields, gate)
  have firstSequence : tables.1 sequence.val = alpha sequence :=
    agrees ⟨.inl sequence, alpha sequence⟩ (by
      simp only [full, MinimalScanAnnotations.candidate, List.map_append, List.map_cons, List.map_nil]
      exact List.mem_append_left _ List.mem_cons_self)
  have secondSequence : tables.1 (encoded (by omega : 32 ≤ bound) (alpha sequence)) =
      sequenceDigest bound enough pool first pub fits outside nonce.1 :=
    agrees ⟨.inr (alpha sequence), sequenceDigest bound enough pool first pub fits outside nonce.1⟩ (by
      simp only [full, MinimalScanAnnotations.candidate, List.map_append, List.map_cons, List.map_nil]
      exact List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have gateMember (gate : Fin 9) :
      [⟨.inl (canonical gate), alpha (canonical gate)⟩, ⟨.inr (alpha (canonical gate)), hidden gate⟩] ⊆
        full (MinimalScanAnnotations.candidate enough pool first pub fits alpha outside context values nonce hidden) := by
    intro entry member
    simp only [full, MinimalScanAnnotations.candidate, List.map_append, List.map_flatten, List.map_ofFn, Function.comp_def]
    apply List.mem_append_right
    apply List.mem_flatten.mpr
    exact ⟨_, List.mem_ofFn.mpr ⟨gate, rfl⟩, member⟩
  have firstGate (gate : Fin 9) : tables.1 (canonical gate).val = alpha (canonical gate) :=
    agrees ⟨.inl (canonical gate), alpha (canonical gate)⟩ (gateMember gate List.mem_cons_self)
  have secondGate (gate : Fin 9) : tables.1 (encoded (by omega : 32 ≤ bound) (alpha (canonical gate))) = hidden gate :=
    agrees ⟨.inr (alpha (canonical gate)), hidden gate⟩ (gateMember gate (List.mem_cons_of_mem _ List.mem_cons_self))
  have sequenceHash : FullChallengeProgram.hash enough (liftFull tables) (littleEndian 4 nonce.1.toNat) =
      sequenceDigest bound enough pool first pub fits outside nonce.1 := by
    change FullChallengeProgram.hash enough (liftFull tables) (bytes sequence.val) = _
    rw [FullChallengeProgram.hash_full, firstSequence, secondSequence]
  rw [afterPreread, rawLog_bind, FullChallengeProgram.digest_eval_hash, bytes_ofBytes, sequenceHash]
  change relabel (by omega : 32 ≤ bound)
    (rawLog tables (FullChallengeProgram.digest enough sequence.val) ++
      rawLog tables (FullChallengeProgram.canonical enough pool first pub fits fields)) = _
  rw [relabel_append]
  rw [digest_log enough tables sequence _ _ firstSequence secondSequence]
  simp only [FullChallengeProgram.canonical, rawLog_family, FullChallengeProgram.wordDigest, rawLog_map,
    relabel_flatten, List.map_ofFn, Function.comp_def]
  have each (gate : Fin 9) := digest_log enough tables (canonical gate) _ _ (firstGate gate) (secondGate gate)
  change _ ++ (List.ofFn fun gate : Fin 9 => relabel (by omega : 32 ≤ bound)
    (rawLog tables (FullChallengeProgram.digest enough (canonical gate).val))).flatten = _
  simp_rw [each]
  simp only [full, MinimalScanAnnotations.candidate, List.map_append, List.map_cons, List.map_nil,
    List.map_flatten, List.map_ofFn, Function.comp_def]
  rfl

/-- The complete discarded source scan has the same receipts for every
attempt in order, with repetitions retained. -/
theorem source_log {Nonce : Type} (nonces : Nonce → SourceByteBounds.Nonce)
    (attempted : List Nonce) (hidden : Nonce → Fin 9 → Middle)
    (agrees : ∀ entry ∈ full (attempted.flatMap fun index =>
      MinimalScanAnnotations.candidate enough pool first pub fits alpha outside context values (nonces index) (hidden index)),
      splitTable bound (by omega : 32 ≤ bound) tables.1 entry.1 = entry.2) :
    relabel (by omega : 32 ≤ bound) (rawLog tables
      (DummyPrefix.source enough pool first pub fits context values (attempted.map nonces))) =
      full (attempted.flatMap fun index => MinimalScanAnnotations.candidate enough pool first pub fits
        alpha outside context values (nonces index) (hidden index)) := by
  rw [DummyPrefix.source_rawLog, MinimalScanAnnotations.full_flatMap]
  have mapped (logs : List (QueryLog (byteSpec bound))) :
      relabel (by omega : 32 ≤ bound) logs.flatten = (logs.map (relabel (by omega))).flatten := relabel_flatten _ _
  simp only [List.flatMap, List.map_map, Function.comp_def]
  rw [mapped]
  simp only [List.map_map, Function.comp_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro index visited
  exact candidate_log enough pool first pub fits alpha outside context values (nonces index) (hidden index) tables
    (fun entry member => agrees entry (by
      rw [MinimalScanAnnotations.full_flatMap]
      exact List.mem_flatMap.mpr ⟨index, visited, member⟩))

/-- A good actual label execution supplies the static-log premise itself.
Replacing its scan by the public physical SHA program preserves the full
cache and transcript, not only the thin routing state. -/
theorem observation {Result Nonce : Type} (nonces : Nonce → SourceByteBounds.Nonce)
    (attempted : List Nonce) (run : AllModeSelector.Run bound Result)
    (answers : AdaptiveBlocks.Answers Fields)
    (factored : run.flat = PrefixCounting.flat bound pool first pub fits outside answers)
    (terminal : Input bound → Terminal) (cache : LazyDoubleHash.Cache (Outside32 bound) Middle)
    (included : (PrefixCounting.observation run.alpha run.beta run.flat
      (RoutingPrefix.scan (attempted.flatMap fun index => SourceScanOrder.candidateLabels enough pool first pub fits
        run.alpha outside context values (nonces index))) cache).1.2 ⊆ run.result.1.2) :
    PrefixCounting.observation run.alpha run.beta run.flat
      (SourceExecution.compileTyped enough terminal (DummyPrefix.source enough pool first pub fits context values (attempted.map nonces))) cache =
    PrefixCounting.observation run.alpha run.beta run.flat
      (RoutingPrefix.scan (attempted.flatMap fun index => SourceScanOrder.candidateLabels enough pool first pub fits
        run.alpha outside context values (nonces index))) cache := by
  let labels := attempted.flatMap fun index => SourceScanOrder.candidateLabels enough pool first pub fits run.alpha outside context values (nonces index)
  let scanned := PrefixCounting.observation run.alpha run.beta run.flat (RoutingPrefix.scan labels) cache
  let recovered : FullTables bound := (CompletionExecution.byteSource (by omega) run.result.2, terminal)
  let hidden := fun index => FactoredScanAnnotations.hidden enough pool first pub fits outside context values (nonces index) run
  have annotation := FactoredScanAnnotations.scan enough pool first pub fits outside context values run answers factored
    nonces attempted scanned.1.2 included (LabelReplay.scan_labels run.alpha run.beta run.flat labels cache)
  have agrees : ∀ entry ∈ full (attempted.flatMap fun index =>
      MinimalScanAnnotations.candidate enough pool first pub fits run.alpha outside context values (nonces index) (hidden index)),
      splitTable bound (by omega : 32 ≤ bound) recovered.1 entry.1 = entry.2 := by
    intro entry member
    change splitTable bound (by omega : 32 ≤ bound) (CompletionExecution.byteSource (by omega) run.result.2) entry.1 = entry.2
    rw [CompletionExecution.split_byteSource]
    change (run.result.2.raw entry.1).getD zeroHash = entry.2
    rw [CausalAliases.actual_cached run.flat run.client run.result run.supported run.good entry (included (annotation ▸ member))]
    rfl
  have logEq := source_log enough pool first pub fits run.alpha outside context values recovered nonces attempted hidden agrees
  have same : tableQueryLog (SourceExecution.compileTyped enough terminal
      (DummyPrefix.source enough pool first pub fits context values (attempted.map nonces)))
      (splitTable bound (by omega : 32 ≤ bound) recovered.1) = scanned.1.2 := by
    rw [SourceExecution.compileTyped_log enough recovered, logEq]
    exact annotation.symm
  have actual := LabelReplay.observation run.alpha run.beta run.flat _ _ labels cache same
  have resultEq : evalWithAnswerFn (QueryImpl.ofFn (splitTable bound (by omega : 32 ≤ bound) recovered.1))
      (SourceExecution.compileTyped enough terminal (DummyPrefix.source enough pool first pub fits context values (attempted.map nonces))) = scanned.1.1 :=
    Subsingleton.elim _ _
  rw [resultEq] at actual
  exact actual

end PQSBImprove.Security.PhysicalDummyScan
