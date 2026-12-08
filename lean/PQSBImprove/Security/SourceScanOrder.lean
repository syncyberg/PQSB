/- Ordered raw labels of the physical first-success scan. Actual visited
positions determine the full chronological scan log. A successful nonce
or exhaustion determines that prefix, and same-run SHA receipts reduce
its physical addresses to alpha, outside values and the retained preread.
No rejected challenge value is used to construct the resulting labels.
These deterministic identities do not equate complete post-signing caches
or assert a distributional signing replacement. -/
import PQSBImprove.Security.SourceScanTrace
import PQSBImprove.Security.SourcePostRouting

namespace PQSBImprove.Security.SourceScanOrder
open OracleComp OracleSpec Introspection.Script TypedHashChain Selection Segwit
open Sighash CanonicalFields ContextBinding Generator SigningWordFibers
open SourceScan SourceScanTrace SourceComponentLocality ByteDoubleHash CausalByteHistory ByteOracleDomains

section Scan
variable {Domain Reply Nonce Payload : Type}

/-- The chronological log is exactly the concatenation of the logs of
visited candidates, retaining repetitions and their original order. -/
theorem scan_log (accept : Reply → Option Payload)
    (candidate : Nonce → OracleComp (Domain →ₒ Item) Reply) (oracle : Domain → Item)
    (schedule : List Nonce) :
    tableQueryLog (scan accept candidate schedule) oracle =
      (visited accept (fun n => evalWithAnswerFn (QueryImpl.ofFn oracle) (candidate n)) schedule).flatMap
        (fun nonce => tableQueryLog (candidate nonce) oracle) := by
  induction schedule with
  | nil => rfl
  | cons nonce rest ih =>
    simp only [scan, tableQueryLog_bind, visited, List.flatMap_cons]
    cases accept (evalWithAnswerFn (QueryImpl.ofFn oracle) (candidate nonce)) with
    | none => exact congrArg (_ ++ ·) ih
    | some payload => simp only [tableQueryLog_pure, List.flatMap_nil]

/-- Exhaustion visits the entire original schedule. -/
theorem visited_none (accept : Reply → Option Payload)
    (candidate : Nonce → OracleComp (Domain →ₒ Item) Reply) (oracle : Domain → Item)
    (schedule : List Nonce)
    (exhausted : evalWithAnswerFn (QueryImpl.ofFn oracle) (scan accept candidate schedule) = none) :
    visited accept (fun n => evalWithAnswerFn (QueryImpl.ofFn oracle) (candidate n)) schedule = schedule := by
  induction schedule with
  | nil => rfl
  | cons nonce rest ih =>
    simp only [scan, evalWithAnswerFn_bind] at exhausted
    cases outcome : accept (evalWithAnswerFn (QueryImpl.ofFn oracle) (candidate nonce)) with
    | none =>
      rw [outcome] at exhausted
      simp only [visited, outcome, ih exhausted]
    | some payload => simp only [outcome, evalWithAnswerFn_pure, reduceCtorEq] at exhausted

/-- The returned full value identifies a real first-success split. -/
theorem success_split (accept : Reply → Option Payload)
    (candidate : Nonce → OracleComp (Domain →ₒ Item) Reply) (oracle : Domain → Item)
    (schedule : List Nonce) (nonce : Nonce) (payload : Payload) (reply : Reply)
    (returned : evalWithAnswerFn (QueryImpl.ofFn oracle) (scan accept candidate schedule) = some (nonce, payload, reply)) :
    ∃ before after, schedule = before ++ nonce :: after ∧
      (∀ n ∈ before, accept (evalWithAnswerFn (QueryImpl.ofFn oracle) (candidate n)) = none) ∧
      evalWithAnswerFn (QueryImpl.ofFn oracle) (candidate nonce) = reply ∧ accept reply = some payload ∧
      visited accept (fun n => evalWithAnswerFn (QueryImpl.ofFn oracle) (candidate n)) schedule = before ++ [nonce] := by
  induction schedule with
  | nil => cases returned
  | cons head rest ih =>
    simp only [scan, evalWithAnswerFn_bind] at returned
    cases outcome : accept (evalWithAnswerFn (QueryImpl.ofFn oracle) (candidate head)) with
    | none =>
      rw [outcome] at returned
      obtain ⟨before, after, split, earlier, value, accepted, chosen⟩ := ih returned
      refine ⟨head :: before, after, by simp only [split, List.cons_append], ?_, value, accepted, ?_⟩
      · intro n member
        rcases List.mem_cons.mp member with rfl | member
        · exact outcome
        · exact earlier n member
      · simp only [visited, outcome, chosen, List.cons_append]
    | some value =>
      simp only [outcome, evalWithAnswerFn_pure, Option.some.injEq, Prod.mk.injEq] at returned
      obtain ⟨rfl, rfl, rfl⟩ := returned
      exact ⟨[], rest, rfl, by simp, rfl, outcome, by simp only [visited, outcome, List.nil_append]⟩

/-- No earlier occurrence of the same nonce can be a rejected candidate:
it would evaluate to the same successful full value. Thus even a schedule
with repeated labels has the uniquely determined first-occurrence prefix. -/
theorem visited_some [DecidableEq Nonce] (accept : Reply → Option Payload)
    (candidate : Nonce → OracleComp (Domain →ₒ Item) Reply) (oracle : Domain → Item)
    (schedule : List Nonce) (nonce : Nonce) (payload : Payload) (reply : Reply)
    (returned : evalWithAnswerFn (QueryImpl.ofFn oracle) (scan accept candidate schedule) = some (nonce, payload, reply)) :
    visited accept (fun n => evalWithAnswerFn (QueryImpl.ofFn oracle) (candidate n)) schedule =
      schedule.take (schedule.idxOf nonce + 1) := by
  obtain ⟨before, after, split, earlier, value, accepted, chosen⟩ :=
    success_split accept candidate oracle schedule nonce payload reply returned
  have absent : nonce ∉ before := by
    intro present
    have failed := earlier nonce present
    rw [value, accepted] at failed
    cases failed
  rw [chosen, split, List.idxOf_append_of_notMem absent]
  simp only [List.idxOf_cons_self, Nat.add_zero, List.take_append,
    Nat.add_sub_cancel_left, List.take_one, List.head?_cons, Option.toList_some]
  rw [List.take_of_length_le (by omega)]

/-- Returning an index first and then applying the original nonce schedule
changes only the returned nonce field. The executed query program is exact. -/
theorem scan_relabel {Index : Type} (accept : Reply → Option Payload)
    (candidate : Nonce → OracleComp (Domain →ₒ Item) Reply)
    (nonces : Index → Nonce) (schedule : List Index) :
    (fun result => result.map (fun entry => (nonces entry.1, entry.2))) <$>
        scan accept (fun index => candidate (nonces index)) schedule =
      scan accept candidate (schedule.map nonces) := by
  induction schedule with
  | nil => rfl
  | cons index rest ih =>
    simp only [scan, List.map_cons, map_bind]
    congr 1
    funext reply
    cases accept reply with
    | none => exact ih
    | some payload => rfl

end Scan

variable {bound : Nat} {A : Type}

/-- Raw byte labels are renamed to the exact non-32/32 partition. -/
def labels (enough : 520 ≤ bound) (tables : FullTables bound)
    (client : OracleComp (SharedBaseQueries.RawSpec bound) A) : List (Outside32 bound ⊕ Middle) :=
  (relabel (by omega : 32 ≤ bound) (rawLog tables client)).map Sigma.fst

theorem labels_bind (enough : 520 ≤ bound) (tables : FullTables bound)
    {B : Type} (client : OracleComp (SharedBaseQueries.RawSpec bound) A)
    (next : A → OracleComp (SharedBaseQueries.RawSpec bound) B) :
    labels enough tables (client >>= next) = labels enough tables client ++
      labels enough tables (next (evalWithAnswerFn (QueryImpl.ofFn (liftFull tables)) client)) := by
  simp only [labels, rawLog_bind, relabel, rename, List.map_append]

theorem labels_map (enough : 520 ≤ bound) (tables : FullTables bound)
    {B : Type} (client : OracleComp (SharedBaseQueries.RawSpec bound) A) (f : A → B) :
    labels enough tables (f <$> client) = labels enough tables client := by
  rw [labels, rawLog_map]
  rfl

theorem labels_family (enough : 520 ≤ bound) (tables : FullTables bound) {n : Nat}
    (family : Fin n → OracleComp (SharedBaseQueries.RawSpec bound) A) :
    labels enough tables (Fin.mOfFn n family) = (List.ofFn fun i => labels enough tables (family i)).flatten := by
  simp only [labels, rawLog_family, relabel, rename, List.map_flatten, List.map_ofFn, Function.comp_def]

/-- Exactly two ordered raw labels for an outer double-SHA call. -/
theorem digest_labels (enough : 520 ≤ bound) (tables : FullTables bound) (input : Outside32 bound) :
    labels enough tables (FullChallengeProgram.digest enough input.val) =
      [.inl input, .inr (tables.1 input.val)] := by
  simp only [labels, SourceScanTrace.digest_log, relabel, rename, List.map_cons, List.map_nil,
    queryEquiv_outside, queryEquiv_encoded]

/-- The exact ordered scan labels, including repeated requests. -/
theorem scan_labels {Reply Nonce Payload : Type} (enough : 520 ≤ bound) (tables : FullTables bound)
    (accept : Reply → Option Payload) (candidate : Nonce → OracleComp (SharedBaseQueries.RawSpec bound) Reply)
    (schedule : List Nonce) :
    labels enough tables (scan accept candidate schedule) =
      (visited accept (fun n => evalWithAnswerFn (QueryImpl.ofFn (liftFull tables)) (candidate n)) schedule).flatMap
        (fun nonce => labels enough tables (candidate nonce)) := by
  induction schedule with
  | nil => rfl
  | cons nonce rest ih =>
    simp only [scan, labels_bind, visited, List.flatMap_cons]
    cases accept (evalWithAnswerFn (QueryImpl.ofFn (liftFull tables)) (candidate nonce)) with
    | none => exact congrArg (_ ++ ·) ih
    | some payload => rfl

/-- A first SHA reply at an actually logged outer address is alpha at
that address. This uses the same good run's final receipt cache. -/
theorem outer_source {Result : Type} (enough : 520 ≤ bound) (tables : FullTables bound)
    (ambient : OracleComp (SharedBaseQueries.RawSpec bound) A)
    (run : AllModeSelector.Run bound Result)
    (sameLog : run.result.1.2 = relabel (by omega : 32 ≤ bound) (rawLog tables ambient))
    (input : Outside32 bound)
    (recorded : (⟨input.val, tables.1 input.val⟩ : Sigma (byteSpec bound)) ∈ rawLog tables ambient) :
    tables.1 input.val = run.alpha input := by
  have logged : (⟨Sum.inl input, tables.1 input.val⟩ : Sigma (splitSpec bound)) ∈ run.result.1.2 := by
    rw [sameLog]
    change _ ∈ (rawLog tables ambient).map (fun entry => (⟨queryEquiv bound (by omega) entry.1, entry.2⟩ : Sigma (splitSpec bound)))
    apply List.mem_map.mpr
    refine ⟨⟨input.val, tables.1 input.val⟩, recorded, ?_⟩
    exact congrArg (fun query => (⟨query, tables.1 input.val⟩ : Sigma (splitSpec bound)))
      (ByteDoubleHash.queryEquiv_outside bound (by omega) input)
  have supported := run.supported
  rw [LazyDoubleHashFlat.program, FlatAgreement.fixed_run] at supported
  have cached := FlatAgreement.logged_cached run.flat run.client (LazyDoubleHash.empty _ _)
    (LazyDoubleHash.empty_invariant _ _) (FlatAgreement.consistent_empty run.flat)
    run.result supported run.good _ logged
  exact (run.consistent.first input (tables.1 input.val) cached).symm

/-- A digest contained in the actual log has fixed alpha-only addresses. -/
theorem recorded_digest_labels {Result : Type} (enough : 520 ≤ bound) (tables : FullTables bound)
    (ambient : OracleComp (SharedBaseQueries.RawSpec bound) A)
    (run : AllModeSelector.Run bound Result)
    (sameLog : run.result.1.2 = relabel (by omega : 32 ≤ bound) (rawLog tables ambient))
    (input : Outside32 bound)
    (included : rawLog tables (FullChallengeProgram.digest enough input.val) ⊆ rawLog tables ambient) :
    labels enough tables (FullChallengeProgram.digest enough input.val) = [.inl input, .inr (run.alpha input)] := by
  rw [digest_labels, outer_source enough tables ambient run sameLog input]
  apply included
  rw [SourceScanTrace.digest_log]
  exact List.mem_cons_self

/-- The sequence digest has exactly four input bytes and is an outer input. -/
def sequenceInput (enough : 520 ≤ bound) (sequence : UInt32) : Outside32 bound :=
  ⟨ofBytes (littleEndian 4 sequence.toNat) (by simp only [littleEndian_length]; omega), by simp⟩

/-- Twenty ordered labels determined only by alpha, outside values,
retained actual components and the attempted nonce. -/
noncomputable def candidateLabels (enough : 520 ≤ bound)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound)
    (alpha : Outside32 bound → Middle)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
    (context : Context) (values : Middle × Middle) (nonce : SourceByteBounds.Nonce) :
    List (Outside32 bound ⊕ Middle) :=
  [.inl (sequenceInput enough nonce.1), .inr (alpha (sequenceInput enough nonce.1))] ++
    (List.ofFn fun gate : Fin 9 =>
      let input := CanonicalBlocks.input bound pool first pub fits
        (SourceComponentLocality.label bound enough pool first pub fits outside context values nonce, gate)
      [Sum.inl input, Sum.inr (alpha input)]).flatten

/-- The concrete candidate's chronological labels contain no rejected
challenge value after using its actual sequence receipt. -/
theorem afterPreread_labels {Result : Type} (enough : 520 ≤ bound) (tables : FullTables bound)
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
    labels enough tables (afterPreread enough pool first pub fits context values nonce) =
      candidateLabels enough pool first pub fits run.alpha outside context values nonce := by
  let sequence := sequenceInput enough nonce.1
  let digest := FullChallengeProgram.digest enough sequence.val
  let actual := preparedFields context values nonce
    (FullChallengeProgram.hash enough (liftFull tables) (littleEndian 4 nonce.1.toNat))
  have logs : rawLog tables (afterPreread enough pool first pub fits context values nonce) =
      rawLog tables digest ++ rawLog tables (FullChallengeProgram.canonical enough pool first pub fits actual) := by
    rw [afterPreread, rawLog_bind, FullChallengeProgram.digest_eval_hash]
    rfl
  have sequenceIncluded : rawLog tables digest ⊆ rawLog tables ambient := by
    intro entry member
    apply included
    rw [logs]
    exact List.mem_append_left _ member
  have sequenceKnown := known_mono (by omega) sequenceIncluded _ (digest_known enough tables sequence.val)
  have sequenceEq := recorded_sequence enough run (rawLog tables ambient) sameLog pool first pub fits
    outside answers factored (FullChallengeProgram.hash enough (liftFull tables))
    (rawLog_consistent enough tables ambient) nonce.1 sequenceKnown
  have fieldsEq : actual = SourceComponentLocality.label bound enough pool first pub fits outside context values nonce := by
    dsimp only [actual, preparedFields, SourceComponentLocality.label]
    rw [sequenceEq]
  have gateIncluded (gate : Fin 9) : rawLog tables (FullChallengeProgram.digest enough
      (CanonicalBlocks.input bound pool first pub fits (actual, gate)).val) ⊆ rawLog tables ambient := by
    intro entry member
    apply included
    rw [logs]
    apply List.mem_append_right
    rw [FullChallengeProgram.canonical, rawLog_family]
    apply List.mem_flatten.mpr
    refine ⟨_, List.mem_ofFn.mpr ⟨gate, rfl⟩, ?_⟩
    simpa only [FullChallengeProgram.wordDigest, rawLog_map] using member
  rw [afterPreread, labels_bind, FullChallengeProgram.digest_eval_hash]
  change labels enough tables digest ++ labels enough tables
    (FullChallengeProgram.canonical enough pool first pub fits actual) = _
  rw [recorded_digest_labels enough tables ambient run sameLog sequence sequenceIncluded]
  simp only [FullChallengeProgram.canonical, labels_family, FullChallengeProgram.wordDigest, labels_map]
  have each (gate : Fin 9) := recorded_digest_labels enough tables ambient run sameLog
    (CanonicalBlocks.input bound pool first pub fits (actual, gate)) (gateIncluded gate)
  simp_rw [each]
  rw [fieldsEq]
  rfl

/-- An arbitrary indexed family may be used to retain the actual successful
position even when different positions happen to carry equal nonce labels. -/
theorem refined_scan_labels {Nonce Payload Result : Type} (enough : 520 ≤ bound) (tables : FullTables bound)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound) (context : Context) (values : Middle × Middle)
    (accept : WordBlock → Option Payload) (nonces : Nonce → SourceByteBounds.Nonce) (schedule : List Nonce)
    (ambient : OracleComp (SharedBaseQueries.RawSpec bound) A)
    (included : rawLog tables (scan accept
      (fun n => afterPreread enough pool first pub fits context values (nonces n)) schedule) ⊆ rawLog tables ambient)
    (run : AllModeSelector.Run bound Result)
    (sameLog : run.result.1.2 = relabel (by omega : 32 ≤ bound) (rawLog tables ambient))
    (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
    (answers : AdaptiveBlocks.Answers Fields)
    (factored : run.flat = PrefixCounting.flat bound pool first pub fits outside answers) :
    labels enough tables (scan accept (fun n => afterPreread enough pool first pub fits context values (nonces n)) schedule) =
      (visited accept (fun n => evalWithAnswerFn (QueryImpl.ofFn (liftFull tables))
        (afterPreread enough pool first pub fits context values (nonces n))) schedule).flatMap
        (fun n => candidateLabels enough pool first pub fits run.alpha outside context values (nonces n)) := by
  rw [scan_labels]
  apply List.flatMap_congr
  intro n member
  apply afterPreread_labels enough tables pool first pub fits context values (nonces n) ambient
    (fun entry present => included (rawLog_mono tables _ _ (visited_log accept _ (liftFull tables)
      schedule n member) present)) run sameLog outside answers factored

/-- The index of a label in a finite injective enumeration is its original
position. This is a combinatorial fact, not a fresh-nonce assumption. -/
theorem index_ofFn {Nonce : Type} [DecidableEq Nonce] {count : Nat}
    (schedule : Fin count → Nonce) (distinct : Function.Injective schedule) (index : Fin count) :
    (List.ofFn schedule).idxOf (schedule index) = index.val := by
  have present : schedule index ∈ List.ofFn schedule := List.mem_ofFn.mpr ⟨index, rfl⟩
  have bounded := List.idxOf_lt_length_of_mem present
  have value := List.getElem_idxOf bounded
  have size : (List.ofFn schedule).idxOf (schedule index) < count := by simpa only [List.length_ofFn] using bounded
  have same : schedule ⟨(List.ofFn schedule).idxOf (schedule index), size⟩ = schedule index := by
    simpa only [List.getElem_ofFn] using value
  exact congrArg Fin.val (distinct same)

/-- Exact source labels equal the post-routing module's released-index
consumption function. Every label uses only alpha, outside values, the
actual retained preread and the public attempted nonce family. -/
theorem indexed_labels {Payload Result : Type} {count : Nat}
    (enough : 520 ≤ bound) (tables : FullTables bound)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound) (context : Context) (values : Middle × Middle)
    (accept : WordBlock → Option Payload) (nonces : Fin count → SourceByteBounds.Nonce)
    (ambient : OracleComp (SharedBaseQueries.RawSpec bound) A)
    (included : rawLog tables (scan accept
      (fun n => afterPreread enough pool first pub fits context values (nonces n)) (List.ofFn id)) ⊆ rawLog tables ambient)
    (run : AllModeSelector.Run bound Result)
    (sameLog : run.result.1.2 = relabel (by omega : 32 ≤ bound) (rawLog tables ambient))
    (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
    (answers : AdaptiveBlocks.Answers Fields)
    (factored : run.flat = PrefixCounting.flat bound pool first pub fits outside answers) :
    labels enough tables (scan accept
      (fun n => afterPreread enough pool first pub fits context values (nonces n)) (List.ofFn id)) =
      SourcePostRouting.consumed
        (fun n => candidateLabels enough pool first pub fits run.alpha outside context values (nonces n))
        (evalWithAnswerFn (QueryImpl.ofFn (liftFull tables)) (scan accept
          (fun n => afterPreread enough pool first pub fits context values (nonces n)) (List.ofFn id))) := by
  rw [refined_scan_labels enough tables pool first pub fits context values accept nonces (List.ofFn id)
    ambient included run sameLog outside answers factored]
  cases outcome : evalWithAnswerFn (QueryImpl.ofFn (liftFull tables)) (scan accept
      (fun n => afterPreread enough pool first pub fits context values (nonces n)) (List.ofFn id)) with
  | none =>
    rw [visited_none accept _ _ _ outcome]
    simp only [SourcePostRouting.consumed, List.flatMap, List.map_ofFn, Function.comp_id]
  | some result =>
    obtain ⟨index, payload, reply⟩ := result
    rw [visited_some accept _ _ _ index payload reply outcome]
    rw [show (List.ofFn (id : Fin count → Fin count)).idxOf index = index.val from
      index_ofFn id Function.injective_id index]
    simp only [SourcePostRouting.consumed, List.flatMap, List.map_take, List.map_ofFn, Function.comp_id]

/-- The full byte compiler retains these exact chronological split labels. -/
theorem compiled_labels (enough : 520 ≤ bound) (tables : FullTables bound)
    (client : OracleComp (SharedBaseQueries.RawSpec bound) A) :
    (tableQueryLog (ByteDoubleHash.compile bound (by omega : 32 ≤ bound)
      (OracleScript.compile tables.2 client)) (ByteDoubleHash.splitTable bound (by omega) tables.1)).map Sigma.fst =
      labels enough tables client := by
  rw [ByteDoubleHash.compile_log]
  simp only [labels, rawLog, relabel, rename, List.map_map, Function.comp_def]

/-- The compiled result keeps the complete nonce, payload and word tuple. -/
theorem compiled_eval (enough : 520 ≤ bound) (tables : FullTables bound)
    (client : OracleComp (SharedBaseQueries.RawSpec bound) A) :
    evalWithAnswerFn (QueryImpl.ofFn (ByteDoubleHash.splitTable bound (by omega : 32 ≤ bound) tables.1))
      (ByteDoubleHash.compile bound (by omega) (OracleScript.compile tables.2 client)) =
      evalWithAnswerFn (QueryImpl.ofFn (liftFull tables)) client := by
  rw [ByteDoubleHash.compile_eval, OracleScript.compile_eval]

/-- The ordered candidate list has exactly twenty physical SHA accesses. -/
theorem candidateLabels_length (enough : 520 ≤ bound)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound) (alpha : Outside32 bound → Middle)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
    (context : Context) (values : Middle × Middle) (nonce : SourceByteBounds.Nonce) :
    (candidateLabels enough pool first pub fits alpha outside context values nonce).length = 20 := by
  simp [candidateLabels]

end PQSBImprove.Security.SourceScanOrder
