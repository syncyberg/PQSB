/- The eleven public preparation calls compute the patch addresses from
actual same-run source receipts. Sequence double hashing fixes the precise
canonical field label; all nine first SHA answers then equal the private
first table at those queried cells. No whole-oracle equality or unqueried
address correspondence is assumed. The source dummy corollary uses only
membership in its supplied offered prefix, not signing success. -/
import PQSBImprove.Security.PublicPatchRouting
import PQSBImprove.Security.DummyOfferedWitness
import PQSBImprove.Security.MinimalScanRestore
import PQSBImprove.Security.ReleasedScanRestore

noncomputable section
namespace PQSBImprove.Security.PublicPatchPreparation
open OracleComp OracleSpec Selection Segwit Sighash CanonicalFields
open TypedHashChain ByteOracleDomains ByteDoubleHash Generator SigningWordFibers
open CausalByteHistory SourceScan SourceScanTrace SourceScanOrder SourceComponentLocality FullChallengeProgram

variable {bound : Nat} {Ambient RunResult : Type}

open LazyDoubleHash DeferredPrivateTables RoutingSafety
noncomputable local instance : DecidableEq Fields := Classical.decEq _

/-- A recorded raw answer is a state-preserving hit in a coherent cache. -/
theorem answer_cached (alpha : Outside32 bound → Middle) (beta : Middle → Middle)
    (flat : Outside32 bound → Middle) (cache : Cache (Outside32 bound) Middle)
    (coherent : cache.Coherent) (query : Outside32 bound ⊕ Middle) (value : Middle)
    (known : cache.raw query = some value) : (answer alpha beta flat query).run cache = (value, cache) := by
  cases query with
  | inl outer =>
    change cache.first outer = some value at known
    simp only [DeferredPrivateTables.answer, StateT.run, known]
  | inr middle =>
    change cache.second middle = some value at known
    cases owner : cache.owner middle with
    | none => simp only [DeferredPrivateTables.answer, StateT.run, owner, known]
    | some outer =>
      have mirrored := (coherent.mirror middle outer owner).trans known
      simp only [DeferredPrivateTables.answer, StateT.run, owner, mirrored]

/-- Replaying already recorded adaptive queries preserves the complete
cache, not just its routing projection. -/
theorem cached_program {Value : Type} (alpha : Outside32 bound → Middle) (beta : Middle → Middle)
    (flat : Outside32 bound → Middle) (cache : Cache (Outside32 bound) Middle)
    (coherent : cache.Coherent) (source : Outside32 bound ⊕ Middle → Middle)
    (client : OracleComp (splitSpec bound) Value)
    (known : ∀ entry ∈ tableQueryLog client source, cache.raw entry.1 = some entry.2) :
    (simulateQ (answer alpha beta flat) client).run cache =
      (evalWithAnswerFn (QueryImpl.ofFn source) client, cache) := by
  induction client using OracleComp.inductionOn with
  | pure value => rfl
  | query_bind query next ih =>
    rw [tableQueryLog_query_bind] at known
    have head := known ⟨query, source query⟩ List.mem_cons_self
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
      answer_cached alpha beta flat cache coherent query (source query) head,
      evalWithAnswerFn_bind, evalWithAnswerFn_liftM_query, QueryImpl.ofFn_apply]
    exact ih _ (fun entry member => known entry (List.mem_cons_of_mem _ member))

theorem sha_log (tables : FullTables bound) (input : Input bound) :
    rawLog tables (liftM ((SharedBaseQueries.RawSpec bound).query (.inl input))) =
      [⟨input, tables.1 input⟩] := rfl

/-- Preparation repeats only first SHA cells from the actual canonical
candidate; it does not introduce an unobserved hash address. -/
theorem firstHashes_subset (enough : 520 ≤ bound) (tables : FullTables bound)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound) (fields : Fields) :
    rawLog tables (PublicWitnessPrograms.firstHashes pool first pub fits fields) ⊆
      rawLog tables (FullChallengeProgram.canonical enough pool first pub fits fields) := by
  intro entry member
  simp only [PublicWitnessPrograms.firstHashes, rawLog_family, rawLog_map] at member
  obtain ⟨part, selected, inside⟩ := List.mem_flatten.mp member
  obtain ⟨gate, rfl⟩ := List.mem_ofFn.mp selected
  rw [sha_log] at inside
  have equal := List.mem_singleton.mp inside
  subst entry
  rw [FullChallengeProgram.canonical, rawLog_family]
  apply List.mem_flatten.mpr
  refine ⟨_, List.mem_ofFn.mpr ⟨gate, rfl⟩, ?_⟩
  simp only [FullChallengeProgram.wordDigest, rawLog_map, SourceScanTrace.digest_log]
  exact List.mem_cons_self

theorem prepare_subset (enough : 520 ≤ bound) (tables : FullTables bound)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound) (context : Context)
    (values : Middle × Middle) (nonce : SourceByteBounds.Nonce) (words : WordBlock) :
    rawLog tables (PublicWitnessPrograms.prepare enough pool first pub fits context values nonce words) ⊆
      rawLog tables (afterPreread enough pool first pub fits context values nonce) := by
  simp only [PublicWitnessPrograms.prepare, afterPreread, rawLog_bind, rawLog_pure, List.append_nil]
  intro entry member
  rcases List.mem_append.mp member with earlier | later
  · exact List.mem_append_left _ earlier
  · exact List.mem_append_right _ (firstHashes_subset enough tables pool first pub fits _ later)

theorem prepared_eq (enough : 520 ≤ bound) (tables : FullTables bound)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound) (context : Context)
    (values : Middle × Middle) (nonce : SourceByteBounds.Nonce) (words : WordBlock)
    (ambient : OracleComp (SharedBaseQueries.RawSpec bound) Ambient)
    (included : rawLog tables (afterPreread enough pool first pub fits context values nonce) ⊆ rawLog tables ambient)
    (run : AllModeSelector.Run bound RunResult)
    (sameLog : run.result.1.2 = relabel (by omega : 32 ≤ bound) (rawLog tables ambient))
    (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
    (answers : AdaptiveBlocks.Answers Fields)
    (factored : run.flat = PrefixCounting.flat bound pool first pub fits outside answers) :
    PublicWitnessPrograms.prepared enough pool first pub fits context values nonce words (liftFull tables) =
      PublicPatchRouting.patch run.alpha (fun gate => CanonicalBlocks.input bound pool first pub fits
        (label bound enough pool first pub fits outside context values nonce, gate)) words := by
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
  have fieldsEq : actual = label bound enough pool first pub fits outside context values nonce := by
    dsimp only [actual, preparedFields, label]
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
  apply congrArg (fun addresses => PublicWitnessPrograms.Patch.mk addresses words)
  funext gate
  simp only [liftFull, decodeMiddle_embed, Function.comp_apply]
  change tables.1 (CanonicalBlocks.input bound pool first pub fits (actual, gate)).val =
    run.alpha (CanonicalBlocks.input bound pool first pub fits
      (label bound enough pool first pub fits outside context values nonce, gate))
  rw [← fieldsEq]
  apply outer_source enough tables ambient run sameLog
  apply gateIncluded gate
  rw [SourceScanTrace.digest_log]
  exact List.mem_cons_self

/-- The actual public preparation program returns those proven addresses;
its eleven queries remain charged in the public base reduction. -/
theorem prepare_eval (enough : 520 ≤ bound) (tables : FullTables bound)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound) (context : Context)
    (values : Middle × Middle) (nonce : SourceByteBounds.Nonce) (words : WordBlock)
    (ambient : OracleComp (SharedBaseQueries.RawSpec bound) Ambient)
    (included : rawLog tables (afterPreread enough pool first pub fits context values nonce) ⊆ rawLog tables ambient)
    (run : AllModeSelector.Run bound RunResult)
    (sameLog : run.result.1.2 = relabel (by omega : 32 ≤ bound) (rawLog tables ambient))
    (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
    (answers : AdaptiveBlocks.Answers Fields)
    (factored : run.flat = PrefixCounting.flat bound pool first pub fits outside answers) :
    evalWithAnswerFn (QueryImpl.ofFn (liftFull tables))
      (PublicWitnessPrograms.prepare enough pool first pub fits context values nonce words) =
      PublicPatchRouting.patch run.alpha (fun gate => CanonicalBlocks.input bound pool first pub fits
        (label bound enough pool first pub fits outside context values nonce, gate)) words := by
  rw [PublicWitnessPrograms.prepare_eval]
  exact prepared_eq enough tables pool first pub fits context values nonce words ambient included
    run sameLog outside answers factored

/-- All eleven public preparation queries are already cached by the
actual selected candidate. The exact cache is unchanged before patching. -/
theorem prepare_run (enough : 520 ≤ bound) (tables : FullTables bound)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound) (context : Context)
    (values : Middle × Middle) (nonce : SourceByteBounds.Nonce) (words : WordBlock)
    (ambient : OracleComp (SharedBaseQueries.RawSpec bound) Ambient)
    (included : rawLog tables (afterPreread enough pool first pub fits context values nonce) ⊆ rawLog tables ambient)
    (run : AllModeSelector.Run bound RunResult)
    (sameLog : run.result.1.2 = relabel (by omega : 32 ≤ bound) (rawLog tables ambient))
    (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
    (answers : AdaptiveBlocks.Answers Fields)
    (factored : run.flat = PrefixCounting.flat bound pool first pub fits outside answers) :
    (simulateQ (answer run.alpha run.beta run.flat)
      (SourceExecution.compileTyped enough tables.2
        (PublicWitnessPrograms.prepare enough pool first pub fits context values nonce words))).run run.result.2 =
      (PublicPatchRouting.patch run.alpha (fun gate => CanonicalBlocks.input bound pool first pub fits
        (label bound enough pool first pub fits outside context values nonce, gate)) words, run.result.2) := by
  let client := PublicWitnessPrograms.prepare enough pool first pub fits context values nonce words
  have cached := CausalAliases.actual_cached run.flat run.client run.result run.supported run.good
  have known : ∀ entry ∈ tableQueryLog (SourceExecution.compileTyped enough tables.2 client)
      (ByteDoubleHash.splitTable bound (by omega) tables.1), run.result.2.raw entry.1 = some entry.2 := by
    intro entry member
    rw [SourceExecution.compileTyped_log] at member
    apply cached entry
    rw [sameLog]
    obtain ⟨original, present, rfl⟩ := List.mem_map.mp member
    apply List.mem_map.mpr
    exact ⟨original, included (prepare_subset enough tables pool first pub fits context values nonce words present), rfl⟩
  have result := cached_program run.alpha run.beta run.flat run.result.2
    (MinimalScanRestore.run_invariant run run.good) (ByteDoubleHash.splitTable bound (by omega) tables.1)
    (SourceExecution.compileTyped enough tables.2 client) known
  simp only [SourceExecution.compileTyped] at result
  rw [SourceScanOrder.compiled_eval enough tables client, prepare_eval enough tables pool first pub fits context values nonce words
    ambient included run sameLog outside answers factored] at result
  exact result

/-- Public preparation followed by the public raw patched client is the
same restored block execution on the good branch. Both patch addresses and
cache readiness come from the actual previously executed candidate. -/
theorem post_run {Value : Type} (enough : 520 ≤ bound) (tables : FullTables bound)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound) (context : Context)
    (values : Middle × Middle) (nonce : SourceByteBounds.Nonce) (words : WordBlock)
    (ambient : OracleComp (SharedBaseQueries.RawSpec bound) Ambient)
    (included : rawLog tables (afterPreread enough pool first pub fits context values nonce) ⊆ rawLog tables ambient)
    (run : AllModeSelector.Run bound RunResult)
    (sameLog : run.result.1.2 = relabel (by omega : 32 ≤ bound) (rawLog tables ambient))
    (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
    (answers : AdaptiveBlocks.Answers Fields)
    (factored : run.flat = PrefixCounting.flat bound pool first pub fits outside answers)
    (client : OracleComp (SharedBaseQueries.RawSpec bound) Value)
    (good : (PrefixCounting.observation run.alpha run.beta
      (PrefixCounting.flat bound pool first pub fits outside (Function.update answers
        (label bound enough pool first pub fits outside context values nonce) words))
      (SourceExecution.compileTyped enough tables.2 client)
      (RestoredPostCache.restore run.alpha run.beta
        (PrefixCounting.flat bound pool first pub fits outside (Function.update answers
          (label bound enough pool first pub fits outside context values nonce) words)) (capture run.result.2))).2.failed = false) :
    let actual := (simulateQ (answer run.alpha run.beta run.flat)
      (SourceExecution.compileTyped enough tables.2
        (PublicWitnessPrograms.post enough pool first pub fits context values nonce words client))).run run.result.2
    let restored := (simulateQ (answer run.alpha run.beta
      (PrefixCounting.flat bound pool first pub fits outside (Function.update answers
        (label bound enough pool first pub fits outside context values nonce) words)))
      (SourceExecution.compileTyped enough tables.2 client)).run
      (RestoredPostCache.restore run.alpha run.beta
        (PrefixCounting.flat bound pool first pub fits outside (Function.update answers
          (label bound enough pool first pub fits outside context values nonce) words)) (capture run.result.2))
    (actual.1, capture actual.2) = (restored.1, capture restored.2) := by
  have preparation := prepare_run enough tables pool first pub fits context values nonce words
    ambient included run sameLog outside answers factored
  obtain ⟨hidden, annotated, _⟩ := MinimalScanAnnotations.afterPreread_annotation enough tables pool first pub fits
    context values nonce ambient included run sameLog outside answers factored
  have fullIncluded : CausalErasure.full (MinimalScanAnnotations.candidate enough pool first pub fits run.alpha
      outside context values nonce hidden) ⊆ run.result.1.2 := by
    rw [annotated, sameLog]
    intro entry member
    obtain ⟨original, present, rfl⟩ := List.mem_map.mp member
    exact List.mem_map.mpr ⟨original, included present, rfl⟩
  have ready := ReleasedScanRestore.candidate_ready enough pool first pub fits outside context values nonce hidden run fullIncluded
  have result := PublicPatchRouting.restored_block enough tables.2 run.alpha run.beta pool first pub fits outside answers
    (label bound enough pool first pub fits outside context values nonce) words client run.result.2
    (by rw [← factored]; exact run.consistent) (MinimalScanRestore.run_invariant run)
    (fun gate => (ready gate).1) (fun gate => (ready gate).2) good
  dsimp only at result ⊢
  simp only [PublicWitnessPrograms.post, SourceExecution.compileTyped_bind, simulateQ_bind,
    StateT.run_bind, preparation]
  dsimp only [Bind.bind, Id.instMonad]
  simpa only [← factored] using result

/-- A supplied dummy prefix gives the required actual receipts for each
visited position, including the independently offered final position. -/
theorem source_prepared (enough : 520 ≤ bound) (tables : FullTables bound)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound) (context : Context)
    (values : Middle × Middle) (nonces : List SourceByteBounds.Nonce)
    (nonce : SourceByteBounds.Nonce) (present : nonce ∈ nonces) (words : WordBlock)
    (ambient : OracleComp (SharedBaseQueries.RawSpec bound) Ambient)
    (included : rawLog tables (DummyPrefix.source enough pool first pub fits context values nonces) ⊆ rawLog tables ambient)
    (run : AllModeSelector.Run bound RunResult)
    (sameLog : run.result.1.2 = relabel (by omega : 32 ≤ bound) (rawLog tables ambient))
    (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
    (answers : AdaptiveBlocks.Answers Fields)
    (factored : run.flat = PrefixCounting.flat bound pool first pub fits outside answers) :
    PublicWitnessPrograms.prepared enough pool first pub fits context values nonce words (liftFull tables) =
      PublicPatchRouting.patch run.alpha (fun gate => CanonicalBlocks.input bound pool first pub fits
        (label bound enough pool first pub fits outside context values nonce, gate)) words := by
  apply prepared_eq enough tables pool first pub fits context values nonce words ambient _
    run sameLog outside answers factored
  intro entry member
  apply included
  rw [DummyPrefix.source_rawLog]
  exact List.mem_flatMap.mpr ⟨nonce, present, member⟩

theorem offered_mem {count : Nat} (schedule : Fin count → SourceByteBounds.Nonce) (index : Fin count) :
    schedule index ∈ DummyOfferedWitness.noncePrefix schedule index := by
  apply List.mem_iff_getElem.mpr
  refine ⟨index.val, ?_, ?_⟩
  · simp only [DummyOfferedWitness.noncePrefix, List.length_take, List.length_ofFn]
    omega
  · simp only [DummyOfferedWitness.noncePrefix, List.getElem_take, List.getElem_ofFn]

end PQSBImprove.Security.PublicPatchPreparation
