/- Retained scan receipts survive restoration under any canonical table.
Their first replies use unchanged alpha; their only second reply belongs
to the short sequence component, whose flat answer is outside the entire
canonical partition. Actual original good-cache coherence supplies that
ownership. A subsequent good post run therefore has one recovered source
agreeing with these receipts, without retaining rejected canonical words
or treating the hybrid prehistory as one consistent oracle execution. -/
import PQSBImprove.Security.MinimalScanReceipts
import PQSBImprove.Security.RestoredPostCache

namespace PQSBImprove.Security.MinimalScanRestore
open OracleComp OracleSpec LazyDoubleHash DeferredPrivateTables RoutingSafety
open TypedHashChain ByteDoubleHash Selection Sighash Sighash.CanonicalFields
open SourceScanOrder SourceComponentLocality

section Generic
variable {Outer Middle : Type}

theorem first_retained (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (cache : Cache Outer Middle) (outer : Outer) (known : cache.first outer = some (alpha outer)) :
    (RestoredPostCache.restore alpha beta flat (capture cache)).raw (.inl outer) = some (alpha outer) := by
  simp only [Cache.raw, Sum.elim_inl, RestoredPostCache.restore,
    capture, PostRouting.state, known, Option.isSome_some, ite_true]

/-- The actual first/second receipt pair fixes the owner. The new flat
answer at that owner determines the restored second reply exactly. -/
theorem second_retained (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (cache : Cache Outer Middle) (coherent : cache.Coherent) (outer : Outer) (old value : Middle)
    (first : cache.first outer = some (alpha outer)) (second : cache.second (alpha outer) = some old)
    (same : flat outer = value) :
    (RestoredPostCache.restore alpha beta flat (capture cache)).raw (.inr (alpha outer)) = some value := by
  have owned := (coherent.inverse outer (alpha outer)).mp first
  simp only [Cache.raw, Sum.elim_inr, RestoredPostCache.restore,
    capture, PostRouting.state, second, Option.isSome_some, ite_true, owned, same]

end Generic

variable {bound : Nat} {Result : Type}

theorem run_invariant (run : AllModeSelector.Run bound Result) : run.result.2.Invariant := by
  have execution := run.supported
  rw [LazyDoubleHashFlat.program, FlatAgreement.fixed_run] at execution
  exact (FlatAgreement.run_facts run.flat run.client.withQueryLog (empty (Outside32 bound) Middle)
    (empty_invariant _ _) (FlatAgreement.consistent_empty run.flat) run.result execution).1

/-- Every retained candidate receipt remains cached after arbitrary
canonical reprogramming with alpha and outside fixed. -/
theorem candidate_cached (enough : 520 ≤ bound) (pool : Bytecode.CommitmentPool)
    (first : Nat) (pub : Bytes) (fits : blockBound pool first pub ≤ bound)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
    (context : Context) (values : Middle × Middle) (nonce : SourceByteBounds.Nonce)
    (run : AllModeSelector.Run bound Result)
    (included : MinimalScanReceipts.candidate enough pool first pub fits run.alpha outside context values nonce ⊆ run.result.1.2)
    (beta : Middle → Middle) (answers : AdaptiveBlocks.Answers Fields) :
    ∀ entry ∈ MinimalScanReceipts.candidate enough pool first pub fits run.alpha outside context values nonce,
      (RestoredPostCache.restore run.alpha beta (PrefixCounting.flat bound pool first pub fits outside answers)
        (capture run.result.2)).raw entry.1 = some entry.2 := by
  have cached := CausalAliases.actual_cached run.flat run.client run.result run.supported run.good
  let sequence := sequenceInput enough nonce.1
  have firstSequence : run.result.2.first sequence = some (run.alpha sequence) := by
    apply cached ⟨.inl sequence, run.alpha sequence⟩
    apply included
    exact List.mem_append_left _ List.mem_cons_self
  have secondSequence : run.result.2.second (run.alpha sequence) =
      some (sequenceDigest bound enough pool first pub fits outside nonce.1) := by
    apply cached ⟨.inr (run.alpha sequence), sequenceDigest bound enough pool first pub fits outside nonce.1⟩
    apply included
    exact List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have flatSequence : PrefixCounting.flat bound pool first pub fits outside answers sequence =
      sequenceDigest bound enough pool first pub fits outside nonce.1 :=
    short_flat bound pool first pub fits outside answers (littleEndian 4 nonce.1.toNat)
      (by simpa only [littleEndian_length] using (show 4 ≤ bound by omega)) (by simp) (by simp)
  intro entry member
  rcases List.mem_append.mp member with head | tail
  · rcases List.mem_cons.mp head with rfl | second
    · exact first_retained run.alpha beta _ run.result.2 sequence firstSequence
    · have equal := List.mem_singleton.mp second
      subst entry
      exact second_retained run.alpha beta _ run.result.2 (run_invariant run run.good) sequence _ _
        firstSequence secondSequence flatSequence
  · obtain ⟨gate, rfl⟩ := List.mem_ofFn.mp tail
    apply first_retained
    exact cached _ (included (List.mem_append_right _ (List.mem_ofFn.mpr ⟨gate, rfl⟩)))

/-- The same recovered post source agrees with each retained scan receipt.
No raw post query is added to obtain this equality. -/
theorem candidate_recovered {PostResult : Type} (enough : 520 ≤ bound) (pool : Bytecode.CommitmentPool)
    (first : Nat) (pub : Bytes) (fits : blockBound pool first pub ≤ bound)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
    (context : Context) (values : Middle × Middle) (nonce : SourceByteBounds.Nonce)
    (run : AllModeSelector.Run bound Result)
    (included : MinimalScanReceipts.candidate enough pool first pub fits run.alpha outside context values nonce ⊆ run.result.1.2)
    (beta : Middle → Middle) (answers : AdaptiveBlocks.Answers Fields)
    (post : OracleComp (splitSpec bound) PostResult) (fallback : Middle)
    (good : (PrefixCounting.observation run.alpha beta (PrefixCounting.flat bound pool first pub fits outside answers)
      post (RestoredPostCache.restore run.alpha beta (PrefixCounting.flat bound pool first pub fits outside answers)
        (capture run.result.2))).2.failed = false) :
    let actual := PrefixCounting.observation run.alpha beta (PrefixCounting.flat bound pool first pub fits outside answers)
      post (RestoredPostCache.restore run.alpha beta (PrefixCounting.flat bound pool first pub fits outside answers)
        (capture run.result.2))
    ∀ entry ∈ MinimalScanReceipts.candidate enough pool first pub fits run.alpha outside context values nonce,
      CompletionExecution.recovered fallback actual.2 entry.1 = entry.2 := by
  dsimp only
  intro entry member
  apply RestoredPostCache.recovered_prior run.alpha beta _ post _
    (RestoredPostCache.invariant run.alpha beta _ run.result.2 (run_invariant run)
      (RestoredPostCache.firstCompatible run.consistent))
    (RestoredPostCache.consistent run.alpha beta _ (capture run.result.2)).flat fallback good
  exact candidate_cached enough pool first pub fits outside context values nonce run included beta answers entry member

/-- Any retained list of complete candidate records survives restoration;
this includes a released successful prefix and the whole exhausted scan. -/
theorem list_cached (enough : 520 ≤ bound) (pool : Bytecode.CommitmentPool)
    (first : Nat) (pub : Bytes) (fits : blockBound pool first pub ≤ bound)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
    (context : Context) (values : Middle × Middle) (nonces : List SourceByteBounds.Nonce)
    (run : AllModeSelector.Run bound Result)
    (included : nonces.flatMap (MinimalScanReceipts.candidate enough pool first pub fits run.alpha outside context values) ⊆ run.result.1.2)
    (beta : Middle → Middle) (answers : AdaptiveBlocks.Answers Fields) :
    ∀ entry ∈ nonces.flatMap (MinimalScanReceipts.candidate enough pool first pub fits run.alpha outside context values),
      (RestoredPostCache.restore run.alpha beta (PrefixCounting.flat bound pool first pub fits outside answers)
        (capture run.result.2)).raw entry.1 = some entry.2 := by
  intro entry member
  obtain ⟨nonce, present, localMember⟩ := List.mem_flatMap.mp member
  exact candidate_cached enough pool first pub fits outside context values nonce run
    (fun item known => included (List.mem_flatMap.mpr ⟨nonce, present, known⟩)) beta answers entry localMember

theorem list_recovered {PostResult : Type} (enough : 520 ≤ bound) (pool : Bytecode.CommitmentPool)
    (first : Nat) (pub : Bytes) (fits : blockBound pool first pub ≤ bound)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
    (context : Context) (values : Middle × Middle) (nonces : List SourceByteBounds.Nonce)
    (run : AllModeSelector.Run bound Result)
    (included : nonces.flatMap (MinimalScanReceipts.candidate enough pool first pub fits run.alpha outside context values) ⊆ run.result.1.2)
    (beta : Middle → Middle) (answers : AdaptiveBlocks.Answers Fields)
    (post : OracleComp (splitSpec bound) PostResult) (fallback : Middle)
    (good : (PrefixCounting.observation run.alpha beta (PrefixCounting.flat bound pool first pub fits outside answers)
      post (RestoredPostCache.restore run.alpha beta (PrefixCounting.flat bound pool first pub fits outside answers)
        (capture run.result.2))).2.failed = false) :
    let actual := PrefixCounting.observation run.alpha beta (PrefixCounting.flat bound pool first pub fits outside answers)
      post (RestoredPostCache.restore run.alpha beta (PrefixCounting.flat bound pool first pub fits outside answers)
        (capture run.result.2))
    ∀ entry ∈ nonces.flatMap (MinimalScanReceipts.candidate enough pool first pub fits run.alpha outside context values),
      CompletionExecution.recovered fallback actual.2 entry.1 = entry.2 := by
  dsimp only
  intro entry member
  obtain ⟨nonce, present, localMember⟩ := List.mem_flatMap.mp member
  exact candidate_recovered enough pool first pub fits outside context values nonce run
    (fun item known => included (List.mem_flatMap.mpr ⟨nonce, present, known⟩)) beta answers post fallback good entry localMember

/-- Pointwise receipt agreement suffices for deterministic digest-history
consistency. This statement deliberately makes no query-membership claim. -/
theorem history_consistent (enough : 32 ≤ bound) (source : Input bound → Middle)
    (raw : QueryLog (byteSpec bound)) (agrees : ∀ entry ∈ raw, source entry.1 = entry.2)
    (algorithms : Transaction.OracleSoundness.Algorithms)
    (sameSource : ∀ input, source input = algorithms.sha256 (bytes input)) :
    Sighash.ObservedContexts.Consistent algorithms.hash256 (ObservedCompletion.history enough raw) := by
  rintro ⟨input, value⟩ member
  obtain ⟨outer, middle, sameInput, first, second⟩ :=
    (ObservedCompletion.history_member_iff enough raw input value).mp member
  have firstReply := agrees _ first
  have secondReply := agrees _ second
  rw [sameSource, sameInput] at firstReply
  rw [sameSource, bytes_encoded] at secondReply
  change algorithms.sha256 (List.ofFn (algorithms.sha256 input)) = value
  rw [firstReply]
  exact secondReply

/-- Retained split receipts describe the same post source after byte
unlabeling. They need not have been reissued as new post queries. -/
theorem restored_history_consistent (enough : 32 ≤ bound) (cache : Cache (Outside32 bound) Middle)
    (retained : QueryLog (splitSpec bound))
    (agrees : ∀ entry ∈ retained, CompletionExecution.recovered zeroHash cache entry.1 = entry.2)
    (ripemd : Bytes → Fin 20 → UInt8) :
    Sighash.ObservedContexts.Consistent (CompletionExecution.algorithms
      (CompletionExecution.byteSource enough cache) ripemd).hash256
      (ObservedCompletion.history enough (CausalByteHistory.unlabel enough retained)) := by
  apply history_consistent enough (CompletionExecution.byteSource enough cache) _ _ _
    (CompletionExecution.algorithms_source _ ripemd)
  intro entry member
  obtain ⟨original, present, rfl⟩ := List.mem_map.mp member
  simpa only [CompletionExecution.byteSource, Function.comp_apply, Equiv.apply_symm_apply] using agrees original present

end PQSBImprove.Security.MinimalScanRestore
