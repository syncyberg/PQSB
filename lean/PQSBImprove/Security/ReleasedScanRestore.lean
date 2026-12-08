/- Restore the complete public successful attempt alongside the minimal
rejected-attempt history. Actual original receipt pairs determine owners;
the programmed released words determine the restored second replies.
No rejected canonical response is retained or treated as a post query. -/
import PQSBImprove.Security.ReleasedScanAnnotations

namespace PQSBImprove.Security.ReleasedScanRestore
open OracleComp OracleSpec LazyDoubleHash DeferredPrivateTables RoutingSafety
open TypedHashChain ByteDoubleHash Selection Sighash Sighash.CanonicalFields
open SourceScanOrder SourceComponentLocality CausalErasure

variable {bound : Nat} {Result : Type}

noncomputable local instance : DecidableEq Fields := Classical.decEq Fields

theorem hidden_receipt (enough : 520 ≤ bound) (pool : Bytecode.CommitmentPool)
    (first : Nat) (pub : Bytes) (fits : blockBound pool first pub ≤ bound)
    (alpha : Outside32 bound → Middle)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
    (context : Context) (values : Middle × Middle) (nonce : SourceByteBounds.Nonce)
    (hidden : Fin 9 → Middle) (gate : Fin 9) :
    (false, (⟨Sum.inr (alpha (CanonicalBlocks.input bound pool first pub fits
      (label bound enough pool first pub fits outside context values nonce, gate))), hidden gate⟩ : Sigma (splitSpec bound))) ∈
      MinimalScanAnnotations.candidate enough pool first pub fits alpha outside context values nonce hidden := by
  apply List.mem_append_right
  apply List.mem_flatten.mpr
  exact ⟨_, List.mem_ofFn.mpr ⟨gate, rfl⟩, List.mem_cons_of_mem _ List.mem_cons_self⟩

/-- Both physical SHA calls of each selected canonical digest are already
cached before interception. This discharges the local-patch readiness
interface without reissuing any query or exposing a rejected reply. -/
theorem candidate_ready (enough : 520 ≤ bound) (pool : Bytecode.CommitmentPool)
    (first : Nat) (pub : Bytes) (fits : blockBound pool first pub ≤ bound)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
    (context : Context) (values : Middle × Middle) (nonce : SourceByteBounds.Nonce)
    (hidden : Fin 9 → Middle) (run : AllModeSelector.Run bound Result)
    (included : full (MinimalScanAnnotations.candidate enough pool first pub fits run.alpha outside context values nonce hidden)
      ⊆ run.result.1.2) (gate : Fin 9) :
    let input := CanonicalBlocks.input bound pool first pub fits
      (label bound enough pool first pub fits outside context values nonce, gate)
    run.result.2.first input = some (run.alpha input) ∧
      (run.result.2.second (run.alpha input)).isSome = true := by
  dsimp only
  have cached := CausalAliases.actual_cached run.flat run.client run.result run.supported run.good
  constructor
  · apply cached ⟨Sum.inl (CanonicalBlocks.input bound pool first pub fits
      (label bound enough pool first pub fits outside context values nonce, gate)),
      run.alpha (CanonicalBlocks.input bound pool first pub fits
        (label bound enough pool first pub fits outside context values nonce, gate))⟩
    apply included
    exact List.mem_map.mpr ⟨_, ScanAddressSeparation.canonical_receipt enough pool first pub fits run.alpha outside
      context values nonce hidden gate, rfl⟩
  · have known := cached _ (included (List.mem_map.mpr ⟨_,
      hidden_receipt enough pool first pub fits run.alpha outside context values nonce hidden gate, rfl⟩))
    change run.result.2.second _ = some (hidden gate) at known
    rw [known]
    rfl

/-- The old complete candidate is used only to prove receipt presence.
The new second replies are the explicitly programmed public block. -/
theorem candidate_cached (enough : 520 ≤ bound) (pool : Bytecode.CommitmentPool)
    (first : Nat) (pub : Bytes) (fits : blockBound pool first pub ≤ bound)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
    (context : Context) (values : Middle × Middle) (nonce : SourceByteBounds.Nonce)
    (old : Fin 9 → Middle) (run : AllModeSelector.Run bound Result)
    (included : full (MinimalScanAnnotations.candidate enough pool first pub fits run.alpha outside context values nonce old)
      ⊆ run.result.1.2)
    (beta : Middle → Middle) (answers : AdaptiveBlocks.Answers Fields)
    (words : Generator.SigningWordFibers.WordBlock)
    (programmed : answers (label bound enough pool first pub fits outside context values nonce) = words) :
    ∀ entry ∈ full (MinimalScanAnnotations.candidate enough pool first pub fits run.alpha outside context values nonce
      (fun gate => CanonicalBlocks.responseEquiv.symm (words gate))),
      (RestoredPostCache.restore run.alpha beta (PrefixCounting.flat bound pool first pub fits outside answers)
        (capture run.result.2)).raw entry.1 = some entry.2 := by
  have cached := CausalAliases.actual_cached run.flat run.client run.result run.supported run.good
  have minimal : MinimalScanReceipts.candidate enough pool first pub fits run.alpha outside context values nonce ⊆ run.result.1.2 := by
    rw [← MinimalScanAnnotations.candidate_kept enough pool first pub fits run.alpha outside context values nonce old]
    intro entry member
    exact included (List.mem_map.mpr ⟨(true, entry), (kept_member _ _).mp member, rfl⟩)
  intro entry member
  obtain ⟨⟨retain, stored⟩, present, same⟩ := List.mem_map.mp member
  dsimp only at same
  subst stored
  cases retain with
  | true =>
    have kept := (kept_member _ entry).mpr present
    rw [MinimalScanAnnotations.candidate_kept] at kept
    exact MinimalScanRestore.candidate_cached enough pool first pub fits outside context values nonce run minimal
      beta answers entry kept
  | false =>
    obtain ⟨gate, rfl⟩ := MinimalScanAnnotations.candidate_deleted enough pool first pub fits run.alpha outside
      context values nonce _ entry present
    let input := CanonicalBlocks.input bound pool first pub fits
      (label bound enough pool first pub fits outside context values nonce, gate)
    apply MinimalScanRestore.second_retained run.alpha beta _ run.result.2
      (MinimalScanRestore.run_invariant run run.good) input (old gate)
    · apply cached ⟨Sum.inl input, run.alpha input⟩
      apply included
      exact List.mem_map.mpr ⟨_, ScanAddressSeparation.canonical_receipt enough pool first pub fits run.alpha outside
        context values nonce old gate, rfl⟩
    · apply cached ⟨Sum.inr (run.alpha input), old gate⟩
      apply included
      exact List.mem_map.mpr ⟨_, hidden_receipt enough pool first pub fits run.alpha outside context values nonce old gate, rfl⟩
    · rw [PrefixCounting.flat_at, programmed]

/-- The one post-only recovered source agrees with every public successful
candidate receipt. These are cached prefix facts, not extra post queries. -/
theorem candidate_recovered {PostResult : Type} (enough : 520 ≤ bound) (pool : Bytecode.CommitmentPool)
    (first : Nat) (pub : Bytes) (fits : blockBound pool first pub ≤ bound)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
    (context : Context) (values : Middle × Middle) (nonce : SourceByteBounds.Nonce)
    (old : Fin 9 → Middle) (run : AllModeSelector.Run bound Result)
    (included : full (MinimalScanAnnotations.candidate enough pool first pub fits run.alpha outside context values nonce old)
      ⊆ run.result.1.2)
    (beta : Middle → Middle) (answers : AdaptiveBlocks.Answers Fields)
    (words : Generator.SigningWordFibers.WordBlock)
    (programmed : answers (label bound enough pool first pub fits outside context values nonce) = words)
    (post : OracleComp (splitSpec bound) PostResult) (fallback : Middle)
    (good : (PrefixCounting.observation run.alpha beta (PrefixCounting.flat bound pool first pub fits outside answers)
      post (RestoredPostCache.restore run.alpha beta (PrefixCounting.flat bound pool first pub fits outside answers)
        (capture run.result.2))).2.failed = false) :
    let actual := PrefixCounting.observation run.alpha beta (PrefixCounting.flat bound pool first pub fits outside answers)
      post (RestoredPostCache.restore run.alpha beta (PrefixCounting.flat bound pool first pub fits outside answers)
        (capture run.result.2))
    ∀ entry ∈ full (MinimalScanAnnotations.candidate enough pool first pub fits run.alpha outside context values nonce
      (fun gate => CanonicalBlocks.responseEquiv.symm (words gate))),
      CompletionExecution.recovered fallback actual.2 entry.1 = entry.2 := by
  dsimp only
  intro entry member
  apply RestoredPostCache.recovered_prior run.alpha beta _ post _
    (RestoredPostCache.invariant run.alpha beta _ run.result.2 (MinimalScanRestore.run_invariant run)
      (RestoredPostCache.firstCompatible run.consistent))
    (RestoredPostCache.consistent run.alpha beta _ (capture run.result.2)).flat fallback good
  exact candidate_cached enough pool first pub fits outside context values nonce old run included beta answers words programmed entry member

section List
variable {Nonce : Type} [DecidableEq Nonce]
    (enough : 520 ≤ bound) (pool : Bytecode.CommitmentPool)
    (first : Nat) (pub : Bytes) (fits : blockBound pool first pub ≤ bound)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
    (context : Context) (values : Middle × Middle) (nonces : Nonce → SourceByteBounds.Nonce)
    (attempted : List Nonce) (released : Option Nonce) (hidden : Nonce → Fin 9 → Middle)
    (run : AllModeSelector.Run bound Result)
    (included : full (attempted.flatMap (fun n => MinimalScanAnnotations.candidate enough pool first pub fits
      run.alpha outside context values (nonces n) (hidden n))) ⊆ run.result.1.2)
    (original : AdaptiveBlocks.Answers Fields)
    (factored : run.flat = PrefixCounting.flat bound pool first pub fits outside original)
    (beta : Middle → Middle) (answers : AdaptiveBlocks.Answers Fields)
    (same : ∀ n, released = some n → answers (label bound enough pool first pub fits outside context values (nonces n)) =
      original (label bound enough pool first pub fits outside context values (nonces n)))

include included factored same in
/-- Every rejected attempt contributes only its minimal eleven receipts;
the released attempt contributes all twenty actual receipts. -/
theorem list_cached :
    ∀ entry ∈ kept (attempted.flatMap (fun n => ReleasedScanAnnotations.reveal released n
      (MinimalScanAnnotations.candidate enough pool first pub fits run.alpha outside context values (nonces n) (hidden n)))),
      (RestoredPostCache.restore run.alpha beta (PrefixCounting.flat bound pool first pub fits outside answers)
        (capture run.result.2)).raw entry.1 = some entry.2 := by
  rw [MinimalScanAnnotations.kept_flatMap]
  intro entry member
  obtain ⟨n, visited, retained⟩ := List.mem_flatMap.mp member
  have localIncluded : full (MinimalScanAnnotations.candidate enough pool first pub fits run.alpha outside
      context values (nonces n) (hidden n)) ⊆ run.result.1.2 := by
    intro item present
    apply included
    rw [MinimalScanAnnotations.full_flatMap]
    exact List.mem_flatMap.mpr ⟨n, visited, present⟩
  rw [ReleasedScanAnnotations.reveal_kept] at retained
  by_cases selected : released = some n
  · rw [ite_eq_left selected] at retained
    have actualWords := ReleasedScanAnnotations.released_words enough pool first pub fits run.alpha outside context values
      (nonces n) (hidden n) run localIncluded original factored
      (original (label bound enough pool first pub fits outside context values (nonces n))) rfl
    rw [actualWords] at retained
    exact candidate_cached enough pool first pub fits outside context values (nonces n) (hidden n) run localIncluded
      beta answers _ (same n selected) entry retained
  · rw [ite_eq_right selected, MinimalScanAnnotations.candidate_kept] at retained
    apply MinimalScanRestore.candidate_cached enough pool first pub fits outside context values (nonces n) run _
      beta answers entry retained
    rw [← MinimalScanAnnotations.candidate_kept enough pool first pub fits run.alpha outside context values (nonces n) (hidden n)]
    intro item member
    exact localIncluded (List.mem_map.mpr ⟨(true, item), (kept_member _ _).mp member, rfl⟩)

include included factored same in
/-- One recovered post source describes the entire promoted retained scan,
including exhaustion when the released index is absent. -/
theorem list_recovered {PostResult : Type}
    (post : OracleComp (splitSpec bound) PostResult) (fallback : Middle)
    (good : (PrefixCounting.observation run.alpha beta (PrefixCounting.flat bound pool first pub fits outside answers)
      post (RestoredPostCache.restore run.alpha beta (PrefixCounting.flat bound pool first pub fits outside answers)
        (capture run.result.2))).2.failed = false) :
    let actual := PrefixCounting.observation run.alpha beta (PrefixCounting.flat bound pool first pub fits outside answers)
      post (RestoredPostCache.restore run.alpha beta (PrefixCounting.flat bound pool first pub fits outside answers)
        (capture run.result.2))
    ∀ entry ∈ kept (attempted.flatMap (fun n => ReleasedScanAnnotations.reveal released n
      (MinimalScanAnnotations.candidate enough pool first pub fits run.alpha outside context values (nonces n) (hidden n)))),
      CompletionExecution.recovered fallback actual.2 entry.1 = entry.2 := by
  dsimp only
  intro entry member
  apply RestoredPostCache.recovered_prior run.alpha beta _ post _
    (RestoredPostCache.invariant run.alpha beta _ run.result.2 (MinimalScanRestore.run_invariant run)
      (RestoredPostCache.firstCompatible run.consistent))
    (RestoredPostCache.consistent run.alpha beta _ (capture run.result.2)).flat fallback good
  exact list_cached enough pool first pub fits outside context values nonces attempted released hidden run included
    original factored beta answers same entry member

end List

/-- The literal accepted-cell patch discharges agreement at the released
coordinate using the observed actual word block. Other cells are arbitrary. -/
theorem patched_list_cached {Nonce : Type} [DecidableEq Nonce]
    (enough : 520 ≤ bound) (pool : Bytecode.CommitmentPool)
    (first : Nat) (pub : Bytes) (fits : blockBound pool first pub ≤ bound)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
    (context : Context) (values : Middle × Middle) (nonces : Nonce → SourceByteBounds.Nonce)
    (attempted : List Nonce) (selected : Nonce) (hidden : Nonce → Fin 9 → Middle)
    (run : AllModeSelector.Run bound Result)
    (included : full (attempted.flatMap (fun n => MinimalScanAnnotations.candidate enough pool first pub fits
      run.alpha outside context values (nonces n) (hidden n))) ⊆ run.result.1.2)
    (original : AdaptiveBlocks.Answers Fields)
    (factored : run.flat = PrefixCounting.flat bound pool first pub fits outside original)
    (beta : Middle → Middle) (background : AdaptiveBlocks.Answers Fields)
    (words : Generator.SigningWordFibers.WordBlock)
    (returned : original (label bound enough pool first pub fits outside context values (nonces selected)) = words) :
    let answers := Function.update background
      (label bound enough pool first pub fits outside context values (nonces selected)) words
    ∀ entry ∈ kept (attempted.flatMap (fun n => ReleasedScanAnnotations.reveal (some selected) n
      (MinimalScanAnnotations.candidate enough pool first pub fits run.alpha outside context values (nonces n) (hidden n)))),
      (RestoredPostCache.restore run.alpha beta (PrefixCounting.flat bound pool first pub fits outside answers)
        (capture run.result.2)).raw entry.1 = some entry.2 := by
  classical
  dsimp only
  apply list_cached enough pool first pub fits outside context values nonces attempted (some selected) hidden run included
    original factored beta _
  intro n selectedEq
  have sameIndex := Option.some.inj selectedEq
  subst n
  simpa only [Function.update_self] using returned.symm

end PQSBImprove.Security.ReleasedScanRestore
