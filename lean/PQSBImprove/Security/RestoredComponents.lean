/- Actual component receipt pairs survive programming their own canonical
block, outside the original same-log prediction/collision events. This
includes exactly32-byte H2/H2 components. An owner at the original inner
input gives a causal cycle; an owner at its first reply gives a logged raw
collision. Thus no generic identification of raw32 inputs with flat outer
cells, independence assumption, or deletion of causal timestamps is used. -/
import PQSBImprove.Security.MinimalScanRestore

namespace PQSBImprove.Security.RestoredComponents
open scoped Classical
open OracleComp OracleSpec LazyDoubleHash DeferredPrivateTables RoutingSafety
open TypedHashChain ByteDoubleHash CausalByteHistory Selection Sighash Sighash.CanonicalFields

section Generic
variable {Outer Middle : Type}

/-- A retained second-layer cell changes only if its actual owner changes
value. An unowned cell remains the same beta reply. -/
theorem second_stable (alpha : Outer → Middle) (beta : Middle → Middle)
    (left right : Outer → Middle) (cache : Cache Outer Middle)
    (coherent : cache.Coherent) (valid : Consistent alpha beta left cache)
    (input value : Middle) (known : cache.second input = some value)
    (agrees : ∀ outer, cache.owner input = some outer → left outer = right outer) :
    (RestoredPostCache.restore alpha beta right (capture cache)).raw (.inr input) = some value := by
  have old := InnerSelector.cached_reply alpha beta left cache coherent valid input value known
  have reply : InnerSelector.reply beta right cache.owner input = value := by
    rw [← old]
    cases owned : cache.owner input with
    | none => simp only [InnerSelector.reply, owned]
    | some outer => simpa only [InnerSelector.reply, owned] using (agrees outer owned).symm
  change (if (cache.second input).isSome then some (InnerSelector.reply beta right cache.owner input) else none) = _
  rw [known, Option.isSome_some, ite_eq_left rfl, reply]

end Generic

variable {bound : Nat} {Result : Type}

/-- Both actual raw receipts of a component remain intact after changing
only the named block. Its final digest is an actual field of every target
preimage; the prediction and collision tests use the complete original log. -/
theorem digest_retained (enough : 32 ≤ bound) (run : AllModeSelector.Run bound Result)
    (targets : Fin 9 → Outside32 bound) (right : Outside32 bound → Middle)
    (outside : ∀ outer, (∀ gate, outer ≠ targets gate) → run.flat outer = right outer)
    (input : Outside32 bound ⊕ Middle) (middle digest : Middle)
    (first : (⟨input, middle⟩ : Sigma (splitSpec bound)) ∈ run.result.1.2)
    (second : (⟨Sum.inr middle, digest⟩ : Sigma (splitSpec bound)) ∈ run.result.1.2)
    (embedded : ∀ gate, contains enough (.inl (targets gate)) digest)
    (noPrediction : ¬ CausalAliases.Prediction (contains enough) run.result.1.2)
    (noCollision : ¬ CausalAliases.Collision run.result.1.2) :
    let restored := RestoredPostCache.restore run.alpha run.beta right (capture run.result.2)
    restored.raw input = some middle ∧ restored.raw (.inr middle) = some digest := by
  have cached := CausalAliases.actual_cached run.flat run.client run.result run.supported run.good
  have coherent := MinimalScanRestore.run_invariant run run.good
  have firstKnown := cached _ first
  have secondKnown : run.result.2.second middle = some digest := cached _ second
  cases input with
  | inl outer =>
    change run.result.2.first outer = some middle at firstKnown
    have free : ∀ gate, outer ≠ targets gate := by
      intro gate same
      apply noPrediction
      apply CausalAliases.cycle_two (contains enough) run.result.2 run.result.1.2 cached
        (.inl outer) (.inr middle) middle digest first second (contains_inner enough middle)
      simpa only [same] using embedded gate
    have selected : run.alpha outer = middle := run.consistent.first outer middle firstKnown
    have owned := (coherent.inverse outer middle).mp firstKnown
    constructor
    · rw [← selected]
      apply MinimalScanRestore.first_retained
      simpa only [selected] using firstKnown
    · apply second_stable run.alpha run.beta run.flat right run.result.2 coherent run.consistent middle digest secondKnown
      intro owner selectedOwner
      have equal : owner = outer := Option.some.inj (selectedOwner.symm.trans owned)
      subst owner
      exact outside outer free
  | inr original =>
    have firstOwnerFree : ∀ outer, run.result.2.owner original = some outer → ∀ gate, outer ≠ targets gate := by
      intro outer owned gate same
      apply noPrediction
      apply CausalAliases.original_owner_prediction run.flat run.client run.result run.supported run.good
        (contains enough) (contains_inner enough) outer original middle digest owned first second
      simpa only [same] using embedded gate
    have secondUnowned : run.result.2.owner middle = none := by
      cases owned : run.result.2.owner middle with
      | none => rfl
      | some outer => exact False.elim (noCollision (CausalAliases.reply_owner_collision run.flat run.client
          run.result run.supported run.good outer original middle digest owned first second))
    constructor
    · apply second_stable run.alpha run.beta run.flat right run.result.2 coherent run.consistent original middle firstKnown
      intro outer owned
      exact outside outer (firstOwnerFree outer owned)
    · apply second_stable run.alpha run.beta run.flat right run.result.2 coherent run.consistent middle digest secondKnown
      intro outer owned
      rw [secondUnowned] at owned
      cases owned

/-- Each opaque ALL aggregate is literally a contiguous field of every
canonical coordinate, regardless of the chosen gate script. -/
theorem field_embedded (enough : 32 ≤ bound) (pool : Bytecode.CommitmentPool)
    (first : Nat) (pub : Bytes) (fits : blockBound pool first pub ≤ bound)
    (fields : Fields) (digest : Middle)
    (field : digest = fields.prevouts ∨ digest = fields.sequences ∨ digest = fields.outputs) (gate : Fin 9) :
    contains enough (.inl (CanonicalBlocks.input bound pool first pub fits (fields, gate))) digest := by
  change (List.ofFn digest).IsInfix (bytes ((queryEquiv bound enough).symm (.inl _)))
  rw [← queryEquiv_outside bound enough, Equiv.symm_apply_apply, CanonicalBlocks.input_bytes]
  change (List.ofFn digest).IsInfix (message fields _ 1)
  apply List.infix_of_mem_flatten
  rcases field with rfl | rfl | rfl <;> simp

/-- Literal one-block programming, with bad events on the original raw
byte log rather than an erased or independently selected transcript. -/
theorem patch_retained (enough : 32 ≤ bound) (run : AllModeSelector.Run bound Result)
    (raw : QueryLog (byteSpec bound)) (sameLog : run.result.1.2 = relabel enough raw)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
    (answers : AdaptiveBlocks.Answers Fields)
    (factored : run.flat = PrefixCounting.flat bound pool first pub fits outside answers)
    (fields : Fields) (words : FixedQueries.AllWords)
    (input : Outside32 bound ⊕ Middle) (middle digest : Middle)
    (firstReceipt : (⟨input, middle⟩ : Sigma (splitSpec bound)) ∈ run.result.1.2)
    (secondReceipt : (⟨Sum.inr middle, digest⟩ : Sigma (splitSpec bound)) ∈ run.result.1.2)
    (field : digest = fields.prevouts ∨ digest = fields.sequences ∨ digest = fields.outputs)
    (noPrediction : ¬ PastInputPrediction.Prediction bytes raw)
    (noCollision : ¬ ObservedCompletion.RawCollision raw) :
    let restored := RestoredPostCache.restore run.alpha run.beta
      (PrefixCounting.flat bound pool first pub fits outside (Function.update answers fields words)) (capture run.result.2)
    restored.raw input = some middle ∧ restored.raw (.inr middle) = some digest := by
  have stable : ∀ outer, (∀ gate, outer ≠ CanonicalBlocks.input bound pool first pub fits (fields, gate)) →
      run.flat outer = PrefixCounting.flat bound pool first pub fits outside (Function.update answers fields words) outer := by
    intro outer free
    rw [factored]
    exact (PrefixCounting.flat_update_outside bound pool first pub fits outside answers fields words outer free).symm
  have noPred : ¬ CausalAliases.Prediction (contains enough) run.result.1.2 := by
    intro bad
    rw [sameLog] at bad
    exact noPrediction (prediction_unlabel enough raw bad)
  have noColl : ¬ CausalAliases.Collision run.result.1.2 := by
    intro bad
    rw [sameLog] at bad
    exact noCollision (collision_unlabel enough raw bad)
  exact digest_retained enough run (fun gate => CanonicalBlocks.input bound pool first pub fits (fields, gate)) _
    stable input middle digest firstReceipt secondReceipt
    (field_embedded enough pool first pub fits fields digest field) noPred noColl

/-- A component selected from the finite actual receipt closure provides
both protected cache entries. This covers an arbitrary bounded component
input, including an exact32-byte output serialization. -/
theorem history_patch_retained (enough : 32 ≤ bound) (run : AllModeSelector.Run bound Result)
    (raw : QueryLog (byteSpec bound)) (sameLog : run.result.1.2 = relabel enough raw)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
    (answers : AdaptiveBlocks.Answers Fields)
    (factored : run.flat = PrefixCounting.flat bound pool first pub fits outside answers)
    (fields : Fields) (words : FixedQueries.AllWords) (input : Bytes) (digest : Middle)
    (known : (input, digest) ∈ ObservedCompletion.history enough raw)
    (field : digest = fields.prevouts ∨ digest = fields.sequences ∨ digest = fields.outputs)
    (noPrediction : ¬ PastInputPrediction.Prediction bytes raw)
    (noCollision : ¬ ObservedCompletion.RawCollision raw) :
    let restored := RestoredPostCache.restore run.alpha run.beta
      (PrefixCounting.flat bound pool first pub fits outside (Function.update answers fields words)) (capture run.result.2)
    ∃ address middle, bytes address = input ∧
      restored.raw (queryEquiv bound enough address) = some middle ∧ restored.raw (.inr middle) = some digest := by
  obtain ⟨address, middle, sameInput, firstReceipt, secondReceipt⟩ :=
    (ObservedCompletion.history_member_iff enough raw input digest).mp known
  have firstMapped : (⟨queryEquiv bound enough address, middle⟩ : Sigma (splitSpec bound)) ∈ run.result.1.2 := by
    rw [sameLog]
    exact List.mem_map.mpr ⟨⟨address, middle⟩, firstReceipt, rfl⟩
  have secondMapped : (⟨Sum.inr middle, digest⟩ : Sigma (splitSpec bound)) ∈ run.result.1.2 := by
    rw [sameLog]
    apply List.mem_map.mpr
    refine ⟨⟨encoded enough middle, digest⟩, secondReceipt, ?_⟩
    exact congrArg (fun query => (⟨query, digest⟩ : Sigma (splitSpec bound)))
      (queryEquiv_encoded bound enough middle)
  exact ⟨address, middle, sameInput, patch_retained enough run raw sameLog pool first pub fits outside answers
    factored fields words _ middle digest firstMapped secondMapped field noPrediction noCollision⟩

/-- The post verifier's recovered algorithm keeps the actual component
value after own-block programming, without reissuing its two SHA calls. -/
theorem recovered_component {PostResult : Type} (enough : 32 ≤ bound)
    (run : AllModeSelector.Run bound Result)
    (raw : QueryLog (byteSpec bound)) (sameLog : run.result.1.2 = relabel enough raw)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
    (answers : AdaptiveBlocks.Answers Fields)
    (factored : run.flat = PrefixCounting.flat bound pool first pub fits outside answers)
    (fields : Fields) (words : FixedQueries.AllWords) (input : Bytes) (digest : Middle)
    (known : (input, digest) ∈ ObservedCompletion.history enough raw)
    (field : digest = fields.prevouts ∨ digest = fields.sequences ∨ digest = fields.outputs)
    (noPrediction : ¬ PastInputPrediction.Prediction bytes raw)
    (noCollision : ¬ ObservedCompletion.RawCollision raw)
    (post : OracleComp (splitSpec bound) PostResult) (ripemd : Bytes → Fin 20 → UInt8)
    (good : (PrefixCounting.observation run.alpha run.beta
      (PrefixCounting.flat bound pool first pub fits outside (Function.update answers fields words)) post
      (RestoredPostCache.restore run.alpha run.beta
        (PrefixCounting.flat bound pool first pub fits outside (Function.update answers fields words))
        (capture run.result.2))).2.failed = false) :
    let actual := PrefixCounting.observation run.alpha run.beta
      (PrefixCounting.flat bound pool first pub fits outside (Function.update answers fields words)) post
      (RestoredPostCache.restore run.alpha run.beta
        (PrefixCounting.flat bound pool first pub fits outside (Function.update answers fields words))
        (capture run.result.2))
    (CompletionExecution.algorithms (CompletionExecution.byteSource enough actual.2) ripemd).hash256 input = digest := by
  dsimp only
  obtain ⟨address, middle, sameInput, firstKnown, secondKnown⟩ :=
    history_patch_retained enough run raw sameLog pool first pub fits outside answers factored fields words
      input digest known field noPrediction noCollision
  let flat := PrefixCounting.flat bound pool first pub fits outside (Function.update answers fields words)
  let cache := RestoredPostCache.restore run.alpha run.beta flat (capture run.result.2)
  let actual := PrefixCounting.observation run.alpha run.beta flat post cache
  let source := CompletionExecution.byteSource enough actual.2
  let algorithms := CompletionExecution.algorithms source ripemd
  have valid : cache.Invariant := RestoredPostCache.invariant run.alpha run.beta flat run.result.2
    (MinimalScanRestore.run_invariant run) (RestoredPostCache.firstCompatible run.consistent)
  have compatible : FlatAgreement.Consistent flat cache :=
    (RestoredPostCache.consistent run.alpha run.beta flat (capture run.result.2)).flat
  have firstValue := RestoredPostCache.recovered_prior run.alpha run.beta flat post cache valid compatible
    zeroHash good _ _ firstKnown
  have secondValue := RestoredPostCache.recovered_prior run.alpha run.beta flat post cache valid compatible
    zeroHash good _ _ secondKnown
  have firstRaw : source address = middle := firstValue
  have secondRaw : source (encoded enough middle) = digest := by
    simpa only [source, CompletionExecution.byteSource, Function.comp_apply, queryEquiv_encoded] using secondValue
  have firstHash : algorithms.sha256 input = middle := by
    have same := CompletionExecution.algorithms_source source ripemd address
    rw [sameInput] at same
    exact same.symm.trans firstRaw
  have secondHash : algorithms.sha256 (List.ofFn middle) = digest := by
    have same := CompletionExecution.algorithms_source source ripemd (encoded enough middle)
    rw [bytes_encoded] at same
    exact same.symm.trans secondRaw
  change algorithms.sha256 (List.ofFn (algorithms.sha256 input)) = digest
  rw [firstHash]
  exact secondHash

end PQSBImprove.Security.RestoredComponents
