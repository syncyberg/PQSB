/- Retain every receipt of the released signing attempt, whose nine words
are already part of the public release. Only rejected attempts' canonical
H2 receipts may be erased. Good-cache ownership and injective nonce labels
separate every erased address from the newly retained released addresses;
no uniformity is asserted for the programmed released block. -/
import PQSBImprove.Security.ScanAddressSeparation

namespace PQSBImprove.Security.ReleasedScanAnnotations
open OracleComp OracleSpec LazyDoubleHash Selection Sighash Sighash.CanonicalFields TypedHashChain
open ByteDoubleHash CausalErasure SourceScanOrder SourceComponentLocality

section Lists
variable {Index Entry : Type}

noncomputable def reveal [DecidableEq Index] (released : Option Index) (index : Index)
    (entries : List (Bool × Entry)) : List (Bool × Entry) :=
  if released = some index then ErasedPostRead.visible (full entries) else entries

theorem reveal_full [DecidableEq Index] (released : Option Index) (index : Index)
    (entries : List (Bool × Entry)) : full (reveal released index entries) = full entries := by
  unfold reveal
  split
  · simp only [full, ErasedPostRead.visible, List.map_map, Function.comp_def]
  · rfl

theorem reveal_kept [DecidableEq Index] (released : Option Index) (index : Index)
    (entries : List (Bool × Entry)) :
    kept (reveal released index entries) = if released = some index then full entries else kept entries := by
  unfold reveal
  split <;> simp_all only [ErasedPostRead.kept_visible]

theorem reveal_deleted [DecidableEq Index] (released : Option Index) (index : Index)
    (entries : List (Bool × Entry)) (entry : Entry)
    (deleted : (false, entry) ∈ reveal released index entries) :
    released ≠ some index ∧ (false, entry) ∈ entries := by
  unfold reveal at deleted
  split at deleted
  · exact False.elim (ErasedPostRead.no_deleted_visible _ _ deleted)
  · exact ⟨by assumption, deleted⟩

theorem reveal_retained [DecidableEq Index] (released : Option Index) (index : Index)
    (entries : List (Bool × Entry)) (entry : Entry)
    (retained : (true, entry) ∈ reveal released index entries) :
    (true, entry) ∈ entries ∨ (released = some index ∧ (false, entry) ∈ entries) := by
  unfold reveal at retained
  split at retained
  · rename_i selected
    obtain ⟨original, member, equal⟩ := List.mem_map.mp retained
    have same : original = entry := congrArg Prod.snd equal
    subst original
    obtain ⟨⟨mark, original⟩, member, equal⟩ := List.mem_map.mp member
    dsimp only at equal
    subst original
    cases mark with
    | false => exact Or.inr ⟨selected, member⟩
    | true => exact Or.inl member
  · exact Or.inl retained

theorem full_revealed [DecidableEq Index] (released : Option Index) (indices : List Index)
    (entries : Index → List (Bool × Entry)) :
    full (indices.flatMap (fun index => reveal released index (entries index))) =
      full (indices.flatMap entries) := by
  rw [MinimalScanAnnotations.full_flatMap, MinimalScanAnnotations.full_flatMap]
  exact List.flatMap_congr (fun index _ => reveal_full released index (entries index))

end Lists

variable {bound : Nat}
variable (enough : 520 ≤ bound) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound) (alpha : Outside32 bound → Middle)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
    (context : Context) (values : Middle × Middle)

/-- Each hidden annotation value is the value of the same actual flat
coordinate, proved from its two receipts in one supported good run. -/
theorem hidden_value {Result : Type} (nonce : SourceByteBounds.Nonce) (hidden : Fin 9 → Middle)
    (run : AllModeSelector.Run bound Result)
    (included : full (MinimalScanAnnotations.candidate enough pool first pub fits alpha outside context values nonce hidden)
      ⊆ run.result.1.2) (gate : Fin 9) :
    hidden gate = run.flat (CanonicalBlocks.input bound pool first pub fits
      (label bound enough pool first pub fits outside context values nonce, gate)) := by
  let input := CanonicalBlocks.input bound pool first pub fits
    (label bound enough pool first pub fits outside context values nonce, gate)
  apply Eq.symm
  apply FlatAgreement.logged_digest run.flat run.client run.result run.supported run.good input (alpha input) (hidden gate)
  · apply included
    exact List.mem_map.mpr ⟨_, ScanAddressSeparation.canonical_receipt enough pool first pub fits alpha outside
      context values nonce hidden gate, rfl⟩
  · apply included
    apply List.mem_map.mpr
    refine ⟨(false, ⟨Sum.inr (alpha input), hidden gate⟩), ?_, rfl⟩
    apply List.mem_append_right
    apply List.mem_flatten.mpr
    exact ⟨_, List.mem_ofFn.mpr ⟨gate, rfl⟩, List.mem_cons_of_mem _ List.mem_cons_self⟩

/-- For a released word block the revealed annotation contains no unknown
rejected reply. This is a deterministic receipt identity, not a fresh law. -/
theorem released_words {Result : Type} (nonce : SourceByteBounds.Nonce) (hidden : Fin 9 → Middle)
    (run : AllModeSelector.Run bound Result)
    (included : full (MinimalScanAnnotations.candidate enough pool first pub fits alpha outside context values nonce hidden)
      ⊆ run.result.1.2) (answers : AdaptiveBlocks.Answers Fields)
    (factored : run.flat = PrefixCounting.flat bound pool first pub fits outside answers)
    (word : Generator.SigningWordFibers.WordBlock)
    (released : answers (label bound enough pool first pub fits outside context values nonce) = word) :
    hidden = fun gate => CanonicalBlocks.responseEquiv.symm (word gate) := by
  funext gate
  rw [hidden_value enough pool first pub fits alpha outside context values nonce hidden run included gate,
    factored, PrefixCounting.flat_at, released]

/-- Promoting exactly the successful attempt cannot introduce an alias
with an erased attempt. Equal cached intermediate addresses force equal
canonical bytes, hence equal nonce positions under the stated injection. -/
theorem separate {Nonce : Type} [DecidableEq Nonce]
    (nonces : Nonce → SourceByteBounds.Nonce) (injective : Function.Injective nonces)
    (attempted : List Nonce) (released : Option Nonce) (hidden : Nonce → Fin 9 → Middle)
    (cache : Cache (Outside32 bound) Middle) (coherent : cache.Coherent)
    (cached : ∀ entry ∈ full (attempted.flatMap (fun n =>
      MinimalScanAnnotations.candidate enough pool first pub fits alpha outside context values (nonces n) (hidden n))),
      cache.raw entry.1 = some entry.2) :
    ∀ deleted, (false, deleted) ∈ attempted.flatMap (fun n => reveal released n
      (MinimalScanAnnotations.candidate enough pool first pub fits alpha outside context values (nonces n) (hidden n))) →
    ∀ retained, (true, retained) ∈ attempted.flatMap (fun n => reveal released n
      (MinimalScanAnnotations.candidate enough pool first pub fits alpha outside context values (nonces n) (hidden n))) →
      deleted.1 ≠ retained.1 := by
  intro deleted erased retained present same
  obtain ⟨n, nPresent, nErased⟩ := List.mem_flatMap.mp erased
  obtain ⟨nNotReleased, nErased⟩ := reveal_deleted released n _ deleted nErased
  obtain ⟨m, mPresent, mRetained⟩ := List.mem_flatMap.mp present
  rcases reveal_retained released m _ retained mRetained with retainedOriginal | ⟨mReleased, retainedHidden⟩
  · exact ScanAddressSeparation.separate enough pool first pub fits alpha outside context values nonces attempted hidden cache
      coherent cached deleted (List.mem_flatMap.mpr ⟨n, nPresent, nErased⟩) retained
      (List.mem_flatMap.mpr ⟨m, mPresent, retainedOriginal⟩) same
  · obtain ⟨leftGate, leftEq⟩ := MinimalScanAnnotations.candidate_deleted enough pool first pub fits alpha outside context values
      (nonces n) (hidden n) deleted nErased
    obtain ⟨rightGate, rightEq⟩ := MinimalScanAnnotations.candidate_deleted enough pool first pub fits alpha outside context values
      (nonces m) (hidden m) retained retainedHidden
    have assigned (index : Nonce) (member : index ∈ attempted) (gate : Fin 9) :
        cache.first (CanonicalBlocks.input bound pool first pub fits
          (label bound enough pool first pub fits outside context values (nonces index), gate)) =
        some (alpha (CanonicalBlocks.input bound pool first pub fits
          (label bound enough pool first pub fits outside context values (nonces index), gate))) := by
      apply cached ⟨Sum.inl (CanonicalBlocks.input bound pool first pub fits
        (label bound enough pool first pub fits outside context values (nonces index), gate)),
        alpha (CanonicalBlocks.input bound pool first pub fits
          (label bound enough pool first pub fits outside context values (nonces index), gate))⟩
      apply List.mem_map.mpr
      exact ⟨_, List.mem_flatMap.mpr ⟨index, member, ScanAddressSeparation.canonical_receipt enough pool first pub fits
        alpha outside context values (nonces index) (hidden index) gate⟩, rfl⟩
    have leftOwner := (coherent.inverse _ _).mp (assigned n nPresent leftGate)
    have rightOwner := (coherent.inverse _ _).mp (assigned m mPresent rightGate)
    rw [leftEq, rightEq] at same
    have sameAlpha := Sum.inr.inj same
    rw [sameAlpha] at leftOwner
    have sameInput := Option.some.inj (leftOwner.symm.trans rightOwner)
    have sameFields := congrArg Prod.fst (CanonicalBlocks.input_injective bound pool first pub fits sameInput)
    have sameNonce := label_injective bound enough pool first pub fits outside context values sameFields
    have sameIndex := injective sameNonce
    exact nNotReleased (mReleased.trans (congrArg some sameIndex.symm))

/-- After retaining the complete successful release, a deletion exception
is an actual post read of a rejected coordinate. Its window remains in the
strict earlier/current retained history. In particular the response is not
a programmed word of the successful released block. -/
theorem hidden_read {Nonce Result : Type} [DecidableEq Nonce]
    (nonces : Nonce → SourceByteBounds.Nonce) (injective : Function.Injective nonces)
    (attempted : List Nonce) (released : Option Nonce) (hidden : Nonce → Fin 9 → Middle)
    (run : AllModeSelector.Run bound Result) (pre post : QueryLog (splitSpec bound))
    (whole : run.result.1.2 = pre ++ full (attempted.flatMap (fun n =>
      MinimalScanAnnotations.candidate enough pool first pub fits alpha outside context values (nonces n) (hidden n))) ++ post)
    (contains : (Outside32 bound ⊕ Middle) → Middle → Prop)
    (prediction : HiddenPrediction contains (ErasedPostRead.visible pre ++ attempted.flatMap (fun n => reveal released n
      (MinimalScanAnnotations.candidate enough pool first pub fits alpha outside context values (nonces n) (hidden n))) ++
      ErasedPostRead.visible post)) :
    ∃ n ∈ attempted, released ≠ some n ∧ ∃ gate : Fin 9, ∃ value before after,
      let input := CanonicalBlocks.input bound pool first pub fits
        (label bound enough pool first pub fits outside context values (nonces n), gate)
      post = before ++ ⟨Sum.inr (alpha input), value⟩ :: after ∧ run.flat input = value ∧
      (∀ entry ∈ pre ++ kept (attempted.flatMap (fun n => reveal released n
        (MinimalScanAnnotations.candidate enough pool first pub fits alpha outside context values (nonces n) (hidden n)))) ++ before,
        entry.1 ≠ Sum.inr (alpha input)) ∧
      ∃ prior ∈ pre ++ kept (attempted.flatMap (fun n => reveal released n
        (MinimalScanAnnotations.candidate enough pool first pub fits alpha outside context values (nonces n) (hidden n)))) ++ before ++
          [⟨Sum.inr (alpha input), value⟩], contains prior.1 value := by
  let original := attempted.flatMap (fun n => MinimalScanAnnotations.candidate enough pool first pub fits alpha outside
    context values (nonces n) (hidden n))
  let marked := attempted.flatMap (fun n => reveal released n (MinimalScanAnnotations.candidate enough pool first pub fits
    alpha outside context values (nonces n) (hidden n)))
  have included : full original ⊆ run.result.1.2 := by
    rw [whole]
    intro entry member
    exact List.mem_append_left _ (List.mem_append_right _ member)
  have cached : ∀ entry ∈ full original, run.result.2.raw entry.1 = some entry.2 := by
    intro entry member
    exact CausalAliases.actual_cached run.flat run.client run.result run.supported run.good entry (included member)
  have distinct := separate enough pool first pub fits alpha outside context values nonces injective attempted released hidden
    run.result.2 (MinimalScanRestore.run_invariant run run.good) cached
  obtain ⟨query, value, before, after, postSplit, fresh, deleted, prior, priorMem, embedded⟩ :=
    ErasedPostRead.hidden_post contains pre post marked distinct prediction
  obtain ⟨n, member, localDeleted⟩ := List.mem_flatMap.mp deleted
  obtain ⟨notReleased, localDeleted⟩ := reveal_deleted released n _ (⟨query, value⟩ : Sigma (splitSpec bound)) localDeleted
  obtain ⟨gate, equal⟩ := MinimalScanAnnotations.candidate_deleted enough pool first pub fits alpha outside context values
    (nonces n) (hidden n) ⟨query, value⟩ localDeleted
  have queryEq := congrArg Sigma.fst equal
  dsimp only at queryEq
  subst query
  let input := CanonicalBlocks.input bound pool first pub fits
    (label bound enough pool first pub fits outside context values (nonces n), gate)
  have assigned : (⟨Sum.inl input, alpha input⟩ : Sigma (splitSpec bound)) ∈ run.result.1.2 := by
    apply included
    apply List.mem_map.mpr
    exact ⟨_, List.mem_flatMap.mpr ⟨n, member, ScanAddressSeparation.canonical_receipt enough pool first pub fits alpha outside
      context values (nonces n) (hidden n) gate⟩, rfl⟩
  have replied : (⟨Sum.inr (alpha input), value⟩ : Sigma (splitSpec bound)) ∈ run.result.1.2 := by
    rw [whole]
    apply List.mem_append_right
    rw [postSplit]
    exact List.mem_append_right _ List.mem_cons_self
  have valueEq := FlatAgreement.logged_digest run.flat run.client run.result run.supported run.good
    input (alpha input) value assigned replied
  exact ⟨n, member, notReleased, gate, value, before, after, postSplit, valueEq, fresh, prior, priorMem, embedded⟩

end PQSBImprove.Security.ReleasedScanAnnotations
