/- Good-cache coherence separates erased canonical H2 addresses from the
retained scan addresses. All canonical H1 assignments remain in the same
actual cache; the only retained H2 address belongs to a four-byte sequence
input. Equal intermediate addresses would force equal outer inputs, which
their byte lengths exclude. No global injectivity of SHA is assumed. -/
import PQSBImprove.Security.MinimalScanAnnotations
import PQSBImprove.Security.ErasedPostRead
import PQSBImprove.Security.MinimalScanRestore

namespace PQSBImprove.Security.ScanAddressSeparation
open OracleComp OracleSpec LazyDoubleHash Selection Sighash Sighash.CanonicalFields TypedHashChain
open ByteDoubleHash CausalErasure SourceScanOrder SourceComponentLocality

variable {bound : Nat}

theorem sequence_ne_canonical (enough : 520 ≤ bound) (pool : Bytecode.CommitmentPool)
    (first : Nat) (pub : Bytes) (fits : blockBound pool first pub ≤ bound)
    (sequence : UInt32) (fields : Fields) (gate : Fin 9) :
    sequenceInput enough sequence ≠ CanonicalBlocks.input bound pool first pub fits (fields, gate) := by
  intro same
  have length := congrArg (fun input : Outside32 bound => (bytes input.val).length) same
  simp only [sequenceInput, bytes_ofBytes, littleEndian_length, CanonicalBlocks.input_bytes] at length
  have minimum := block_min_length pool first pub fields gate
  omega

variable (enough : 520 ≤ bound) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound) (alpha : Outside32 bound → Middle)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
    (context : Context) (values : Middle × Middle)

theorem sequence_receipt (nonce : SourceByteBounds.Nonce) (hidden : Fin 9 → Middle) :
    (true, (⟨Sum.inl (sequenceInput enough nonce.1), alpha (sequenceInput enough nonce.1)⟩ : Sigma (splitSpec bound))) ∈
      MinimalScanAnnotations.candidate enough pool first pub fits alpha outside context values nonce hidden :=
  List.mem_append_left _ List.mem_cons_self

theorem canonical_receipt (nonce : SourceByteBounds.Nonce) (hidden : Fin 9 → Middle) (gate : Fin 9) :
    (true, (⟨Sum.inl (CanonicalBlocks.input bound pool first pub fits
      (label bound enough pool first pub fits outside context values nonce, gate)),
      alpha (CanonicalBlocks.input bound pool first pub fits
        (label bound enough pool first pub fits outside context values nonce, gate))⟩ : Sigma (splitSpec bound))) ∈
      MinimalScanAnnotations.candidate enough pool first pub fits alpha outside context values nonce hidden := by
  apply List.mem_append_right
  apply List.mem_flatten.mpr
  exact ⟨_, List.mem_ofFn.mpr ⟨gate, rfl⟩, List.mem_cons_self⟩

/-- Only actual cached first assignments are used to separate the two
classes of scan receipts; the complete alpha function need not be injective. -/
theorem separate {Nonce : Type} (nonces : Nonce → SourceByteBounds.Nonce) (attempted : List Nonce)
    (hidden : Nonce → Fin 9 → Middle) (cache : Cache (Outside32 bound) Middle) (coherent : cache.Coherent)
    (cached : ∀ entry ∈ full (attempted.flatMap (fun n =>
      MinimalScanAnnotations.candidate enough pool first pub fits alpha outside context values (nonces n) (hidden n))),
      cache.raw entry.1 = some entry.2) :
    ∀ deleted, (false, deleted) ∈ attempted.flatMap (fun n =>
      MinimalScanAnnotations.candidate enough pool first pub fits alpha outside context values (nonces n) (hidden n)) →
    ∀ retained, (true, retained) ∈ attempted.flatMap (fun n =>
      MinimalScanAnnotations.candidate enough pool first pub fits alpha outside context values (nonces n) (hidden n)) →
      deleted.1 ≠ retained.1 := by
  intro deleted erased retained present equal
  obtain ⟨n, nPresent, nErased⟩ := List.mem_flatMap.mp erased
  obtain ⟨m, mPresent, mRetained⟩ := List.mem_flatMap.mp present
  obtain ⟨gate, deletedEq⟩ := MinimalScanAnnotations.candidate_deleted enough pool first pub fits alpha outside context values
    (nonces n) (hidden n) deleted nErased
  let canonical := CanonicalBlocks.input bound pool first pub fits
    (label bound enough pool first pub fits outside context values (nonces n), gate)
  have retainedLabel : retained.1 ∈ MinimalScan.candidate enough pool first pub fits alpha outside context values (nonces m) := by
    rw [← MinimalScanReceipts.candidate_labels]
    apply List.mem_map.mpr
    refine ⟨retained, ?_, rfl⟩
    rw [← MinimalScanAnnotations.candidate_kept enough pool first pub fits alpha outside context values (nonces m) (hidden m)]
    exact (kept_member _ retained).mpr mRetained
  have sameQuery : retained.1 = Sum.inr (alpha canonical) := equal.symm.trans (congrArg Sigma.fst deletedEq)
  rw [sameQuery] at retainedLabel
  have sameAlpha := MinimalScan.candidate_inner enough pool first pub fits alpha outside context values
    (nonces m) (alpha canonical) retainedLabel
  have firstCanonical : cache.first canonical = some (alpha canonical) := by
    apply cached ⟨.inl canonical, alpha canonical⟩
    apply List.mem_map.mpr
    refine ⟨(true, ⟨.inl canonical, alpha canonical⟩), List.mem_flatMap.mpr ⟨n, nPresent, ?_⟩, rfl⟩
    exact canonical_receipt enough pool first pub fits alpha outside context values (nonces n) (hidden n) gate
  have firstSequence : cache.first (sequenceInput enough (nonces m).1) =
      some (alpha (sequenceInput enough (nonces m).1)) := by
    apply cached ⟨.inl (sequenceInput enough (nonces m).1), alpha (sequenceInput enough (nonces m).1)⟩
    apply List.mem_map.mpr
    refine ⟨(true, _), List.mem_flatMap.mpr ⟨m, mPresent, ?_⟩, rfl⟩
    exact sequence_receipt enough pool first pub fits alpha outside context values (nonces m) (hidden m)
  have ownerCanonical := (coherent.inverse canonical (alpha canonical)).mp firstCanonical
  have ownerSequence := (coherent.inverse (sequenceInput enough (nonces m).1)
    (alpha (sequenceInput enough (nonces m).1))).mp firstSequence
  rw [sameAlpha] at ownerCanonical
  have sameInput := Option.some.inj (ownerSequence.symm.trans ownerCanonical)
  exact sequence_ne_canonical enough pool first pub fits (nonces m).1 _ gate sameInput

/-- The original supported good run supplies the actual cache premises. -/
theorem run_separate {Nonce Result : Type} (nonces : Nonce → SourceByteBounds.Nonce) (attempted : List Nonce)
    (hidden : Nonce → Fin 9 → Middle) (run : AllModeSelector.Run bound Result)
    (included : full (attempted.flatMap (fun n =>
      MinimalScanAnnotations.candidate enough pool first pub fits alpha outside context values (nonces n) (hidden n))) ⊆ run.result.1.2) :
    ∀ deleted, (false, deleted) ∈ attempted.flatMap (fun n =>
      MinimalScanAnnotations.candidate enough pool first pub fits alpha outside context values (nonces n) (hidden n)) →
    ∀ retained, (true, retained) ∈ attempted.flatMap (fun n =>
      MinimalScanAnnotations.candidate enough pool first pub fits alpha outside context values (nonces n) (hidden n)) →
      deleted.1 ≠ retained.1 := by
  apply separate enough pool first pub fits alpha outside context values nonces attempted hidden run.result.2
    (MinimalScanRestore.run_invariant run run.good)
  intro entry member
  exact CausalAliases.actual_cached run.flat run.client run.result run.supported run.good entry (included member)

/-- The deletion exception is an actual first visible post read of a
scanned canonical cell. Its returned value is that same flat cell, and its
prediction window is restricted to the earlier/current visible inputs. -/
theorem hidden_read {Nonce Result : Type} (nonces : Nonce → SourceByteBounds.Nonce) (attempted : List Nonce)
    (hidden : Nonce → Fin 9 → Middle) (run : AllModeSelector.Run bound Result)
    (pre post : QueryLog (splitSpec bound))
    (whole : run.result.1.2 = pre ++ full (attempted.flatMap (fun n =>
      MinimalScanAnnotations.candidate enough pool first pub fits alpha outside context values (nonces n) (hidden n))) ++ post)
    (contains : (Outside32 bound ⊕ Middle) → Middle → Prop)
    (prediction : HiddenPrediction contains (ErasedPostRead.visible pre ++ attempted.flatMap (fun n =>
      MinimalScanAnnotations.candidate enough pool first pub fits alpha outside context values (nonces n) (hidden n)) ++
      ErasedPostRead.visible post)) :
    ∃ n ∈ attempted, ∃ gate : Fin 9, ∃ value before after,
      let input := CanonicalBlocks.input bound pool first pub fits
        (label bound enough pool first pub fits outside context values (nonces n), gate)
      post = before ++ ⟨Sum.inr (alpha input), value⟩ :: after ∧ run.flat input = value ∧
      (∀ entry ∈ pre ++ kept (attempted.flatMap (fun n =>
        MinimalScanAnnotations.candidate enough pool first pub fits alpha outside context values (nonces n) (hidden n))) ++ before,
        entry.1 ≠ Sum.inr (alpha input)) ∧
      ∃ prior ∈ pre ++ kept (attempted.flatMap (fun n =>
        MinimalScanAnnotations.candidate enough pool first pub fits alpha outside context values (nonces n) (hidden n))) ++ before ++
          [⟨Sum.inr (alpha input), value⟩], contains prior.1 value := by
  let marked := attempted.flatMap (fun n => MinimalScanAnnotations.candidate enough pool first pub fits
    alpha outside context values (nonces n) (hidden n))
  have included : full marked ⊆ run.result.1.2 := by
    rw [whole]
    intro entry member
    exact List.mem_append_left _ (List.mem_append_right _ member)
  have distinct := run_separate enough pool first pub fits alpha outside context values nonces attempted hidden run included
  obtain ⟨query, value, before, after, postSplit, fresh, deleted, prior, priorMem, embedded⟩ :=
    ErasedPostRead.hidden_post contains pre post marked distinct prediction
  obtain ⟨n, member, localDeleted⟩ := List.mem_flatMap.mp deleted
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
    refine ⟨(true, ⟨Sum.inl input, alpha input⟩), List.mem_flatMap.mpr ⟨n, member, ?_⟩, rfl⟩
    exact canonical_receipt enough pool first pub fits alpha outside context values (nonces n) (hidden n) gate
  have replied : (⟨Sum.inr (alpha input), value⟩ : Sigma (splitSpec bound)) ∈ run.result.1.2 := by
    rw [whole]
    apply List.mem_append_right
    rw [postSplit]
    exact List.mem_append_right _ List.mem_cons_self
  have valueEq := FlatAgreement.logged_digest run.flat run.client run.result run.supported run.good
    input (alpha input) value assigned replied
  exact ⟨n, member, gate, value, before, after, postSplit, valueEq, fresh, prior, priorMem, embedded⟩

end PQSBImprove.Security.ScanAddressSeparation
