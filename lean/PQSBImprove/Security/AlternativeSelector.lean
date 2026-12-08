/- Alternative BIP143 words selected from the actual pre-block raw history,
fixed beta, and outside flat cells. The representative uses only observed
ALL component receipts. All-mode message preservation is derived on actual
good runs; digest agreement is asserted only for recorded completed cells.
No independent alternative-table sampler is introduced. -/
import PQSBImprove.Security.AllModeSelector
import PQSBImprove.Security.ObservedCanonical
import PQSBImprove.Transaction.UniqueInputs

namespace PQSBImprove.Security.AlternativeSelector
open OracleComp OracleSpec Selection Segwit Sighash CanonicalFields TypedHashChain ByteDoubleHash
open FixedQueries Curve.DigestSampling CausalByteHistory

variable {bound : Nat} (enough : 32 ≤ bound) (pool : Bytecode.CommitmentPool)
  (first : Nat) (pub : Bytes) (fits : blockBound pool first pub ≤ bound)

def targets (fields : Fields) : Fin 9 → Outside32 bound :=
  fun gate => CanonicalBlocks.input bound pool first pub fits (fields, gate)

noncomputable def message (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (before : QueryLog (splitSpec bound)) (fields : Fields) (script : Bytes) (hashType : UInt8) : Bytes :=
  ObservedCanonical.query (ObservedCompletion.history enough (unlabel enough before))
    (AllModeSelector.hash enough (targets pool first pub fits fields) beta flat before)
    (fun _ => True) fields script hashType

noncomputable def alternatives (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (before : QueryLog (splitSpec bound)) (fields : Fields) : AlternativeWords :=
  fun request => FlatAgreement.flatWord flat
    (message enough pool first pub fits beta flat before fields
      (actualGateContext pool first pub request.val.1) request.val.2)

theorem message_congr (beta : Middle → Middle) (left right : Outside32 bound → Middle)
    (before : QueryLog (splitSpec bound)) (fields : Fields)
    (outside : ∀ input, (∀ gate, input ≠ targets pool first pub fits fields gate) → left input = right input)
    (script : Bytes) (hashType : UInt8) :
    message enough pool first pub fits beta left before fields script hashType =
      message enough pool first pub fits beta right before fields script hashType := by
  unfold message
  rw [AllModeSelector.hash_congr enough _ beta left right before outside]

theorem message_not_canonical (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (before : QueryLog (splitSpec bound)) (fields canonical : Fields)
    (script : Bytes) (hashType : UInt8) (notAll : hashType ≠ 1) (gate : Fin 9) :
    message enough pool first pub fits beta flat before fields script hashType ≠
      block pool first pub canonical gate :=
  ObservedCanonical.query_ne_canonical _ _ _ pool first pub fields canonical script gate notAll

omit enough in
theorem flatWord_congr (left right : Outside32 bound → Middle) (fields : Fields)
    (outside : ∀ input, (∀ gate, input ≠ targets pool first pub fits fields gate) → left input = right input)
    (input : Bytes) (free : ∀ gate, input ≠ block pool first pub fields gate) :
    FlatAgreement.flatWord left input = FlatAgreement.flatWord right input := by
  unfold FlatAgreement.flatWord
  split
  next valid =>
    apply congrArg DoubleHashCandidates.word
    apply outside
    intro gate equal
    exact free gate (congrArg (fun outer : Outside32 bound => bytes outer.val) equal)
  next invalid => rfl

/-- For fixed prefix and beta, every alternative word is unchanged by
resampling the current ALL block. Both its component reads and its final
non-ALL digest address are outside-selected functions. -/
theorem alternatives_congr (beta : Middle → Middle) (left right : Outside32 bound → Middle)
    (before : QueryLog (splitSpec bound)) (fields : Fields)
    (outside : ∀ input, (∀ gate, input ≠ targets pool first pub fits fields gate) → left input = right input) :
    alternatives enough pool first pub fits beta left before fields =
      alternatives enough pool first pub fits beta right before fields := by
  funext request
  unfold alternatives
  rw [message_congr enough pool first pub fits beta left right before fields outside]
  apply flatWord_congr pool first pub fits left right fields outside
  exact fun gate => message_not_canonical enough pool first pub fits beta right before fields fields
    (actualGateContext pool first pub request.val.1) request.val.2 request.property gate

theorem prefix_no_collision {Result : Type} (run : AllModeSelector.Run bound Result)
    (raw : QueryLog (byteSpec bound)) (sameLog : run.result.1.2 = relabel enough raw)
    (noCollision : ¬ ObservedCompletion.RawCollision raw) :
    ¬ ObservedContexts.Collision (ObservedCompletion.history enough (unlabel enough run.before)) := by
  intro collided
  obtain ⟨left, right, value, first, second, distinct⟩ :=
    ObservedCompletion.history_collision enough _ collided
  exact noCollision ⟨left, right, value, run.prefix_raw enough raw sameLog first,
    run.prefix_raw enough raw sameLog second, distinct⟩

/-- Representative equality is proved from actual prefix receipts and the
executable distinct-outpoint check; it is not a preservation hypothesis. -/
theorem representative_eq {Result : Type} (run : AllModeSelector.Run bound Result)
    (raw : QueryLog (byteSpec bound)) (sameLog : run.result.1.2 = relabel enough raw)
    (actual : Hash256) (consistent : ObservedContexts.Consistent actual (ObservedCompletion.history enough raw))
    (context : Context) (covered : ObservedContexts.CoversAll
      (ObservedCompletion.history enough (unlabel enough run.before)) context)
    (valid : context.tx.Serializable) (unique : Transaction.UniqueInputs.check context.tx = true)
    (noCollision : ¬ ObservedCompletion.RawCollision raw) :
    context = ObservedContexts.representative (ObservedCompletion.history enough (unlabel enough run.before))
      (fun _ => True) (ofContext actual context)
      (ObservedContexts.actual_realized (fun _ => True) context
        (run.prefix_consistent enough raw sameLog actual consistent) covered valid trivial) := by
  rcases ObservedContexts.context_eq_or_logged_collision (fun _ => True) context
    (run.prefix_consistent enough raw sameLog actual consistent) covered valid trivial with equal | collision | duplicate
  · exact equal
  · exact (prefix_no_collision enough run raw sameLog noCollision collision).elim
  · exact (Transaction.UniqueInputs.no_selected_duplicate context unique duplicate).elim

/-- Every actual mode message equals the total selector's message at the
same field label, after deriving the history representative and all physical
component routes. This does not assert any unqueried digest equality. -/
theorem message_actual {Result : Type} (run : AllModeSelector.Run bound Result)
    (raw : QueryLog (byteSpec bound)) (sameLog : run.result.1.2 = relabel enough raw)
    (actual : Hash256) (consistent : ObservedContexts.Consistent actual (ObservedCompletion.history enough raw))
    (context : Context) (covered : ObservedContexts.CoversAll
      (ObservedCompletion.history enough (unlabel enough run.before)) context)
    (completed : ObservedContexts.Covers (ObservedCompletion.history enough raw) context)
    (valid : context.tx.Serializable) (unique : Transaction.UniqueInputs.check context.tx = true)
    (free : FirstCanonicalBlock.Free (targets pool first pub fits (ofContext actual context)) run.before)
    (noPrediction : ¬ PastInputPrediction.Prediction bytes raw)
    (noCollision : ¬ ObservedCompletion.RawCollision raw) (script : Bytes) (hashType : UInt8) :
    preimage actual context script hashType =
      message enough pool first pub fits run.beta run.flat run.before (ofContext actual context) script hashType := by
  classical
  by_cases all : hashType = 1
  · subst hashType
    rw [message, ObservedCanonical.query_all]
    rfl
  · have realized := ObservedContexts.actual_realized (fun _ => True) context
      (run.prefix_consistent enough raw sameLog actual consistent) covered valid trivial
    have same := representative_eq enough run raw sameLog actual consistent context covered valid unique noCollision
    rw [message, ObservedCanonical.query, ite_eq_right all, dite_eq_left realized, ← same]
    exact run.preimages enough raw sameLog actual consistent context covered completed pool first pub fits
      free noPrediction noCollision script hashType

/-- An actually recorded completed alternative digest supplies its exact
selected word. All other alternative cells remain total outside-table
values; their equality to an unqueried physical SHA digest is not assumed. -/
theorem recorded_word {Result : Type} (run : AllModeSelector.Run bound Result)
    (raw : QueryLog (byteSpec bound)) (sameLog : run.result.1.2 = relabel enough raw)
    (actual : Hash256) (consistent : ObservedContexts.Consistent actual (ObservedCompletion.history enough raw))
    (context : Context) (covered : ObservedContexts.CoversAll
      (ObservedCompletion.history enough (unlabel enough run.before)) context)
    (completed : ObservedContexts.Covers (ObservedCompletion.history enough raw) context)
    (valid : context.tx.Serializable) (unique : Transaction.UniqueInputs.check context.tx = true)
    (free : FirstCanonicalBlock.Free (targets pool first pub fits (ofContext actual context)) run.before)
    (noPrediction : ¬ PastInputPrediction.Prediction bytes raw)
    (noCollision : ¬ ObservedCompletion.RawCollision raw) (request : Alternative) (value : Middle)
    (known : (preimage actual context (actualGateContext pool first pub request.val.1) request.val.2, value) ∈
      ObservedCompletion.history enough raw) :
    alternatives enough pool first pub fits run.beta run.flat run.before (ofContext actual context) request =
      DoubleHashCandidates.word value := by
  have same := message_actual enough pool first pub fits run raw sameLog actual consistent context covered completed
    valid unique free noPrediction noCollision (actualGateContext pool first pub request.val.1) request.val.2
  rw [alternatives, ← same]
  have bounded := AllModeSelector.known_bounded enough raw _ ⟨value, known⟩
  let input := bip143Outer actual context (actualGateContext pool first pub request.val.1) request.val.2 bounded
  change FlatAgreement.flatWord run.flat (bytes input.val) = _
  rw [FlatAgreement.flatWord_outer, run.outer_value enough raw sameLog input value known]

/-- Reassembling the selector with the current nine flat ALL words yields
the same complete flat-byte query table used by the actual witness counting
bridge. This compares flat values on equal messages, without interpreting
unqueried cells as outputs of the physical raw SHA table. -/
theorem combined_actual {Result : Type} (run : AllModeSelector.Run bound Result)
    (raw : QueryLog (byteSpec bound)) (sameLog : run.result.1.2 = relabel enough raw)
    (actual : Hash256) (consistent : ObservedContexts.Consistent actual (ObservedCompletion.history enough raw))
    (context : Context) (covered : ObservedContexts.CoversAll
      (ObservedCompletion.history enough (unlabel enough run.before)) context)
    (completed : ObservedContexts.Covers (ObservedCompletion.history enough raw) context)
    (valid : context.tx.Serializable) (unique : Transaction.UniqueInputs.check context.tx = true)
    (free : FirstCanonicalBlock.Free (targets pool first pub fits (ofContext actual context)) run.before)
    (noPrediction : ¬ PastInputPrediction.Prediction bytes raw)
    (noCollision : ¬ ObservedCompletion.RawCollision raw) :
    combine (alternatives enough pool first pub fits run.beta run.flat run.before (ofContext actual context))
      (CanonicalHit.answers pool first pub (FlatAgreement.flatWord run.flat) (ofContext actual context)) =
      (fun request => FlatAgreement.flatWord run.flat (queryBytes actual context pool first pub request)) := by
  funext request
  by_cases all : request.2 = 1
  · simp only [combine, all, dite_true, CanonicalHit.answers, block, queryBytes]
    rfl
  · simp only [combine, all, dite_false, alternatives]
    exact congrArg (FlatAgreement.flatWord run.flat)
      (message_actual enough pool first pub fits run raw sameLog actual consistent context covered completed
        valid unique free noPrediction noCollision (actualGateContext pool first pub request.1) request.2).symm

end PQSBImprove.Security.AlternativeSelector
