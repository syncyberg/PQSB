/- Total all-mode component hash selection from a fixed raw prefix and
outside flat answers. Current-block flat cells are explicitly erased.
Correctness on an actual good run is derived from its completed receipts,
prefix ALL coverage, and the actual raw prediction/collision exclusions.
This is deterministic selection, not yet an adaptive probability theorem. -/
import PQSBImprove.Security.ComponentAvoidance
import PQSBImprove.Security.CanonicalBlocks

namespace PQSBImprove.Security.AllModeSelector
open OracleComp OracleSpec Selection Sighash TypedHashChain ByteDoubleHash
open LazyDoubleHash LazyDoubleHashFlat ExternalPrefix CausalByteHistory

noncomputable def erase {bound : Nat} (targets : Fin 9 → Outside32 bound)
    (flat : Outside32 bound → Middle) : Outside32 bound → Middle := by
  classical
  exact fun input => if ∃ gate, input = targets gate then zeroHash else flat input

theorem erase_outside {bound : Nat} (targets : Fin 9 → Outside32 bound)
    (flat : Outside32 bound → Middle) (input : Outside32 bound)
    (outside : ∀ gate, input ≠ targets gate) : erase targets flat input = flat input := by
  classical
  simp only [erase, show ¬ (∃ gate, input = targets gate) from fun ⟨gate, same⟩ => outside gate same,
    ite_false]

theorem erase_congr {bound : Nat} (targets : Fin 9 → Outside32 bound)
    (left right : Outside32 bound → Middle)
    (outside : ∀ input, (∀ gate, input ≠ targets gate) → left input = right input) :
    erase targets left = erase targets right := by
  classical
  funext input
  by_cases inside : ∃ gate, input = targets gate
  · simp only [erase, inside, ite_true]
  · have free : ∀ gate, input ≠ targets gate := fun gate same => inside ⟨gate, same⟩
    rw [erase_outside targets left input free, erase_outside targets right input free, outside input free]

/-- Already known component values use only the observed prefix. Every
remaining bounded input follows its physical inner/outer domain; unbounded
inputs have an explicit total fallback that actual receipts exclude. -/
noncomputable def hash {bound : Nat} (enough : 32 ≤ bound) (targets : Fin 9 → Outside32 bound)
    (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (before : QueryLog (splitSpec bound)) : Hash256 := by
  classical
  exact fun input =>
    if ObservedContexts.Known (ObservedCompletion.history enough (unlabel enough before)) input then
      ObservedContexts.lookup (ObservedCompletion.history enough (unlabel enough before)) input
    else if bounded : input.length ≤ bound then
      let actual := ofBytes input bounded
      if length32 : (bytes actual).length = 32 then
        InnerSelector.digest beta (erase targets flat) before (decode32 actual length32)
      else erase targets flat ⟨actual, length32⟩
    else zeroHash

/-- With prefix and beta fixed, this is an outside-only function for every
input, including malformed or unrealizable component serializations. -/
theorem hash_congr {bound : Nat} (enough : 32 ≤ bound) (targets : Fin 9 → Outside32 bound)
    (beta : Middle → Middle) (left right : Outside32 bound → Middle)
    (before : QueryLog (splitSpec bound))
    (outside : ∀ input, (∀ gate, input ≠ targets gate) → left input = right input) :
    hash enough targets beta left before = hash enough targets beta right before := by
  unfold hash
  rw [erase_congr targets left right outside]

/-- A packaging of one actual factored-table execution and its exact raw
prefix cut. It introduces no semantic oracle or acceptance implication. -/
structure Run (bound : Nat) (Result : Type) where
  alpha : Outside32 bound → Middle
  beta : Middle → Middle
  flat : Outside32 bound → Middle
  client : OracleComp (splitSpec bound) Result
  result : (Result × QueryLog (splitSpec bound)) × Cache (Outside32 bound) Middle
  returned : result = (simulateQ (DeferredPrivateTables.answer alpha beta flat) client.withQueryLog).run
    (empty (Outside32 bound) Middle)
  good : result.2.failed = false
  before : QueryLog (splitSpec bound)
  after : QueryLog (splitSpec bound)
  boundary : Cache (Outside32 bound) Middle
  left : QueryLog (externalSpec (Outside32 bound) Middle)
  right : QueryLog (externalSpec (Outside32 bound) Middle)
  head : Steps (empty (Outside32 bound) Middle) before left boundary
  tail : Steps boundary after right result.2
  sameRun : result.1.2 = before ++ after

theorem Run.supported {bound : Nat} {Result : Type} (run : Run bound Result) :
    run.result ∈ support (simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn run.flat))
      (program run.client.withQueryLog)) := by
  rw [run.returned]
  exact (InnerSelector.table_facts run.alpha run.beta run.flat run.client).1

theorem Run.consistent {bound : Nat} {Result : Type} (run : Run bound Result) :
    DeferredPrivateTables.Consistent run.alpha run.beta run.flat run.result.2 := by
  rw [run.returned]
  exact (InnerSelector.table_facts run.alpha run.beta run.flat run.client).2

theorem Run.prefix_owners {bound : Nat} {Result : Type} (run : Run bound Result)
    (targets : Fin 9 → Outside32 bound) (free : FirstCanonicalBlock.Free targets run.before) :
    NoOwners targets (PrefixCache.replay (empty (Outside32 bound) Middle) run.before) := by
  have owners := (steps_no_reads targets _ _ _ _ run.head (by intro input gate; simp [empty]) free).1
  rwa [PrefixCache.boundary_replay run.boundary run.before run.left run.head] at owners

theorem Run.prefix_raw {bound : Nat} {Result : Type} (run : Run bound Result) (enough : 32 ≤ bound)
    (raw : QueryLog (byteSpec bound)) (sameLog : run.result.1.2 = relabel enough raw) :
    unlabel enough run.before ⊆ raw := by
  have full : unlabel enough run.result.1.2 = raw := by rw [sameLog, unlabel_relabel]
  rw [← full, run.sameRun]
  simp only [unlabel, rename, List.map_append]
  exact List.subset_append_left _ _

theorem Run.prefix_consistent {bound : Nat} {Result : Type} (run : Run bound Result) (enough : 32 ≤ bound)
    (raw : QueryLog (byteSpec bound)) (sameLog : run.result.1.2 = relabel enough raw)
    (actual : Hash256) (consistent : ObservedContexts.Consistent actual (ObservedCompletion.history enough raw)) :
    ObservedContexts.Consistent actual (ObservedCompletion.history enough (unlabel enough run.before)) :=
  fun entry member => consistent entry (ObservedCompletion.history_mono enough (run.prefix_raw enough raw sameLog) member)

theorem known_bounded {bound : Nat} (enough : 32 ≤ bound) (raw : QueryLog (byteSpec bound))
    (input : Bytes) (known : ObservedContexts.Known (ObservedCompletion.history enough raw) input) :
    input.length ≤ bound := by
  obtain ⟨value, known⟩ := known
  obtain ⟨address, _, same, _, _⟩ := (ObservedCompletion.history_member_iff enough raw input value).mp known
  rw [← same]
  exact bytes_bound address

theorem Run.outer_value {bound : Nat} {Result : Type} (run : Run bound Result) (enough : 32 ≤ bound)
    (raw : QueryLog (byteSpec bound)) (sameLog : run.result.1.2 = relabel enough raw)
    (input : Outside32 bound) (value : Middle)
    (known : (bytes input.val, value) ∈ ObservedCompletion.history enough raw) : run.flat input = value := by
  obtain ⟨address, middle, same, first, second⟩ := (ObservedCompletion.history_member_iff enough raw _ _).mp known
  have addressEq : address = input.val := bytes_injective bound same
  subst address
  have firstMapped : (⟨queryEquiv bound enough input.val, middle⟩ : Sigma (splitSpec bound)) ∈
      relabel enough raw := List.mem_map.mpr ⟨⟨input.val, middle⟩, first, rfl⟩
  have firstEq := congrArg (fun query => (⟨query, middle⟩ : Sigma (splitSpec bound)))
    (queryEquiv_outside bound enough input)
  have firstOuter : (⟨Sum.inl input, middle⟩ : Sigma (splitSpec bound)) ∈ relabel enough raw := firstEq ▸ firstMapped
  have secondMapped : (⟨queryEquiv bound enough (encoded enough middle), value⟩ : Sigma (splitSpec bound)) ∈
      relabel enough raw := List.mem_map.mpr ⟨⟨encoded enough middle, value⟩, second, rfl⟩
  have secondEq := congrArg (fun query => (⟨query, value⟩ : Sigma (splitSpec bound)))
    (queryEquiv_encoded bound enough middle)
  have secondInner : (⟨Sum.inr middle, value⟩ : Sigma (splitSpec bound)) ∈ relabel enough raw := secondEq ▸ secondMapped
  rw [← sameLog] at firstOuter secondInner
  exact FlatAgreement.logged_digest run.flat run.client run.result run.supported run.good input middle value firstOuter secondInner

theorem hash_known {bound : Nat} (enough : 32 ≤ bound) (targets : Fin 9 → Outside32 bound)
    (beta : Middle → Middle) (flat : Outside32 bound → Middle) (before : QueryLog (splitSpec bound))
    (actual : Hash256) (consistent : ObservedContexts.Consistent actual
      (ObservedCompletion.history enough (unlabel enough before)))
    (input : Bytes) (known : ObservedContexts.Known
      (ObservedCompletion.history enough (unlabel enough before)) input) :
    hash enough targets beta flat before input = actual input := by
  simp only [hash, known, ite_true]
  exact ObservedContexts.lookup_eq consistent known

theorem Run.single_correct {bound : Nat} {Result : Type} (run : Run bound Result) (enough : 32 ≤ bound)
    (raw : QueryLog (byteSpec bound)) (sameLog : run.result.1.2 = relabel enough raw)
    (actual : Hash256) (consistent : ObservedContexts.Consistent actual (ObservedCompletion.history enough raw))
    (context : Context) (covered : ObservedContexts.CoversAll
      (ObservedCompletion.history enough (unlabel enough run.before)) context)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (targets : Fin 9 → Outside32 bound)
    (targetBytes : ∀ gate, bytes (targets gate).val =
      CanonicalFields.block pool first pub (CanonicalFields.ofContext actual context) gate)
    (free : FirstCanonicalBlock.Free targets run.before)
    (noPrediction : ¬ PastInputPrediction.Prediction bytes raw)
    (noCollision : ¬ ObservedCompletion.RawCollision raw)
    (output : Output) (selected : context.tx.outputs[context.inputIndex.val]? = some output)
    (known : ObservedContexts.Known (ObservedCompletion.history enough raw) output.bytes) :
    hash enough targets run.beta run.flat run.before output.bytes = actual output.bytes := by
  classical
  have prefixConsistent := run.prefix_consistent enough raw sameLog actual consistent
  by_cases prefixKnown : ObservedContexts.Known
      (ObservedCompletion.history enough (unlabel enough run.before)) output.bytes
  · exact hash_known enough targets run.beta run.flat run.before actual prefixConsistent output.bytes prefixKnown
  · have bounded := known_bounded enough raw output.bytes known
    obtain ⟨value, receipt⟩ := known
    have answer := consistent (output.bytes, value) receipt
    change actual output.bytes = value at answer
    have allCovered : ObservedContexts.CoversAll (ObservedCompletion.history enough raw) context := by
      intro input member
      obtain ⟨value, known⟩ := covered input member
      exact ⟨value, ObservedCompletion.history_mono enough (run.prefix_raw enough raw sameLog) known⟩
    have avoids := ComponentAvoidance.avoids enough run.flat run.client run.result run.supported run.good raw sameLog
      actual context consistent allCovered pool first pub noPrediction
    let input := ofBytes output.bytes bounded
    by_cases length32 : (bytes input).length = 32
    · have sameBytes : output.bytes = List.ofFn (decode32 input length32) := (encode_decode32 input length32).symm
      have physical := ComponentSelector.single_digest enough run.alpha run.beta run.flat run.client run.result
        run.supported run.good run.consistent raw sameLog noPrediction noCollision run.boundary run.before run.after
        run.left run.right run.head run.tail run.sameRun context covered output selected
        (decode32 input length32) value sameBytes receipt
      have erased := InnerSelector.digest_congr run.beta (erase targets run.flat) run.flat run.before targets
        (run.prefix_owners targets free) (fun outer outside => erase_outside targets run.flat outer outside)
        (decode32 input length32)
      simp only [hash, prefixKnown, ite_false, dite_eq_left bounded]
      change (if short : (bytes input).length = 32 then
        InnerSelector.digest run.beta (erase targets run.flat) run.before (decode32 input short)
        else erase targets run.flat ⟨input, short⟩) = actual output.bytes
      rw [dite_eq_left length32]
      exact erased.trans (physical.trans answer.symm)
    · let outer : Outside32 bound := ⟨input, length32⟩
      have outside : ∀ gate, outer ≠ targets gate := by
        intro gate equal
        have bytesEqual : output.bytes = CanonicalFields.block pool first pub
            (CanonicalFields.ofContext actual context) gate :=
          (congrArg (fun input : Outside32 bound => bytes input.val) equal).trans (targetBytes gate)
        exact avoids output.bytes (ComponentDependencies.selected_mem_inputs context output selected) ⟨gate, bytesEqual.symm⟩
      have physical := run.outer_value enough raw sameLog outer value receipt
      simp only [hash, prefixKnown, ite_false, dite_eq_left bounded]
      change (if short : (bytes input).length = 32 then
        InnerSelector.digest run.beta (erase targets run.flat) run.before (decode32 input short)
        else erase targets run.flat ⟨input, short⟩) = actual output.bytes
      rw [dite_eq_right length32]
      exact (erase_outside targets run.flat outer outside).trans (physical.trans answer.symm)

/-- The selector agrees on every actual component used by any of the 256
hash bytes. ALL uses its three prefix receipts; SINGLE uses the selected
output and its actual completed digest, including the inner32 case. -/
theorem Run.components {bound : Nat} {Result : Type} (run : Run bound Result) (enough : 32 ≤ bound)
    (raw : QueryLog (byteSpec bound)) (sameLog : run.result.1.2 = relabel enough raw)
    (actual : Hash256) (consistent : ObservedContexts.Consistent actual (ObservedCompletion.history enough raw))
    (context : Context) (prefixCovered : ObservedContexts.CoversAll
      (ObservedCompletion.history enough (unlabel enough run.before)) context)
    (completed : ObservedContexts.Covers (ObservedCompletion.history enough raw) context)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (targets : Fin 9 → Outside32 bound)
    (targetBytes : ∀ gate, bytes (targets gate).val =
      CanonicalFields.block pool first pub (CanonicalFields.ofContext actual context) gate)
    (free : FirstCanonicalBlock.Free targets run.before)
    (noPrediction : ¬ PastInputPrediction.Prediction bytes raw)
    (noCollision : ¬ ObservedCompletion.RawCollision raw) :
    ComponentDependencies.Agree actual (hash enough targets run.beta run.flat run.before) context := by
  intro input member
  rcases List.mem_append.mp member with all | single
  · exact (hash_known enough targets run.beta run.flat run.before actual
      (run.prefix_consistent enough raw sameLog actual consistent) input (prefixCovered input all)).symm
  · simp only [ComponentDependencies.singleInput] at single
    cases selected : context.tx.outputs[context.inputIndex.val]? with
    | none => simp [selected] at single
    | some output =>
      have equal : input = output.bytes := by simpa [selected] using single
      subst input
      exact (run.single_correct enough raw sameLog actual consistent context prefixCovered pool first pub targets
        targetBytes free noPrediction noCollision output selected
        (completed output.bytes (ComponentDependencies.selected_mem_inputs context output selected))).symm

/-- Exact equality of all actual BIP143 mode messages, with no assumption
that alternative addresses are independent of the current canonical block. -/
theorem Run.preimages {bound : Nat} {Result : Type} (run : Run bound Result) (enough : 32 ≤ bound)
    (raw : QueryLog (byteSpec bound)) (sameLog : run.result.1.2 = relabel enough raw)
    (actual : Hash256) (consistent : ObservedContexts.Consistent actual (ObservedCompletion.history enough raw))
    (context : Context) (prefixCovered : ObservedContexts.CoversAll
      (ObservedCompletion.history enough (unlabel enough run.before)) context)
    (completed : ObservedContexts.Covers (ObservedCompletion.history enough raw) context)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (blockFits : CanonicalFields.blockBound pool first pub ≤ bound)
    (free : FirstCanonicalBlock.Free (fun gate => CanonicalBlocks.input bound pool first pub blockFits
      (CanonicalFields.ofContext actual context, gate)) run.before)
    (noPrediction : ¬ PastInputPrediction.Prediction bytes raw)
    (noCollision : ¬ ObservedCompletion.RawCollision raw) (script : Bytes) (hashType : UInt8) :
    preimage actual context script hashType =
      preimage (hash enough (fun gate => CanonicalBlocks.input bound pool first pub blockFits
        (CanonicalFields.ofContext actual context, gate)) run.beta run.flat run.before) context script hashType :=
  ComponentDependencies.preimage_eq
    (run.components enough raw sameLog actual consistent context prefixCovered completed pool first pub _
      (fun _ => rfl) free noPrediction noCollision) script hashType

end PQSBImprove.Security.AllModeSelector
