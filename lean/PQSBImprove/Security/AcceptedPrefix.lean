/- Actual accepted-witness locality is transferred to the same raw-prefix
counting event. Disclosures are selected from that strict prefix (constant
selectors cover independently fixed releases). The authenticated payload,
prior request transcript, and nonderivability/commitment-collision branches
remain explicit. No future disclosure is substituted into a fresh-block
probability bound. -/
import PQSBImprove.Security.PrivatePrefixCounting
import PQSBImprove.Security.SelectorRun

set_option maxRecDepth 4096

namespace PQSBImprove.Security.AcceptedPrefix
open OracleComp OracleSpec Selection Segwit Sighash CanonicalFields
open Transaction OracleDisclosure WitnessLocality FixedQueries Curve.DigestSampling
open TypedHashChain ByteDoubleHash CausalByteHistory LazyDoubleHash
open Introspection.Malleable

abbrev PriorSelection (bound : Nat) :=
  Fields → QueryLog (splitSpec bound) → Finset (Fin 113) × Finset (Fin 113)

def parameters {bound : Nat} (references : Fin 113 → ReferenceOpening) {first : Nat}
    (supported : first ∈ [55, 56, 57, 58]) (selected : PriorSelection bound) :
    Fields → QueryLog (splitSpec bound) → AdaptiveBlocks.Parameters 113 :=
  fun fields before => countingParameters references supported (selected fields before).1 (selected fields before).2

theorem before_cut {Outer Middle : Type} [DecidableEq Outer] [DecidableEq Middle]
    (targets : Fin 9 → Outer) (log : QueryLog (LazyDoubleHash.spec Outer Middle)) :
    PrefixCounting.before (PrivateBlockPrefix.nineMask targets) log = CanonicalBoundary.cut targets log := by
  classical
  unfold PrefixCounting.before CanonicalBoundary.cut
  congr 1
  funext entry
  cases entry with
  | mk query value =>
    cases query with
    | inr inner => simp [PrivateBlockPrefix.protectedQuery]
    | inl outer =>
      by_cases selected : ∃ gate, outer = targets gate
      · obtain ⟨gate, same⟩ := selected
        simp [PrivateBlockPrefix.protectedQuery, PrivateBlockPrefix.nineMask, same]
      · have free : ∀ gate, outer ≠ targets gate := fun gate same => selected ⟨gate, same⟩
        simp [PrivateBlockPrefix.protectedQuery, PrivateBlockPrefix.nineMask, free]

theorem completed_known {bound : Nat} {Result : Type} (enough : 32 ≤ bound)
    (requested : Result → List (Input bound)) (client : OracleComp (byteSpec bound) Result)
    (source : Input bound → Middle) (algorithms : OracleSoundness.Algorithms)
    (context : Context) (references : Fin 113 → ReferenceOpening) (first : Nat) (pub : Bytes) (trace : WitnessTrace)
    (bounded : ∀ query, (queryBytes algorithms.hash256 context
      (referencePool algorithms.scriptHash references) first pub query).length ≤ bound)
    (included : ∀ query ∈ queries (traceTypes trace),
      (FlatAgreement.actualInput algorithms context references first pub query (bounded query)).val ∈
        requested (evalWithAnswerFn (QueryImpl.ofFn source) client)) :
    ∀ input ∈ byteQueries algorithms context references first pub trace,
      ObservedContexts.Known
        (ObservedCompletion.history enough (tableQueryLog (shaComplete enough requested client) source)) input := by
  intro input member
  obtain ⟨query, selected, rfl⟩ := List.mem_map.mp member
  exact ⟨_, ObservedCompletion.completed_member enough requested client source
    (FlatAgreement.actualInput algorithms context references first pub query (bounded query)).val
    (included query selected)⟩

/-- Two actual raw receipts for each of the 25 required digest inputs
derive agreement. No equality at an unqueried digest input is assumed. -/
theorem receipt_agreement {bound : Nat} {Result : Type} (enough : 32 ≤ bound)
    (run : AllModeSelector.Run bound Result) (raw : QueryLog (byteSpec bound))
    (sameLog : run.result.1.2 = relabel enough raw) (algorithms : OracleSoundness.Algorithms)
    (consistent : ObservedContexts.Consistent algorithms.hash256 (ObservedCompletion.history enough raw))
    (context : Context) (references : Fin 113 → ReferenceOpening) (first : Nat) (pub : Bytes)
    (trace : WitnessTrace)
    (known : ∀ input ∈ byteQueries algorithms context references first pub trace,
      ObservedContexts.Known (ObservedCompletion.history enough raw) input) :
    ∀ input ∈ byteQueries algorithms context references first pub trace,
      digestWord algorithms input = FlatAgreement.flatWord run.flat input := by
  intro input member
  obtain ⟨value, receipt⟩ := known input member
  have boundInput := AllModeSelector.known_bounded enough raw input ⟨value, receipt⟩
  obtain ⟨request, _, rfl⟩ := List.mem_map.mp member
  let outer := bip143Outer algorithms.hash256 context
    (actualGateContext (referencePool algorithms.scriptHash references) first pub request.1) request.2 boundInput
  change digestWord algorithms (bytes outer.val) = FlatAgreement.flatWord run.flat (bytes outer.val)
  rw [FlatAgreement.flatWord_outer, run.outer_value enough raw sameLog outer value receipt]
  exact congrArg DoubleHashCandidates.word (consistent (_, value) receipt)

theorem canonical_present {bound : Nat} {Result : Type} (enough : 32 ≤ bound)
    (run : AllModeSelector.Run bound Result) (raw : QueryLog (byteSpec bound))
    (sameLog : run.result.1.2 = relabel enough raw) (pool : Bytecode.CommitmentPool)
    (first : Nat) (pub : Bytes) (fits : blockBound pool first pub ≤ bound)
    (fields : Fields) (gate : Fin 9)
    (known : ObservedContexts.Known (ObservedCompletion.history enough raw) (block pool first pub fields gate)) :
    ∃ value, (⟨.inl (CanonicalBlocks.input bound pool first pub fits (fields, gate)), value⟩ :
      Sigma (splitSpec bound)) ∈ run.result.1.2 := by
  obtain ⟨digest, known⟩ := known
  obtain ⟨address, value, sameBytes, firstReceipt, _⟩ :=
    (ObservedCompletion.history_member_iff enough raw _ _).mp known
  have addressEq : address = (CanonicalBlocks.input bound pool first pub fits (fields, gate)).val :=
    bytes_injective bound sameBytes
  subst address
  refine ⟨value, ?_⟩
  rw [sameLog]
  have mapped : (⟨queryEquiv bound enough
      (CanonicalBlocks.input bound pool first pub fits (fields, gate)).val, value⟩ : Sigma (splitSpec bound)) ∈
      relabel enough raw := List.mem_map.mpr ⟨_, firstReceipt, rfl⟩
  rwa [queryEquiv_outside] at mapped

theorem canonical_answers {bound : Nat} (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Word)
    (answers : AdaptiveBlocks.Answers Fields) :
    CanonicalHit.answers pool first pub
      (FlatAgreement.flatWord (PrefixCounting.flat bound pool first pub fits outside answers)) = answers := by
  funext fields gate
  change FlatAgreement.flatWord (PrefixCounting.flat bound pool first pub fits outside answers)
    (bytes (CanonicalBlocks.input bound pool first pub fits (fields, gate)).val) = answers fields gate
  rw [FlatAgreement.flatWord_outer, PrefixCounting.flat_at]
  exact CanonicalBlocks.responseEquiv.apply_symm_apply _

attribute [local irreducible] PQSB.pairsD Curve.affineFiber Curve.reducedFiber Curve.curveData
  PQSB.tagArrangementCount PQSB.arrNum PQSB.IsTagArrangement PQSB.RelaxedAccepts
  successes queryEvents Curve.PriorDigestSet

private theorem combined_counted (references : Fin 113 → ReferenceOpening) {first : Nat}
    (supported : first ∈ [55, 56, 57, 58]) (openings tags : Finset (Fin 113))
    (alternative : AlternativeWords) (words : AllWords)
    (counted : combine alternative words ∈ successes (queryEvents references first openings tags)) :
    reduceVector words ∈ AdaptiveBlocks.event (countingParameters references supported openings tags) alternative := by
  simp only [successes, Finset.mem_filter, Finset.mem_univ, true_and,
    allAnswers_combine, alternativeAnswers_combine] at counted
  simpa only [queryEvents, AdaptiveBlocks.event, countingParameters] using counted

/-- The counted table is the same completed witness table; the selector
replacement uses actual context reconstruction and source component receipts. -/
theorem counted_recorded {bound : Nat} {Result : Type} (enough : 32 ≤ bound)
    (run : AllModeSelector.Run bound Result) (raw : QueryLog (byteSpec bound))
    (sameLog : run.result.1.2 = relabel enough raw) (algorithms : OracleSoundness.Algorithms)
    (consistent : ObservedContexts.Consistent algorithms.hash256 (ObservedCompletion.history enough raw))
    (context : Context) (references : Fin 113 → ReferenceOpening) {first : Nat}
    (supported : first ∈ [55, 56, 57, 58]) (pub : Bytes)
    (fits : blockBound (referencePool algorithms.scriptHash references) first pub ≤ bound)
    (outside : CanonicalBlocks.Other bound (referencePool algorithms.scriptHash references) first pub fits → Word)
    (answers : AdaptiveBlocks.Answers Fields)
    (sameFlat : run.flat = PrefixCounting.flat bound (referencePool algorithms.scriptHash references)
      first pub fits outside answers)
    (sameBefore : run.before = PrefixCounting.before
      (PrivateBlockPrefix.nineMask (AlternativeSelector.targets (referencePool algorithms.scriptHash references)
        first pub fits (ofContext algorithms.hash256 context))) run.result.1.2)
    (covered : ObservedContexts.CoversAll (ObservedCompletion.history enough (unlabel enough run.before)) context)
    (completed : ObservedContexts.Covers (ObservedCompletion.history enough raw) context)
    (valid : context.tx.Serializable) (unique : Transaction.UniqueInputs.check context.tx = true)
    (noPrediction : ¬ PastInputPrediction.Prediction bytes raw) (noCollision : ¬ ObservedCompletion.RawCollision raw)
    (selected : PriorSelection bound)
    (present : ∃ gate value, (⟨.inl (CanonicalBlocks.input bound (referencePool algorithms.scriptHash references)
      first pub fits (ofContext algorithms.hash256 context, gate)), value⟩ : Sigma (splitSpec bound)) ∈ run.result.1.2)
    (counted : (fun request => FlatAgreement.flatWord run.flat (queryBytes algorithms.hash256 context
      (referencePool algorithms.scriptHash references) first pub request)) ∈
      successes (queryEvents references first (selected (ofContext algorithms.hash256 context) run.before).1
        (selected (ofContext algorithms.hash256 context) run.before).2)) :
    PrivatePrefixCounting.RecordedHit bound (referencePool algorithms.scriptHash references) first pub fits
      enough run.beta outside (parameters references supported selected) answers run.result.1.2 := by
  have free : FirstCanonicalBlock.Free (AlternativeSelector.targets (referencePool algorithms.scriptHash references)
      first pub fits (ofContext algorithms.hash256 context)) run.before := by
    rw [sameBefore]
    exact PrefixCounting.before_nine_free _ _
  have combined := AlternativeSelector.combined_actual enough (referencePool algorithms.scriptHash references)
    first pub fits run raw sameLog algorithms.hash256 consistent context covered completed valid unique free
    noPrediction noCollision
  rw [← combined] at counted
  rw [sameFlat, canonical_answers] at counted
  have accepted := combined_counted references supported _ _ _ _ counted
  obtain ⟨gate, value, member⟩ := present
  refine ⟨ofContext algorithms.hash256 context, gate, value, member, ?_⟩
  change reduceVector (answers _) ∈ AdaptiveBlocks.event
    (parameters references supported selected _ (PrefixCounting.before _ run.result.1.2))
    (AlternativeSelector.alternatives enough _ first pub fits run.beta _ (PrefixCounting.before _ run.result.1.2) _) 
  rw [← sameBefore]
  exact accepted

def Outcome {bound : Nat} {Result : Type} (enough : 32 ≤ bound)
    (run : AllModeSelector.Run bound Result) (raw : QueryLog (byteSpec bound))
    (algorithms : OracleSoundness.Algorithms) (context : Context)
    (references : Fin 113 → ReferenceOpening) {first : Nat}
    (supported : first ∈ [55, 56, 57, 58]) (pub : Bytes)
    (fits : blockBound (referencePool algorithms.scriptHash references) first pub ≤ bound)
    (outside : CanonicalBlocks.Other bound (referencePool algorithms.scriptHash references) first pub fits → Word)
    (answers : AdaptiveBlocks.Answers Fields) (trace : WitnessTrace) (witness : Stack) : Prop :=
  ∃ payload : OracleDisclosure.Payload, ∃ remaining : List (Fin 113),
    payload.Matches trace witness ∧
    PQSB.tagPoolRunDepth (List.finRange 113) trace.depths =
      some (payload.openingIndices, payload.tagIndices, remaining) ∧
    PQSB.TagAccepts 113 payload.openingIndices payload.tagIndices ∧
    ∀ (count : Nat) (selected : PriorSelection bound)
      (transcript : Requests (HashChain.Sel 113 1) (HashChain.Val Item Item) count),
      DerivableIndices.PriorRequests (tables algorithms) (secrets references)
        (selected (ofContext algorithms.hash256 context) run.before).1
        (selected (ofContext algorithms.hash256 context) run.before).2 transcript →
      (¬ payload.Derivable algorithms transcript) ∨
        (¬ Function.Injective (HashChain.commit (liftTable (tables algorithms)) (secrets references))) ∨
        PastInputPrediction.Prediction bytes raw ∨ ObservedCompletion.RawCollision raw ∨
        Transaction.UniqueInputs.check context.tx ≠ true ∨
        PrivatePrefixCounting.RecordedHit bound (referencePool algorithms.scriptHash references) first pub fits
          enough run.beta outside (parameters references supported selected) answers run.result.1.2

/-- The same authenticated payload and prior request transcript feed the
counting branch after 25-cell agreement is derived from actual receipts.
Raw bad events and duplicate-input rejection remain explicit alternatives. -/
theorem local_recorded {bound : Nat} {Result : Type} (enough : 32 ≤ bound)
    (run : AllModeSelector.Run bound Result) (raw : QueryLog (byteSpec bound))
    (sameLog : run.result.1.2 = relabel enough raw) (algorithms : OracleSoundness.Algorithms)
    (consistent : ObservedContexts.Consistent algorithms.hash256 (ObservedCompletion.history enough raw))
    (context : Context) (references : Fin 113 → ReferenceOpening) {first : Nat}
    (supported : first ∈ [55, 56, 57, 58]) (pub : Bytes)
    (fits : blockBound (referencePool algorithms.scriptHash references) first pub ≤ bound)
    (outside : CanonicalBlocks.Other bound (referencePool algorithms.scriptHash references) first pub fits → Word)
    (answers : AdaptiveBlocks.Answers Fields)
    (sameFlat : run.flat = PrefixCounting.flat bound (referencePool algorithms.scriptHash references)
      first pub fits outside answers)
    (sameBefore : run.before = PrefixCounting.before
      (PrivateBlockPrefix.nineMask (AlternativeSelector.targets (referencePool algorithms.scriptHash references)
        first pub fits (ofContext algorithms.hash256 context))) run.result.1.2)
    (covered : ¬ PastInputPrediction.Prediction bytes raw →
      ObservedContexts.CoversAll (ObservedCompletion.history enough (unlabel enough run.before)) context)
    (completed : ObservedContexts.Covers (ObservedCompletion.history enough raw) context)
    (valid : context.tx.Serializable) (trace : WitnessTrace) (witness : Stack)
    (known : ∀ input ∈ byteQueries algorithms context references first pub trace,
      ObservedContexts.Known (ObservedCompletion.history enough raw) input)
    (outcome : LocalOutcome algorithms trace context references first pub witness) :
    Outcome enough run raw algorithms context references supported pub fits outside answers trace witness := by
  classical
  obtain ⟨payload, remaining, corresponds, indexed, accepted, priorOutcome⟩ := outcome
  refine ⟨payload, remaining, corresponds, indexed, accepted, ?_⟩
  intro count selected transcript prior
  rcases priorOutcome count _ _ transcript prior with nonderivable | collision | counted
  · exact Or.inl nonderivable
  · exact Or.inr (Or.inl collision)
  · apply Or.inr
    apply Or.inr
    by_cases predicted : PastInputPrediction.Prediction bytes raw
    · exact Or.inl predicted
    · apply Or.inr
      by_cases collided : ObservedCompletion.RawCollision raw
      · exact Or.inl collided
      · apply Or.inr
        by_cases unique : Transaction.UniqueInputs.check context.tx = true
        · apply Or.inr
          have same := receipt_agreement enough run raw sameLog algorithms consistent context references first pub trace known
          have membership := counted _ (bytes_agree algorithms context references first pub trace
            (FlatAgreement.flatWord run.flat) same)
          have canonicalKnown := known _ (List.mem_map.mpr
            ⟨((0 : Fin 9), (1 : UInt8)), canonical_mem (traceTypes trace) 0, rfl⟩)
          obtain ⟨value, present⟩ := canonical_present enough run raw sameLog
            (referencePool algorithms.scriptHash references) first pub fits (ofContext algorithms.hash256 context) 0
            canonicalKnown
          exact counted_recorded enough run raw sameLog algorithms consistent context references supported pub fits
            outside answers sameFlat sameBefore (covered predicted) completed valid unique predicted collided selected
            ⟨0, value, present⟩ membership
        · exact Or.inl unique

/-- A supported completed raw execution supplies its own earliest block
cut, the 25 witness receipts, all-mode component coverage and prefix ALL
coverage. The same original return value remains in the resulting Run. -/
theorem completed_local {bound : Nat} {Result : Type} (enough : 32 ≤ bound)
    (client : OracleComp (byteSpec bound) Result) (requested : Result → List (Input bound))
    (source : Input bound → Middle) (algorithms : OracleSoundness.Algorithms)
    (sameSource : ∀ input, source input = algorithms.sha256 (bytes input))
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle)
    (context : Context) (references : Fin 113 → ReferenceOpening) {first : Nat}
    (supported : first ∈ [55, 56, 57, 58]) (pub : Bytes)
    (fits : blockBound (referencePool algorithms.scriptHash references) first pub ≤ bound)
    (outside : CanonicalBlocks.Other bound (referencePool algorithms.scriptHash references) first pub fits → Word)
    (answers : AdaptiveBlocks.Answers Fields) (cache : Cache (Outside32 bound) Middle)
    (returned : ((evalWithAnswerFn (QueryImpl.ofFn source) client,
        relabel enough (tableQueryLog (shaComplete enough requested client) source)), cache) =
      PrefixCounting.observation alpha beta
        (PrefixCounting.flat bound (referencePool algorithms.scriptHash references) first pub fits outside answers)
        (compile bound enough (shaComplete enough requested client)) (empty _ _))
    (good : cache.failed = false) (valid : context.tx.Serializable) (trace : WitnessTrace) (witness : Stack)
    (outcome : LocalOutcome algorithms trace context references first pub witness)
    (bounded : ∀ query, (queryBytes algorithms.hash256 context
      (referencePool algorithms.scriptHash references) first pub query).length ≤ bound)
    (included : ∀ query ∈ queries (traceTypes trace),
      (FlatAgreement.actualInput algorithms context references first pub query (bounded query)).val ∈
        requested (evalWithAnswerFn (QueryImpl.ofFn source) client))
    (componentBound : ∀ input ∈ ComponentDependencies.inputs context, input.length ≤ bound)
    (components : ∀ input (member : input ∈ ComponentDependencies.inputs context),
      ofBytes input (componentBound input member) ∈ requested (evalWithAnswerFn (QueryImpl.ofFn source) client)) :
    ∃ run : AllModeSelector.Run bound Result,
      run.alpha = alpha ∧ run.beta = beta ∧
      run.flat = PrefixCounting.flat bound (referencePool algorithms.scriptHash references) first pub fits outside answers ∧
      run.client = compile bound enough (shaComplete enough requested client) ∧
      run.result = ((evalWithAnswerFn (QueryImpl.ofFn source) client,
        relabel enough (tableQueryLog (shaComplete enough requested client) source)), cache) ∧
      run.before = PrefixCounting.before
        (PrivateBlockPrefix.nineMask (AlternativeSelector.targets (referencePool algorithms.scriptHash references)
          first pub fits (ofContext algorithms.hash256 context))) run.result.1.2 ∧
      Outcome enough run (tableQueryLog (shaComplete enough requested client) source) algorithms context
        references supported pub fits outside answers trace witness := by
  let pool := referencePool algorithms.scriptHash references
  let fields := ofContext algorithms.hash256 context
  let targets := AlternativeSelector.targets pool first pub fits fields
  let flat := PrefixCounting.flat bound pool first pub fits outside answers
  let original := evalWithAnswerFn (QueryImpl.ofFn source) client
  let raw := tableQueryLog (shaComplete enough requested client) source
  let result := ((original, relabel enough raw), cache)
  have zeroRequested : (targets 0).val ∈ requested original := by
    have chosen := included ((0 : Fin 9), (1 : UInt8)) (canonical_mem (traceTypes trace) 0)
    have same : (FlatAgreement.actualInput algorithms context references first pub (0, 1) (bounded (0, 1))).val =
        (targets 0).val := bytes_injective bound rfl
    rwa [same] at chosen
  have firstReceipt := (ComponentCompletion.completed_receipts enough requested client source (targets 0).val zeroRequested).1
  have mapped : (⟨queryEquiv bound enough (targets 0).val, source (targets 0).val⟩ : Sigma (splitSpec bound)) ∈
      relabel enough raw := List.mem_map.mpr ⟨_, firstReceipt, rfl⟩
  rw [queryEquiv_outside] at mapped
  obtain ⟨gate, value, before, after, split, free⟩ :=
    FirstCanonicalBlock.first_nine targets result.1.2 ⟨0, source (targets 0).val, mapped⟩
  let run := SelectorRun.ofSplit alpha beta flat (compile bound enough (shaComplete enough requested client))
    result returned good targets gate value before after split free
  have sameBefore : run.before = PrefixCounting.before (PrivateBlockPrefix.nineMask targets) run.result.1.2 := by
    rw [before_cut]
    exact (CanonicalBoundary.cut_eq targets result.1.2 gate value before after split free).symm
  have consistent := ObservedCompletion.history_consistent enough (shaComplete enough requested client)
    source algorithms sameSource
  have allCovered := ObservedCompletion.completed_covers enough requested client source context componentBound components
  have prefixCovered (noPrediction : ¬ PastInputPrediction.Prediction bytes raw) :
      ObservedContexts.CoversAll (ObservedCompletion.history enough (unlabel enough run.before)) context := by
    have firstCanonical := FirstCanonicalBlock.first_receipt targets result.1.2 gate value before after split free
    have firstPhysical : CausalAliases.FirstReceipt (relabel enough raw)
        (queryEquiv bound enough (targets gate).val) value before := by
      rw [queryEquiv_outside]
      exact firstCanonical
    exact CausalByteHistory.all_fields_known_before enough raw source
      (ObservedCompletion.raw_receipts (shaComplete enough requested client) source) algorithms sameSource
      context (actualGateContext pool first pub gate) (targets gate).val rfl value before firstPhysical
      (fun input member => allCovered input (List.mem_append_left _ member)) noPrediction
  refine ⟨run, rfl, rfl, rfl, rfl, rfl, sameBefore, ?_⟩
  exact local_recorded enough run raw rfl algorithms consistent context references supported pub fits outside answers
    rfl sameBefore prefixCovered allCovered valid trace witness
    (completed_known enough requested client source algorithms context references first pub trace bounded included) outcome

/-- Concrete data for one completed coupling execution. Its premises are
exact execution equality, bounded byte inputs and actual request inclusion;
there is no assumed acceptance-to-counting or oracle-locality implication. -/
structure Completion (bound : Nat) (Result : Type) (algorithms : OracleSoundness.Algorithms)
    (context : Context) (references : Fin 113 → ReferenceOpening) (first : Nat) (pub : Bytes)
    (trace : WitnessTrace) where
  enough : 32 ≤ bound
  client : OracleComp (byteSpec bound) Result
  requested : Result → List (Input bound)
  source : Input bound → Middle
  sameSource : ∀ input, source input = algorithms.sha256 (bytes input)
  alpha : Outside32 bound → Middle
  beta : Middle → Middle
  fits : blockBound (referencePool algorithms.scriptHash references) first pub ≤ bound
  outside : CanonicalBlocks.Other bound (referencePool algorithms.scriptHash references) first pub fits → Word
  answers : AdaptiveBlocks.Answers Fields
  cache : Cache (Outside32 bound) Middle
  returned : ((evalWithAnswerFn (QueryImpl.ofFn source) client,
      relabel enough (tableQueryLog (shaComplete enough requested client) source)), cache) =
    PrefixCounting.observation alpha beta
      (PrefixCounting.flat bound (referencePool algorithms.scriptHash references) first pub fits outside answers)
      (compile bound enough (shaComplete enough requested client)) (empty _ _)
  good : cache.failed = false
  bounded : ∀ query, (queryBytes algorithms.hash256 context
    (referencePool algorithms.scriptHash references) first pub query).length ≤ bound
  included : ∀ query ∈ queries (traceTypes trace),
    (FlatAgreement.actualInput algorithms context references first pub query (bounded query)).val ∈
      requested (evalWithAnswerFn (QueryImpl.ofFn source) client)
  componentBound : ∀ input ∈ ComponentDependencies.inputs context, input.length ≤ bound
  components : ∀ input (member : input ∈ ComponentDependencies.inputs context),
    ofBytes input (componentBound input member) ∈ requested (evalWithAnswerFn (QueryImpl.ofFn source) client)

def Completion.Transfers {bound : Nat} {Result : Type} {algorithms : OracleSoundness.Algorithms}
    {context : Context} {references : Fin 113 → ReferenceOpening} {first : Nat} {pub : Bytes}
    {trace : WitnessTrace} (data : Completion bound Result algorithms context references first pub trace)
    (supported : first ∈ [55, 56, 57, 58]) (witness : Stack) : Prop :=
  ∃ run : AllModeSelector.Run bound Result,
    run.alpha = data.alpha ∧ run.beta = data.beta ∧
    run.flat = PrefixCounting.flat bound (referencePool algorithms.scriptHash references) first pub data.fits
      data.outside data.answers ∧
    run.client = compile bound data.enough (shaComplete data.enough data.requested data.client) ∧
    run.result = ((evalWithAnswerFn (QueryImpl.ofFn data.source) data.client,
      relabel data.enough (tableQueryLog (shaComplete data.enough data.requested data.client) data.source)), data.cache) ∧
    run.before = PrefixCounting.before
      (PrivateBlockPrefix.nineMask (AlternativeSelector.targets (referencePool algorithms.scriptHash references)
        first pub data.fits (ofContext algorithms.hash256 context))) run.result.1.2 ∧
    Outcome data.enough run (tableQueryLog (shaComplete data.enough data.requested data.client) data.source)
      algorithms context references supported pub data.fits data.outside data.answers trace witness

theorem Completion.transfers {bound : Nat} {Result : Type} {algorithms : OracleSoundness.Algorithms}
    {context : Context} {references : Fin 113 → ReferenceOpening} {first : Nat} {pub : Bytes}
    {trace : WitnessTrace} (data : Completion bound Result algorithms context references first pub trace)
    (supported : first ∈ [55, 56, 57, 58]) (witness : Stack) (valid : context.tx.Serializable)
    (outcome : LocalOutcome algorithms trace context references first pub witness) :
    data.Transfers supported witness :=
  completed_local data.enough data.client data.requested data.source algorithms data.sameSource data.alpha data.beta
    context references supported pub data.fits data.outside data.answers data.cache data.returned data.good valid trace
    witness outcome data.bounded data.included data.componentBound data.components

def UniversalOutcome (algorithms : OracleSoundness.Algorithms) (trace : WitnessTrace) (context : Context)
    (references : Fin 113 → ReferenceOpening) {first : Nat} (supported : first ∈ [55, 56, 57, 58])
    (pub : Bytes) (witness : Stack) : Prop :=
  ∀ (bound : Nat) (Result : Type) (data : Completion bound Result algorithms context references first pub trace),
    data.Transfers supported witness

/-- The original Prepared object, P2WSH bytes and all authentication
exceptions remain attached to the accepted raw spend. Its authenticated
branch now transfers to the actual first-prefix event for every supplied
completed execution with that same source result and trace. -/
def RawResult (algorithms : OracleSoundness.Algorithms) (references : Fin 113 → ReferenceOpening)
    {first : Nat} (supported : first ∈ [55, 56, 57, 58]) (pub raw : Bytes) (index : Nat)
    (coins : UtxoSet) : Prop :=
  ∃ prepared : Prepared raw index coins,
    prepare raw index coins = some prepared ∧
    prepared.output.script = p2wsh algorithms.sha256
      (fullBytes (referencePool algorithms.scriptHash references) first pub) ∧
    ((∃ (actual : Bytes) (stack : Stack), prepared.wire = stack.reverse ++ [actual] ∧
        actual.length ≤ 10000 ∧ prepared.input.scriptSig = [] ∧
        HashCollision algorithms.sha256 (fullBytes (referencePool algorithms.scriptHash references) first pub) actual) ∨
      ∃ witness : Stack, prepared.wire = witness.reverse ++
          [fullBytes (referencePool algorithms.scriptHash references) first pub] ∧
        prepared.input.scriptSig = [] ∧ prepared.wire.length = 45 ∧
        (∀ item ∈ witness, item.length ≤ 520) ∧
        ∃ trace : WitnessTrace,
          trace.Valid (algorithms.environment prepared.context) (referencePool algorithms.scriptHash references)
            first pub witness ∧
          ((OracleSoundness.Authenticated algorithms trace prepared.context references first pub witness ∧
              LocalOutcome algorithms trace prepared.context references first pub witness ∧
              UniversalOutcome algorithms trace prepared.context references supported pub witness) ∨
            OpeningCollision algorithms.scriptHash references trace.frames ∨
              OracleSoundness.TagCollision algorithms references witness))

theorem generated_spend_prefix (algorithms : OracleSoundness.Algorithms)
    (references : Fin 113 → ReferenceOpening) {first : Nat}
    (supported : first ∈ [55, 56, 57, 58]) (pub : Bytes) (pubSize : pub.length ≤ 75)
    (raw : Bytes) (index : Nat) (coins : UtxoSet)
    (accepted : OracleSoundness.verifyGenerated algorithms (referencePool algorithms.scriptHash references)
      first pub raw index coins = true) : RawResult algorithms references supported pub raw index coins := by
  obtain ⟨prepared, found, locking, cases⟩ := generated_spend_locality algorithms references
    supported pub pubSize raw index coins accepted
  refine ⟨prepared, found, locking, ?_⟩
  rcases cases with collision | sound
  · exact Or.inl collision
  · obtain ⟨witness, wire, empty, length, items, trace, valid, cases⟩ := sound
    refine Or.inr ⟨witness, wire, empty, length, items, trace, valid, ?_⟩
    rcases cases with authenticated | collision
    · refine Or.inl ⟨authenticated.1, authenticated.2, ?_⟩
      intro bound Result data
      exact data.transfers supported witness (prepared.tx.toSighash_serializable prepared.wellFormed) authenticated.2
    · exact Or.inr collision

end PQSBImprove.Security.AcceptedPrefix
