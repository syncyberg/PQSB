/- Transfer the actual accepted witness into the retained-history curve
event. The counted target remains its concrete prepared context, rather
than an unspecified queried block. Authentication, original prior requests,
raw retained-history bad events and duplicate inputs remain explicit.
Erasure prediction probability is discharged by a separate chronological
argument, never by sublist monotonicity. -/
import PQSBImprove.Security.RetainedSelectorRun
import PQSBImprove.Security.RetainedScanCounting
import PQSBImprove.Security.RestoredAcceptedSpend

namespace PQSBImprove.Security.RetainedAcceptance
open OracleComp OracleSpec Selection Segwit Sighash CanonicalFields
open Transaction OracleDisclosure WitnessLocality FixedQueries Curve.DigestSampling
open TypedHashChain ByteOracleDomains ByteDoubleHash CausalByteHistory LazyDoubleHash
open Introspection.Malleable

variable {bound : Nat} {Result Value : Type}

/-- Digest-history consistency follows from the two actual raw responses
at each member, including histories obtained by retained-prefix replay. -/
theorem history_consistent (enough : 32 ≤ bound) (raw : QueryLog (byteSpec bound))
    (source : Input bound → Middle) (algorithms : OracleSoundness.Algorithms)
    (sameSource : ∀ input, source input = algorithms.sha256 (bytes input))
    (recorded : ∀ entry ∈ raw, source entry.1 = entry.2) :
    ObservedContexts.Consistent algorithms.hash256 (ObservedCompletion.history enough raw) := by
  rintro ⟨input, value⟩ member
  obtain ⟨outer, middle, sameInput, first, second⟩ :=
    (ObservedCompletion.history_member_iff enough raw input value).mp member
  have firstReply := recorded ⟨outer, middle⟩ first
  have secondReply := recorded ⟨encoded enough middle, value⟩ second
  rw [sameSource, sameInput] at firstReply
  rw [sameSource, bytes_encoded] at secondReply
  change algorithms.sha256 (List.ofFn (algorithms.sha256 input)) = value
  rw [firstReply]
  exact secondReply

theorem evidence_known (enough : 32 ≤ bound) (tables : FullTables bound)
    (references : Fin 113 → ReferenceOpening) (first : Nat) (pub : Bytes) (coins : UtxoSet)
    (candidate : Value → RawAcceptedPrefix.Candidate) (result : RawAcceptedPrefix.Result bound candidate coins)
    (post raw : QueryLog (byteSpec bound))
    (evidence : RestoredAcceptedSpend.Evidence enough tables references first pub coins candidate result post)
    (included : post ⊆ raw) :
    ∀ input ∈ byteQueries (OraclePrimitives.algorithms tables) evidence.checked.reported.prepared.context
      references first pub evidence.checked.trace,
      ObservedContexts.Known (ObservedCompletion.history enough raw) input := by
  intro input member
  obtain ⟨actual, same, firstReceipt, secondReceipt⟩ := RestoredAcceptedSpend.Evidence.witness_receipts enough tables references first pub coins candidate result post evidence input member
  exact ⟨_, (ObservedCompletion.history_member_iff enough raw input _).mpr
    ⟨actual, tables.1 actual, same, included firstReceipt, included secondReceipt⟩⟩

theorem evidence_completed (enough : 32 ≤ bound) (tables : FullTables bound)
    (references : Fin 113 → ReferenceOpening) (first : Nat) (pub : Bytes) (coins : UtxoSet)
    (candidate : Value → RawAcceptedPrefix.Candidate) (result : RawAcceptedPrefix.Result bound candidate coins)
    (post raw : QueryLog (byteSpec bound))
    (evidence : RestoredAcceptedSpend.Evidence enough tables references first pub coins candidate result post)
    (included : post ⊆ raw) :
    ObservedContexts.Covers (ObservedCompletion.history enough raw) evidence.checked.reported.prepared.context := by
  intro input member
  obtain ⟨actual, same, firstReceipt, secondReceipt⟩ := RestoredAcceptedSpend.Evidence.component_receipts enough tables references first pub coins candidate result post evidence input member
  exact ⟨_, (ObservedCompletion.history_member_iff enough raw input _).mpr
    ⟨actual, tables.1 actual, same, included firstReceipt, included secondReceipt⟩⟩

/-- The prefix's ALL coverage is derived from the same completed receipts
and the actual first canonical input. It is not an independent semantic
condition on the retained representative. -/
theorem prefix_covered (enough : 32 ≤ bound) (run : AllModeSelector.Run bound Result)
    (raw : QueryLog (byteSpec bound)) (sameLog : run.result.1.2 = relabel enough raw)
    (source : Input bound → Middle) (algorithms : OracleSoundness.Algorithms)
    (sameSource : ∀ input, source input = algorithms.sha256 (bytes input))
    (recorded : ∀ entry ∈ raw, source entry.1 = entry.2)
    (context : Context) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound)
    (sameBefore : run.before = PrefixCounting.before
      (PrivateBlockPrefix.nineMask (AlternativeSelector.targets pool first pub fits (ofContext algorithms.hash256 context))) run.result.1.2)
    (present : ∃ gate value, (⟨Sum.inl (CanonicalBlocks.input bound pool first pub fits
      (ofContext algorithms.hash256 context, gate)), value⟩ : Sigma (splitSpec bound)) ∈ run.result.1.2)
    (completed : ObservedContexts.Covers (ObservedCompletion.history enough raw) context)
    (noPrediction : ¬ PastInputPrediction.Prediction bytes raw) :
    ObservedContexts.CoversAll (ObservedCompletion.history enough (unlabel enough run.before)) context := by
  let targets := AlternativeSelector.targets pool first pub fits (ofContext algorithms.hash256 context)
  obtain ⟨gate, value, before, after, split, free⟩ := FirstCanonicalBlock.first_nine targets run.result.1.2 present
  have cut := CanonicalBoundary.cut_eq targets run.result.1.2 gate value before after split free
  have beforeEq : run.before = before := by
    rw [sameBefore, AcceptedPrefix.before_cut]
    exact cut
  have firstReceipt := FirstCanonicalBlock.first_receipt targets run.result.1.2 gate value before after split free
  rw [sameLog, ← beforeEq] at firstReceipt
  let input := (targets gate).val
  have sourceFirst : CausalAliases.FirstReceipt (relabel enough raw) (queryEquiv bound enough input) value run.before := by
    simpa only [input, queryEquiv_outside] using firstReceipt
  apply all_fields_known_before enough raw source recorded algorithms sameSource context
    (actualGateContext pool first pub gate) input rfl value run.before sourceFirst
  · intro component member
    exact completed component (List.mem_append_left _ member)
  · exact noPrediction

attribute [local irreducible] PQSB.pairsD Curve.affineFiber Curve.reducedFiber Curve.curveData
  PQSB.tagArrangementCount PQSB.arrNum PQSB.IsTagArrangement PQSB.RelaxedAccepts
  successes queryEvents Curve.PriorDigestSet

private theorem combined_counted (references : Fin 113 → ReferenceOpening) {first : Nat}
    (supported : first ∈ [55, 56, 57, 58]) (openings tags : Finset (Fin 113))
    (alternatives : AlternativeWords) (words : AllWords)
    (counted : combine alternatives words ∈ successes (queryEvents references first openings tags)) :
    reduceVector words ∈ AdaptiveBlocks.event (countingParameters references supported openings tags) alternatives := by
  simp only [successes, Finset.mem_filter, Finset.mem_univ, true_and,
    allAnswers_combine, alternativeAnswers_combine] at counted
  simpa only [queryEvents, AdaptiveBlocks.event, countingParameters] using counted

def Outcome (enough : 32 ≤ bound) (run : AllModeSelector.Run bound Result)
    (raw : QueryLog (byteSpec bound)) (algorithms : OracleSoundness.Algorithms)
    (context : Context) (references : Fin 113 → ReferenceOpening) {first : Nat}
    (supported : first ∈ [55, 56, 57, 58]) (pub : Bytes)
    (fits : blockBound (referencePool algorithms.scriptHash references) first pub ≤ bound)
    (answers : AdaptiveBlocks.Answers Fields) (trace : WitnessTrace) (witness : Stack) : Prop :=
    ∃ payload : OracleDisclosure.Payload, ∃ remaining : List (Fin 113),
      payload.Matches trace witness ∧
      PQSB.tagPoolRunDepth (List.finRange 113) trace.depths = some (payload.openingIndices, payload.tagIndices, remaining) ∧
      PQSB.TagAccepts 113 payload.openingIndices payload.tagIndices ∧
      ∀ (count : Nat) (openings tags : Finset (Fin 113))
        (transcript : Requests (HashChain.Sel 113 1) (HashChain.Val Item Item) count),
        DerivableIndices.PriorRequests (tables algorithms) (secrets references) openings tags transcript →
        (¬ payload.Derivable algorithms transcript) ∨
        (¬ Function.Injective (HashChain.commit (liftTable (tables algorithms)) (secrets references))) ∨
        PastInputPrediction.Prediction bytes raw ∨ ObservedCompletion.RawCollision raw ∨
        Transaction.UniqueInputs.check context.tx ≠ true ∨
        reduceVector (answers (ofContext algorithms.hash256 context)) ∈
          AdaptiveBlocks.event (countingParameters references supported openings tags)
            (AlternativeSelector.alternatives enough (referencePool algorithms.scriptHash references) first pub fits
              run.beta run.flat run.before (ofContext algorithms.hash256 context))

/-- The exact prepared-context block, with the same trace/payload and
actual prior transcript, satisfies the finite counting event. No honest
SourcePass predicate is imposed on the forged witness. -/
theorem local_hit (enough : 32 ≤ bound) (run : AllModeSelector.Run bound Result)
    (raw : QueryLog (byteSpec bound)) (sameLog : run.result.1.2 = relabel enough raw)
    (algorithms : OracleSoundness.Algorithms)
    (consistent : ObservedContexts.Consistent algorithms.hash256 (ObservedCompletion.history enough raw))
    (context : Context) (references : Fin 113 → ReferenceOpening) {first : Nat}
    (supported : first ∈ [55, 56, 57, 58]) (pub : Bytes)
    (fits : blockBound (referencePool algorithms.scriptHash references) first pub ≤ bound)
    (outside : CanonicalBlocks.Other bound (referencePool algorithms.scriptHash references) first pub fits → Word)
    (answers : AdaptiveBlocks.Answers Fields)
    (sameFlat : run.flat = PrefixCounting.flat bound (referencePool algorithms.scriptHash references) first pub fits outside answers)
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
    Outcome enough run raw algorithms context references supported pub fits answers trace witness := by
  unfold Outcome
  classical
  obtain ⟨payload, remaining, corresponds, indexed, arranged, priorOutcome⟩ := outcome
  refine ⟨payload, remaining, corresponds, indexed, arranged, ?_⟩
  intro count openings tags transcript prior
  rcases priorOutcome count openings tags transcript prior with nonderivable | collision | counted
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
          have agreement := AcceptedPrefix.receipt_agreement enough run raw sameLog algorithms consistent
            context references first pub trace known
          have member := counted _ (bytes_agree algorithms context references first pub trace
            (FlatAgreement.flatWord run.flat) agreement)
          have free : FirstCanonicalBlock.Free (AlternativeSelector.targets
              (referencePool algorithms.scriptHash references) first pub fits (ofContext algorithms.hash256 context)) run.before := by
            rw [sameBefore]
            exact PrefixCounting.before_nine_free _ _
          have combined := AlternativeSelector.combined_actual enough (referencePool algorithms.scriptHash references)
            first pub fits run raw sameLog algorithms.hash256 consistent context (covered predicted) completed valid unique free predicted collided
          rw [← combined, sameFlat, AcceptedPrefix.canonical_answers] at member
          have conclusion := combined_counted references supported openings tags _ _ member
          rw [← sameFlat] at conclusion
          exact conclusion
        · exact Or.inl unique

/-- Actual charged metadata supplies every premise used by locality. The
retained source interpretation is the one proved by RetainedSelectorRun;
no counted event, trace validity, or representative equality is supplied. -/
theorem evidence_outcome (enough : 32 ≤ bound) (run : AllModeSelector.Run bound Result)
    (raw : QueryLog (byteSpec bound)) (sameLog : run.result.1.2 = relabel enough raw)
    (tables : FullTables bound) (recorded : ∀ entry ∈ raw, tables.1 entry.1 = entry.2)
    (references : Fin 113 → ReferenceOpening) {first : Nat} (supported : first ∈ [55, 56, 57, 58])
    (pub : Bytes) (coins : UtxoSet) (candidate : Value → RawAcceptedPrefix.Candidate)
    (result : RawAcceptedPrefix.Result bound candidate coins) (post : QueryLog (byteSpec bound))
    (evidence : RestoredAcceptedSpend.Evidence enough tables references first pub coins candidate result post)
    (included : post ⊆ raw)
    (fits : blockBound (referencePool (OraclePrimitives.algorithms tables).scriptHash references) first pub ≤ bound)
    (outside : CanonicalBlocks.Other bound (referencePool (OraclePrimitives.algorithms tables).scriptHash references) first pub fits → Word)
    (answers : AdaptiveBlocks.Answers Fields)
    (sameFlat : run.flat = PrefixCounting.flat bound
      (referencePool (OraclePrimitives.algorithms tables).scriptHash references) first pub fits outside answers)
    (sameBefore : run.before = PrefixCounting.before
      (PrivateBlockPrefix.nineMask (AlternativeSelector.targets
        (referencePool (OraclePrimitives.algorithms tables).scriptHash references) first pub fits
        (ofContext (OraclePrimitives.algorithms tables).hash256 evidence.checked.reported.prepared.context))) run.result.1.2) :
    Outcome enough run raw (OraclePrimitives.algorithms tables) evidence.checked.reported.prepared.context
      references supported pub fits answers evidence.checked.trace evidence.checked.reported.witness ∨
      OpeningCollision (OraclePrimitives.algorithms tables).scriptHash references evidence.checked.trace.frames ∨
      OracleSoundness.TagCollision (OraclePrimitives.algorithms tables) references evidence.checked.reported.witness := by
  have sameSource (input : Input bound) : tables.1 input = (OraclePrimitives.algorithms tables).sha256 (bytes input) := by
    rw [GeneratedRecovered.algorithms_eq]
    exact CompletionExecution.algorithms_source _ _ input
  have consistent := history_consistent enough raw tables.1 (OraclePrimitives.algorithms tables) sameSource recorded
  have known := evidence_known enough tables references first pub coins candidate result post raw evidence included
  have completed := evidence_completed enough tables references first pub coins candidate result post raw evidence included
  have canonicalKnown := known _ (List.mem_map.mpr
    ⟨((0 : Fin 9), (1 : UInt8)), canonical_mem (traceTypes evidence.checked.trace) 0, rfl⟩)
  obtain ⟨value, member⟩ := AcceptedPrefix.canonical_present enough run raw sameLog
    (referencePool (OraclePrimitives.algorithms tables).scriptHash references) first pub fits
    (ofContext (OraclePrimitives.algorithms tables).hash256 evidence.checked.reported.prepared.context) 0 canonicalKnown
  have covered := prefix_covered enough run raw sameLog tables.1 (OraclePrimitives.algorithms tables) sameSource recorded
    evidence.checked.reported.prepared.context (referencePool (OraclePrimitives.algorithms tables).scriptHash references)
    first pub fits sameBefore ⟨0, value, member⟩ completed
  rcases RestoredAcceptedSpend.Evidence.locality enough tables references supported pub coins candidate result post evidence
    with valid | collision
  · exact Or.inl (local_hit enough run raw sameLog (OraclePrimitives.algorithms tables) consistent
      evidence.checked.reported.prepared.context references supported pub fits outside answers sameFlat sameBefore
      covered completed (evidence.checked.reported.prepared.tx.toSighash_serializable evidence.checked.reported.prepared.wellFormed)
      evidence.checked.trace evidence.checked.reported.witness known valid.2)
  · exact Or.inr collision

/-- The local counted target and the actual post receipt instantiate the
bounded retained-history tester. The released target remains a separate
branch; it is never silently treated as a fresh uniform block. -/
theorem returned_hit {Before After : Type} {n : Nat}
    (bound : Nat) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound) (enough : 32 ≤ bound)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Word)
    (pre : OracleComp (splitSpec bound) Before)
    (labels : VirtualScanPrefix.Observation bound Before → List (Bool × (Outside32 bound ⊕ Middle)))
    (released : VirtualScanPrefix.Observation bound Before → Fields)
    (post : VirtualScanPrefix.Observation bound Before → OracleComp (splitSpec bound) After)
    (offered : AllWords) (parameters : AdaptiveBlocks.Parameters n) (answers : AdaptiveBlocks.Answers Fields)
    (target : Fields) (run : AllModeSelector.Run bound Result)
    (sameBeta : run.beta = beta)
    (sameFlat : run.flat = PrefixCounting.flat bound pool first pub fits outside
      (VirtualScanPrefix.patched bound pool first pub fits alpha beta outside pre released offered answers))
    (sameBefore : run.before = RetainedScanCounting.prefixOf bound pool first pub fits alpha beta outside
      pre labels released post offered target answers)
    (present : ∃ gate value, (⟨Sum.inl (CanonicalBlocks.input bound pool first pub fits (target, gate)), value⟩ : Sigma (splitSpec bound)) ∈
      (RetainedScanCounting.after bound pool first pub fits alpha beta outside pre labels released post offered answers).1.2)
    (different : target ≠ released (VirtualScanPrefix.before bound pool first pub fits alpha beta outside pre answers))
    (counted : reduceVector ((VirtualScanPrefix.patched bound pool first pub fits alpha beta outside pre released offered answers) target) ∈
      AdaptiveBlocks.event parameters (AlternativeSelector.alternatives enough pool first pub fits run.beta run.flat run.before target)) :
    RetainedScanCounting.ReturnedHit bound pool first pub fits enough alpha beta outside
      pre labels released post offered parameters answers := by
  obtain ⟨gate, value, known⟩ := present
  refine ⟨target, gate, value, known, different, ?_⟩
  simpa only [RetainedScanCounting.alternatives, sameBeta, sameFlat, sameBefore] using counted

end PQSBImprove.Security.RetainedAcceptance
