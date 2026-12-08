/- Close opening/tag authentication from the actual accepted witness and
honest transcript before applying retained-history counting. This eliminates
standalone authentication-collision branches; source, receipts, selected
prefix and all remaining raw/context exceptions are unchanged. -/
import PQSBImprove.Security.DerivedWitnessAuthentication
import PQSBImprove.Security.RetainedCountedSpend

namespace PQSBImprove.Security.DerivedRetainedSpend
open OracleComp OracleSpec Selection Segwit Sighash CanonicalFields Transaction
open TypedHashChain ByteOracleDomains ByteDoubleHash LazyDoubleHash CausalByteHistory
open Curve.DigestSampling FixedQueries OracleDisclosure WitnessLocality
open Introspection.Malleable RetainedAcceptance

variable {bound : Nat} {Result Value : Type}

/-- Actual receipt evidence and honest requests yield a base nonderivability
branch or the exact retained counted event, with no hash-authentication premise. -/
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
        (ofContext (OraclePrimitives.algorithms tables).hash256 evidence.checked.reported.prepared.context))) run.result.1.2)
    (unique : Function.Injective (referencePool (OraclePrimitives.algorithms tables).scriptHash references))
    {count : Nat} (transcript : Requests (HashChain.Sel 113 1) (HashChain.Val Item Item) count)
    (honest : DerivableIndices.HonestRequests (liftTable (OracleDisclosure.tables (OraclePrimitives.algorithms tables)))
      (OracleDisclosure.secrets references) transcript) :
    (¬ (WitnessPayloadDecoder.decode (OraclePrimitives.algorithms tables)
      (referencePool (OraclePrimitives.algorithms tables).scriptHash references) evidence.checked.reported.witness).Derivable
        (OraclePrimitives.algorithms tables) transcript) ∨
    RetainedAcceptance.Outcome enough run raw (OraclePrimitives.algorithms tables) evidence.checked.reported.prepared.context
      references supported pub fits answers evidence.checked.trace evidence.checked.reported.witness := by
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
  rcases DerivedWitnessAuthentication.alternative (OraclePrimitives.algorithms tables) references unique
    evidence.checked.reported.prepared.context first pub evidence.checked.reported.witness
    (WitnessPayloadDecoder.bounded_of_items _ evidence.checked.bounded) evidence.checked.trace evidence.checked.valid
    transcript honest supported with nonderivable | authenticated
  · exact Or.inl nonderivable
  · exact Or.inr (local_hit enough run raw sameLog (OraclePrimitives.algorithms tables) consistent
      evidence.checked.reported.prepared.context references supported pub fits outside answers sameFlat sameBefore
      covered completed (evidence.checked.reported.prepared.tx.toSighash_serializable evidence.checked.reported.prepared.wellFormed)
      evidence.checked.trace evidence.checked.reported.witness known
      (WitnessLocality.authenticated_locality _ _ _ _ _ _ _ evidence.checked.valid authenticated))

section Retained
open RetainedCountedSpend
variable {Before Value : Type}
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Word)
    (pre : OracleComp (splitSpec bound) Before)
    (labels : VirtualScanPrefix.Observation bound Before → List (Bool × (Outside32 bound ⊕ Middle)))
    (released : VirtualScanPrefix.Observation bound Before → Fields)
    (coins : UtxoSet) (candidate : Value → RawAcceptedPrefix.Candidate)
    (post : VirtualScanPrefix.Observation bound Before → OracleComp (splitSpec bound) (RawAcceptedPrefix.Result bound candidate coins))
    (offered : AllWords) (answers : AdaptiveBlocks.Answers Fields)

attribute [local irreducible] RawAcceptedPrefix.complete PrefixCounting.observation

/-- The literal retained execution reaches its counted tester or a decoded
base nonderivability event. Authentication exceptions have been discharged
using this same honest transcript and public pool. -/
theorem evidence_counted (enough : 32 ≤ bound) (tables : FullTables bound)
    (references : Fin 113 → ReferenceOpening) (supported : first ∈ [55, 56, 57, 58])
    (poolEq : pool = referencePool (OraclePrimitives.algorithms tables).scriptHash references)
    (retained : ∀ prior, RetainedScanPrefix.KeepsOuter (labels prior))
    (unchanged : RoutingPrefix.observe alpha beta
      (flat pool first pub fits alpha beta outside pre released offered answers)
      pre (PostRouting.state (empty _ _)) =
        VirtualScanPrefix.before bound pool first pub fits alpha beta outside pre answers)
    (invariant : (RestoredPostCache.restore alpha beta
      (flat pool first pub fits alpha beta outside pre released offered answers)
      (RetainedCountingRun.shadow bound pool first pub fits alpha beta outside pre labels answers)).Invariant)
    (good : (actual pool first pub fits alpha beta outside pre labels released coins candidate post offered answers).2.failed = false)
    (sourceEq : tables.1 = CompletionExecution.byteSource enough
      (actual pool first pub fits alpha beta outside pre labels released coins candidate post offered answers).2)
    (evidence : RestoredAcceptedSpend.Evidence enough tables references first pub coins candidate
      (actual pool first pub fits alpha beta outside pre labels released coins candidate post offered answers).1.1
      (unlabel enough (actual pool first pub fits alpha beta outside pre labels released coins candidate post offered answers).1.2))
    (unique : Function.Injective pool)
    {requestCount : Nat} (priorTranscript : Requests (HashChain.Sel 113 1) (HashChain.Val Item Item) requestCount)
    (honest : DerivableIndices.HonestRequests (liftTable (OracleDisclosure.tables (OraclePrimitives.algorithms tables)))
      (OracleDisclosure.secrets references) priorTranscript) :
    (¬ (WitnessPayloadDecoder.decode (OraclePrimitives.algorithms tables) pool evidence.checked.reported.witness).Derivable
      (OraclePrimitives.algorithms tables) priorTranscript) ∨
    RetainedCountedSpend.Outcome pool first pub fits alpha beta outside pre labels released coins candidate post offered answers enough
      (OraclePrimitives.algorithms tables) references supported evidence.checked.reported.prepared.context
      evidence.checked.trace evidence.checked.reported.witness := by
  subst pool
  let pool := referencePool (OraclePrimitives.algorithms tables).scriptHash references
  let target := ofContext (OraclePrimitives.algorithms tables).hash256 evidence.checked.reported.prepared.context
  have present := canonical_present pool first pub fits alpha beta outside pre labels released coins candidate post offered answers
    enough tables references rfl evidence
  obtain ⟨run, sameAlpha, sameBeta, sameFlat, sameClient, sameResult, sameValue, sameBefore, cut⟩ :=
    RetainedCountingRun.selector bound pool first pub fits alpha beta outside pre labels released post offered retained answers
      (by simpa only [flat] using unchanged) target (by simpa only [actual, flat] using good) present
  let rawLog := raw pool first pub fits alpha beta outside pre labels released coins candidate post offered answers enough
  have sameLog : run.result.1.2 = relabel enough rawLog := by
    rw [sameResult]
    exact (rename_inverse (queryEquiv bound enough).symm _).symm
  have recorded : ∀ entry ∈ rawLog, tables.1 entry.1 = entry.2 := by
    rw [sourceEq]
    exact RetainedCountingRun.source bound pool first pub fits alpha beta outside pre labels released post offered
      enough retained answers (by simpa only [flat] using invariant) (by simpa only [actual, flat] using good)
  have included : unlabel enough
      (actual pool first pub fits alpha beta outside pre labels released coins candidate post offered answers).1.2 ⊆ rawLog :=
    RetainedCountingRun.post_included bound pool first pub fits alpha beta outside pre labels released post offered enough retained answers
  have derived :=  DerivedRetainedSpend.evidence_outcome enough run rawLog sameLog tables recorded references supported pub coins candidate
    _ _ evidence included fits outside
    (VirtualScanPrefix.patched bound pool first pub fits alpha beta outside pre released offered answers) sameFlat cut unique priorTranscript honest
  rcases derived with nonderivable | outcome
  · exact Or.inl nonderivable
  · obtain ⟨payload, remaining, corresponds, positional, accepts, priorOutcome⟩ := outcome
    refine Or.inr ⟨payload, remaining, corresponds, positional, accepts, ?_⟩
    intro count openings tags transcript prior
    rcases priorOutcome count openings tags transcript prior with nonderivable | collision | predicted | collided | duplicate | counted
    · exact Or.inl nonderivable
    · exact Or.inr (Or.inl collision)
    · exact Or.inr (Or.inr (Or.inl predicted))
    · exact Or.inr (Or.inr (Or.inr (Or.inl collided)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl duplicate))))
    · apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr
      by_cases equal : target = released (VirtualScanPrefix.before bound pool first pub fits alpha beta outside pre answers)
      · exact Or.inl equal
      · exact Or.inr (RetainedAcceptance.returned_hit bound pool first pub fits enough alpha beta outside pre labels released post offered
          (countingParameters references supported openings tags) answers target run sameBeta sameFlat sameBefore present equal counted)

/-- The original caller result, prepared transaction and accepted trace
remain attached to the actual post execution in both branches. -/
noncomputable def Concluded (enough : 32 ≤ bound) (tables : FullTables bound)
    (references : Fin 113 → ReferenceOpening) (supported : first ∈ [55, 56, 57, 58])
    {requestCount : Nat} (priorTranscript : Requests (HashChain.Sel 113 1) (HashChain.Val Item Item) requestCount) : Prop :=
  ∃ evidence : RestoredAcceptedSpend.Evidence enough tables references first pub coins candidate
    (actual pool first pub fits alpha beta outside pre labels released coins candidate post offered answers).1.1
    (unlabel enough (actual pool first pub fits alpha beta outside pre labels released coins candidate post offered answers).1.2),
    (¬ (WitnessPayloadDecoder.decode (OraclePrimitives.algorithms tables) pool evidence.checked.reported.witness).Derivable
      (OraclePrimitives.algorithms tables) priorTranscript) ∨
    RetainedCountedSpend.Outcome pool first pub fits alpha beta outside pre labels released coins candidate post offered answers enough
      (OraclePrimitives.algorithms tables) references supported evidence.checked.reported.prepared.context
      evidence.checked.trace evidence.checked.reported.witness

/-- Accepted raw spending bytes construct the trace and receipts, then
split into decoded nonderivability or retained counting. Honest request
provenance and the same pool's uniqueness close authentication. -/
theorem accepted (large : 4000000 ≤ bound) (terminal : Input bound → Terminal)
    (references : Fin 113 → ReferenceOpening) (supported : first ∈ [55, 56, 57, 58])
    (pubFits : pub.length ≤ 75)
    (clients : VirtualScanPrefix.Observation bound Before → OracleComp (byteSpec bound) Value)
    (retained : ∀ prior, RetainedScanPrefix.KeepsOuter (labels prior))
    (unchanged : RoutingPrefix.observe alpha beta
      (flat pool first pub fits alpha beta outside pre released offered answers)
      pre (PostRouting.state (empty _ _)) =
        VirtualScanPrefix.before bound pool first pub fits alpha beta outside pre answers)
    (invariant : (RestoredPostCache.restore alpha beta
      (flat pool first pub fits alpha beta outside pre released offered answers)
      (RetainedCountingRun.shadow bound pool first pub fits alpha beta outside pre labels answers)).Invariant)
    (unique : Function.Injective pool)
    {requestCount : Nat} (priorTranscript : Requests (HashChain.Sel 113 1) (HashChain.Val Item Item) requestCount) :
    let post := completedPost pool first pub coins candidate large terminal pubFits clients
    let result := actual pool first pub fits alpha beta outside pre labels released coins candidate post offered answers
    let tables : FullTables bound := (CompletionExecution.byteSource (by omega) result.2, terminal)
    DerivableIndices.HonestRequests (liftTable (OracleDisclosure.tables (OraclePrimitives.algorithms tables)))
      (OracleDisclosure.secrets references) priorTranscript →
    result.2.failed = false → result.1.1.2.1 = true →
      pool = referencePool (OraclePrimitives.algorithms tables).scriptHash references →
      RawCollisionBound.Collision (unlabel (by omega) result.1.2) ∨
        Concluded pool first pub fits alpha beta outside pre labels released coins candidate post offered answers
          (by omega) tables references supported priorTranscript := by
  dsimp only
  intro honest good accepted poolEq
  let current := flat pool first pub fits alpha beta outside pre released offered answers
  let boundary := RetainedCountingRun.shadow bound pool first pub fits alpha beta outside pre labels answers
  let prior := VirtualScanPrefix.before bound pool first pub fits alpha beta outside pre answers
  let post := completedPost pool first pub coins candidate large terminal pubFits clients
  let result := actual pool first pub fits alpha beta outside pre labels released coins candidate post offered answers
  let tables : FullTables bound := (CompletionExecution.byteSource (by omega) result.2, terminal)
  have replayed := RestoredAcceptedSpend.recovered large terminal references pool supported pub pubFits coins candidate
    (clients prior) alpha beta current (RestoredPostCache.restore alpha beta current boundary) invariant
    (RestoredPostCache.consistent alpha beta current boundary).first
  have resultEq : PrefixCounting.observation alpha beta current
      (compile bound (by omega) (RawAcceptedPrefix.complete large terminal pool first pub pubFits coins candidate (clients prior)))
      (RestoredPostCache.restore alpha beta current (RoutingSafety.capture
        (RestoredPostCache.restore alpha beta current boundary))) = result := by
    rw [RestoredPostCache.capture_restore]
    rfl
  dsimp only at replayed
  rw [resultEq] at replayed
  have classified : RawCollisionBound.Collision (unlabel (by omega : 32 ≤ bound) result.1.2) ∨
      Nonempty (RestoredAcceptedSpend.Evidence (by omega) tables references first pub coins candidate
        result.1.1 (unlabel (by omega) result.1.2)) := replayed good accepted poolEq
  rcases classified with collision | evidence
  · exact Or.inl collision
  · obtain ⟨evidence⟩ := evidence
    refine Or.inr ⟨evidence, ?_⟩
    exact evidence_counted pool first pub fits alpha beta outside pre labels released coins candidate post offered answers
      (by omega) tables references supported poolEq retained unchanged invariant good rfl evidence unique priorTranscript honest

end Retained
end PQSBImprove.Security.DerivedRetainedSpend
