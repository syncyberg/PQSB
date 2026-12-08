/- Classify the actual retained accepted witness after discharging its
same-source authentication and raw-history exceptions. Reuse of the released
context and duplicate inputs remain explicit successful branches. Bare
verifier acceptance is never asserted to have negligible probability. -/
import PQSBImprove.Security.DerivedRetainedSpend

namespace PQSBImprove.Security.RetainedSpendClassification
open OracleComp OracleSpec Selection Segwit Sighash CanonicalFields Transaction
open TypedHashChain ByteOracleDomains ByteDoubleHash LazyDoubleHash CausalByteHistory
open Curve.DigestSampling FixedQueries OracleDisclosure WitnessLocality
open Introspection.Malleable RetainedCountedSpend

variable {bound : Nat}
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

attribute [local irreducible] WitnessTrace.Valid PrefixCounting.observation RawAcceptedPrefix.complete

theorem classified (enough : 32 ≤ bound) (tables : FullTables bound)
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
    (openings tags : Finset (Fin 113))
    (prior : DerivableIndices.PriorRequests (OracleDisclosure.tables (OraclePrimitives.algorithms tables))
      (OracleDisclosure.secrets references) openings tags priorTranscript)
    (noPrediction : ¬ PastInputPrediction.Prediction bytes
      (raw pool first pub fits alpha beta outside pre labels released coins candidate post offered answers enough))
    (noCollision : ¬ ObservedCompletion.RawCollision
      (raw pool first pub fits alpha beta outside pre labels released coins candidate post offered answers enough)) :
    (¬ (WitnessPayloadDecoder.decode (OraclePrimitives.algorithms tables) pool evidence.checked.reported.witness).Derivable
      (OraclePrimitives.algorithms tables) priorTranscript) ∨
    UniqueInputs.check evidence.checked.reported.prepared.context.tx ≠ true ∨
    ofContext (OraclePrimitives.algorithms tables).hash256 evidence.checked.reported.prepared.context =
      released (VirtualScanPrefix.before bound pool first pub fits alpha beta outside pre answers) ∨
    RetainedScanCounting.ReturnedHit bound pool first pub fits enough alpha beta outside pre labels released post offered
      (countingParameters references supported openings tags) answers := by
  have result := DerivedRetainedSpend.evidence_counted pool first pub fits alpha beta outside pre labels released
    coins candidate post offered answers enough tables references supported poolEq retained unchanged invariant good
    sourceEq evidence unique priorTranscript prior.1
  rcases result with nonderivable | outcome
  · exact Or.inl nonderivable
  · obtain ⟨payload, _, corresponds, _, _, priorOutcome⟩ := outcome
    have uniqueCommit : Function.Injective (HashChain.commit (liftTable (OracleDisclosure.tables (OraclePrimitives.algorithms tables)))
        (OracleDisclosure.secrets references)) := by
      rw [OracleDisclosure.commit_eq]
      intro left right same
      apply unique
      rw [poolEq]
      exact List.ofFn_inj.mp (congrArg bytes same)
    rcases priorOutcome requestCount openings tags priorTranscript prior with nonderivable | collision | predicted | collided | duplicate | equal | counted
    · exact Or.inl (WitnessPayloadDecoder.decoded_nonderivable (OraclePrimitives.algorithms tables) pool unique
        evidence.checked.reported.prepared.context first pub evidence.checked.reported.witness
        (WitnessPayloadDecoder.bounded_of_items _ evidence.checked.bounded) evidence.checked.trace
        (by
          have verified := evidence.checked.valid
          rw [← poolEq] at verified
          exact verified) priorTranscript ⟨payload, corresponds, nonderivable⟩)
    · exact False.elim (collision uniqueCommit)
    · exact False.elim (noPrediction predicted)
    · exact False.elim (noCollision collided)
    · exact Or.inr (Or.inl duplicate)
    · exact Or.inr (Or.inr (Or.inl equal))
    · exact Or.inr (Or.inr (Or.inr counted))

/-- A good actual accepted post with visible retained raw safety has only
base nonderivability, duplicate-input, released-context or curve-hit branches.
The trace and every receipt are constructed from the actual verifier result. -/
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
    ∀ openings tags : Finset (Fin 113),
    DerivableIndices.PriorRequests (OracleDisclosure.tables (OraclePrimitives.algorithms tables))
      (OracleDisclosure.secrets references) openings tags priorTranscript →
    ¬ PastInputPrediction.Prediction bytes
      (raw pool first pub fits alpha beta outside pre labels released coins candidate post offered answers (by omega)) →
    ¬ ObservedCompletion.RawCollision
      (raw pool first pub fits alpha beta outside pre labels released coins candidate post offered answers (by omega)) →
    result.2.failed = false → result.1.1.2.1 = true →
      pool = referencePool (OraclePrimitives.algorithms tables).scriptHash references →
      ∃ evidence : RestoredAcceptedSpend.Evidence (by omega) tables references first pub coins candidate result.1.1
          (unlabel (by omega) result.1.2),
        (¬ (WitnessPayloadDecoder.decode (OraclePrimitives.algorithms tables) pool evidence.checked.reported.witness).Derivable
          (OraclePrimitives.algorithms tables) priorTranscript) ∨
        UniqueInputs.check evidence.checked.reported.prepared.context.tx ≠ true ∨
        ofContext (OraclePrimitives.algorithms tables).hash256 evidence.checked.reported.prepared.context =
          released (VirtualScanPrefix.before bound pool first pub fits alpha beta outside pre answers) ∨
        RetainedScanCounting.ReturnedHit bound pool first pub fits (by omega) alpha beta outside pre labels released post offered
          (countingParameters references supported openings tags) answers := by
  dsimp only
  intro openings tags prior noPrediction noCollision good accepted poolEq
  let post := completedPost pool first pub coins candidate large terminal pubFits clients
  let result := actual pool first pub fits alpha beta outside pre labels released coins candidate post offered answers
  let tables : FullTables bound := (CompletionExecution.byteSource (by omega) result.2, terminal)
  have derived := DerivedRetainedSpend.accepted pool first pub fits alpha beta outside pre labels released coins candidate offered answers
    large terminal references supported pubFits clients retained unchanged invariant unique priorTranscript prior.1 good accepted poolEq
  rcases derived with collision | concluded
  · obtain ⟨left, right, value, leftMem, rightMem, different⟩ := collision
    have included := RetainedCountingRun.post_included bound pool first pub fits alpha beta outside pre labels released post offered
      (by omega : 32 ≤ bound) retained answers
    exact False.elim (noCollision ⟨left, right, value, included leftMem, included rightMem, different⟩)
  · obtain ⟨evidence, _⟩ := concluded
    refine ⟨evidence, ?_⟩
    exact classified pool first pub fits alpha beta outside pre labels released coins candidate post offered answers
      (by omega) tables references supported poolEq retained unchanged invariant good rfl evidence unique priorTranscript
      openings tags prior noPrediction noCollision

end PQSBImprove.Security.RetainedSpendClassification
