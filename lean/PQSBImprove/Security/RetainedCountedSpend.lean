/- Actual accepted post metadata reaches the retained-history counted event.
Every source receipt and selector prefix comes from the same restored post
and the proved retained execution. Released-block equality, authentication,
prior derivability and chronological raw exceptions remain explicit. -/
import PQSBImprove.Security.RetainedCountingRun

namespace PQSBImprove.Security.RetainedCountedSpend
open OracleComp OracleSpec Selection Segwit Sighash CanonicalFields Transaction
open TypedHashChain ByteOracleDomains ByteDoubleHash LazyDoubleHash CausalByteHistory
open Curve.DigestSampling FixedQueries OracleDisclosure WitnessLocality
open Introspection.Malleable

variable {bound : Nat} {Before Value : Type}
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

noncomputable def flat : Outside32 bound → Middle :=
  PrefixCounting.flat bound pool first pub fits outside
    (VirtualScanPrefix.patched bound pool first pub fits alpha beta outside pre released offered answers)

noncomputable def actual :
    ((RawAcceptedPrefix.Result bound candidate coins) × QueryLog (splitSpec bound)) × Cache (Outside32 bound) Middle :=
  PrefixCounting.observation alpha beta (flat pool first pub fits alpha beta outside pre released offered answers)
    (post (VirtualScanPrefix.before bound pool first pub fits alpha beta outside pre answers))
    (RestoredPostCache.restore alpha beta (flat pool first pub fits alpha beta outside pre released offered answers)
      (RetainedCountingRun.shadow bound pool first pub fits alpha beta outside pre labels answers))

noncomputable def raw (enough : 32 ≤ bound) : QueryLog (byteSpec bound) :=
  unlabel enough (PrefixCounting.observation alpha beta (flat pool first pub fits alpha beta outside pre released offered answers)
    (RetainedCountingRun.client bound pool first pub fits alpha beta outside pre labels post answers) (empty _ _)).1.2

noncomputable def Outcome (enough : 32 ≤ bound) (algorithms : OracleSoundness.Algorithms)
    (references : Fin 113 → ReferenceOpening) (supported : first ∈ [55, 56, 57, 58])
    (context : Context) (trace : WitnessTrace) (witness : Stack) : Prop :=
  ∃ payload : OracleDisclosure.Payload, ∃ remaining : List (Fin 113),
    payload.Matches trace witness ∧
    PQSB.tagPoolRunDepth (List.finRange 113) trace.depths = some (payload.openingIndices, payload.tagIndices, remaining) ∧
    PQSB.TagAccepts 113 payload.openingIndices payload.tagIndices ∧
    ∀ (count : Nat) (openings tags : Finset (Fin 113))
      (transcript : Requests (HashChain.Sel 113 1) (HashChain.Val Item Item) count),
      DerivableIndices.PriorRequests (OracleDisclosure.tables algorithms) (secrets references) openings tags transcript →
      (¬ payload.Derivable algorithms transcript) ∨
      (¬ Function.Injective (HashChain.commit (liftTable (OracleDisclosure.tables algorithms)) (secrets references))) ∨
      PastInputPrediction.Prediction bytes (raw pool first pub fits alpha beta outside pre labels released coins candidate post offered answers enough) ∨
      ObservedCompletion.RawCollision (raw pool first pub fits alpha beta outside pre labels released coins candidate post offered answers enough) ∨
      UniqueInputs.check context.tx ≠ true ∨
      ofContext algorithms.hash256 context = released (VirtualScanPrefix.before bound pool first pub fits alpha beta outside pre answers) ∨
      RetainedScanCounting.ReturnedHit bound pool first pub fits enough alpha beta outside pre labels released post offered
        (countingParameters references supported openings tags) answers

/-- The actual post's two canonical SHA receipts supply a counting tester
query. This does not suppose that the adversary queried its final candidate. -/
theorem canonical_present (enough : 32 ≤ bound) (tables : FullTables bound)
    (references : Fin 113 → ReferenceOpening)
    (poolEq : pool = referencePool (OraclePrimitives.algorithms tables).scriptHash references)
    (evidence : RestoredAcceptedSpend.Evidence enough tables references first pub coins candidate
      (actual pool first pub fits alpha beta outside pre labels released coins candidate post offered answers).1.1
      (unlabel enough (actual pool first pub fits alpha beta outside pre labels released coins candidate post offered answers).1.2)) :
    ∃ gate value, (⟨Sum.inl (CanonicalBlocks.input bound pool first pub fits
      (ofContext (OraclePrimitives.algorithms tables).hash256 evidence.checked.reported.prepared.context, gate)), value⟩ : Sigma (splitSpec bound)) ∈
      (RetainedScanCounting.after bound pool first pub fits alpha beta outside pre labels released post offered answers).1.2 := by
  obtain ⟨input, same, firstReceipt, _⟩ := RestoredAcceptedSpend.Evidence.canonical_receipts enough tables references first pub
    coins candidate _ _ evidence 0
  have inputEq : queryEquiv bound enough input = .inl (CanonicalBlocks.input bound pool first pub fits
      (ofContext (OraclePrimitives.algorithms tables).hash256 evidence.checked.reported.prepared.context, 0)) := by
    have bytesEq : bytes input = bytes (CanonicalBlocks.input bound pool first pub fits
        (ofContext (OraclePrimitives.algorithms tables).hash256 evidence.checked.reported.prepared.context, 0)).val := by
      rw [same, ← poolEq, CanonicalBlocks.input_bytes, block_ofContext]
      rfl
    have actualInput : input = (CanonicalBlocks.input bound pool first pub fits
        (ofContext (OraclePrimitives.algorithms tables).hash256 evidence.checked.reported.prepared.context, 0)).val :=
      bytes_injective bound bytesEq
    rw [actualInput, queryEquiv_outside]
  have recorded : (⟨queryEquiv bound enough input, tables.1 input⟩ : Sigma (splitSpec bound)) ∈
      relabel enough (unlabel enough (actual pool first pub fits alpha beta outside pre labels released coins candidate post offered answers).1.2) :=
    List.mem_map.mpr ⟨_, firstReceipt, rfl⟩
  change (⟨queryEquiv bound enough input, tables.1 input⟩ : Sigma (splitSpec bound)) ∈
    relabel enough (unlabel enough (actual pool first pub fits alpha beta outside pre labels released coins candidate post offered answers).1.2) at recorded
  rw [show relabel enough (unlabel enough _) = _ from rename_inverse (queryEquiv bound enough).symm _] at recorded
  rw [inputEq] at recorded
  have observed := RetainedCountingRun.post_observation bound pool first pub fits alpha beta outside pre labels released post offered answers
  exact ⟨0, tables.1 input, by simpa only [actual, flat, ← observed] using recorded⟩

attribute [local irreducible] RawAcceptedPrefix.complete PrefixCounting.observation

/-- From the actual accepted metadata to the exact bounded tester, with
all original authentication and prior-request branches retained. The source
is the final-cache reconstruction, not a freely chosen independent table. -/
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
      (unlabel enough (actual pool first pub fits alpha beta outside pre labels released coins candidate post offered answers).1.2)) :
    Outcome pool first pub fits alpha beta outside pre labels released coins candidate post offered answers enough
      (OraclePrimitives.algorithms tables) references supported evidence.checked.reported.prepared.context
      evidence.checked.trace evidence.checked.reported.witness ∨
    OpeningCollision (OraclePrimitives.algorithms tables).scriptHash references evidence.checked.trace.frames ∨
      OracleSoundness.TagCollision (OraclePrimitives.algorithms tables) references evidence.checked.reported.witness := by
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
  have derived :=  RetainedAcceptance.evidence_outcome enough run rawLog sameLog tables recorded references supported pub coins candidate
    _ _ evidence included fits outside
    (VirtualScanPrefix.patched bound pool first pub fits alpha beta outside pre released offered answers) sameFlat cut
  rcases derived with outcome | collision
  · obtain ⟨payload, remaining, corresponds, positional, accepts, priorOutcome⟩ := outcome
    refine Or.inl ⟨payload, remaining, corresponds, positional, accepts, ?_⟩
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
  · exact Or.inr collision

/-- The retained conclusion includes the actual accepted Evidence, so its
prepared transaction, original caller result and 33-check trace are not
replaced by an existentially unrelated witness. -/
noncomputable def Concluded (enough : 32 ≤ bound) (tables : FullTables bound)
    (references : Fin 113 → ReferenceOpening) (supported : first ∈ [55, 56, 57, 58]) : Prop :=
  ∃ evidence : RestoredAcceptedSpend.Evidence enough tables references first pub coins candidate
    (actual pool first pub fits alpha beta outside pre labels released coins candidate post offered answers).1.1
    (unlabel enough (actual pool first pub fits alpha beta outside pre labels released coins candidate post offered answers).1.2),
    Outcome pool first pub fits alpha beta outside pre labels released coins candidate post offered answers enough
      (OraclePrimitives.algorithms tables) references supported evidence.checked.reported.prepared.context
      evidence.checked.trace evidence.checked.reported.witness ∨
    OpeningCollision (OraclePrimitives.algorithms tables).scriptHash references evidence.checked.trace.frames ∨
      OracleSoundness.TagCollision (OraclePrimitives.algorithms tables) references evidence.checked.reported.witness

noncomputable def completedPost (large : 4000000 ≤ bound) (terminal : Input bound → Terminal)
    (pubFits : pub.length ≤ 75)
    (clients : VirtualScanPrefix.Observation bound Before → OracleComp (byteSpec bound) Value) :
    VirtualScanPrefix.Observation bound Before → OracleComp (splitSpec bound) (RawAcceptedPrefix.Result bound candidate coins) :=
  fun prior => compile bound (by omega)
    (RawAcceptedPrefix.complete large terminal pool first pub pubFits coins candidate (clients prior))

/-- Direct actual raw acceptance creates the metadata evidence and reaches
the bounded retained tester. The verifier and one completion remain in this
same post program; no valid trace or target counting event is an input. -/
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
      (RetainedCountingRun.shadow bound pool first pub fits alpha beta outside pre labels answers)).Invariant) :
    let post := completedPost pool first pub coins candidate large terminal pubFits clients
    let result := actual pool first pub fits alpha beta outside pre labels released coins candidate post offered answers
    let tables : FullTables bound := (CompletionExecution.byteSource (by omega) result.2, terminal)
    result.2.failed = false → result.1.1.2.1 = true →
      pool = referencePool (OraclePrimitives.algorithms tables).scriptHash references →
      RawCollisionBound.Collision (unlabel (by omega) result.1.2) ∨
        Concluded pool first pub fits alpha beta outside pre labels released coins candidate post offered answers
          (by omega) tables references supported := by
  dsimp only
  intro good accepted poolEq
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
      (by omega) tables references supported poolEq retained unchanged invariant good rfl evidence

/-- The actual post budget includes the raw verifier, emitted metadata and
exactly one 29-digest completion. The original caller budget is preserved. -/
theorem completed_bound (large : 4000000 ≤ bound) (terminal : Input bound → Terminal)
    (pubFits : pub.length ≤ 75)
    (clients : VirtualScanPrefix.Observation bound Before → OracleComp (byteSpec bound) Value)
    (queries : Nat) (bounded : ∀ prior, IsTotalQueryBound (clients prior) queries)
    (prior : VirtualScanPrefix.Observation bound Before) :
    IsTotalQueryBound (completedPost pool first pub coins candidate large terminal pubFits clients prior)
      (queries + 80068) :=
  ByteDoubleHash.compile_budget bound (by omega) _ _
    (RawAcceptedPrefix.complete_budget large terminal pool first pub pubFits coins candidate (clients prior) queries (bounded prior))

end PQSBImprove.Security.RetainedCountedSpend
