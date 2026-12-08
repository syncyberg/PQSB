/- Refine the actual accepted-spend classification at a released source
label to equality of the exact BIP143 context. The source builder, real
preread, visited nonce and restored post supply all coverage and label
identities. Reusing that released context remains a legitimate branch;
no witness/scriptSig equality or ledger validity is concluded. -/
import PQSBImprove.Security.ReleasedContextHistory
import PQSBImprove.Security.ReleasedContextBinding
import PQSBImprove.Security.RetainedSpendClassification

namespace PQSBImprove.Security.ReleasedSpendClassification
open OracleComp OracleSpec Selection Segwit Sighash CanonicalFields Transaction
open TypedHashChain ByteOracleDomains ByteDoubleHash LazyDoubleHash CausalByteHistory
open Curve.DigestSampling FixedQueries OracleDisclosure WitnessLocality
open Introspection.Malleable ReleasedContextHistory

variable {bound : Nat} {Before Value Nonce : Type} [DecidableEq Nonce]
    (enough : 520 ≤ bound) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Word)
    (terminal : Input bound → Terminal)
    (contexts : Before → Context) (builders : ∀ value, GeneratedSourceExecution.Builder (contexts value))
    (pre : OracleComp (SharedBaseQueries.RawSpec bound) Before)
    (nonces : PreValue bound Before → Nonce → SourceByteBounds.Nonce)
    (attempted : PreValue bound Before → List Nonce) (selected : PreValue bound Before → Nonce)

noncomputable def split : OracleComp (splitSpec bound) (PreValue bound Before) :=
  SourceExecution.compileTyped enough terminal (SourceSigningPrephase.enrich enough contexts
    (fun value => GeneratedSourceExecution.componentFits enough (contexts value) (builders value)) pre).withQueryLog

noncomputable def labels (before : VirtualScanPrefix.Observation bound (PreValue bound Before)) :
    List (Bool × (Outside32 bound ⊕ Middle)) :=
  SourceRetainedHistory.sourceMarks enough pool first pub fits alpha outside
    (contexts before.1.1.1.1) before.1.1.1.2 (nonces before.1.1) (attempted before.1.1) (some (selected before.1.1))

noncomputable def released (before : VirtualScanPrefix.Observation bound (PreValue bound Before)) : Fields :=
  SourceComponentLocality.label bound enough pool first pub fits outside (contexts before.1.1.1.1)
    before.1.1.1.2 (nonces before.1.1 (selected before.1.1))

def releasedContext (before : VirtualScanPrefix.Observation bound (PreValue bound Before)) : Context :=
  (contexts before.1.1.1.1).withNonce (nonces before.1.1 (selected before.1.1)).1 (nonces before.1.1 (selected before.1.1)).2

noncomputable def before (answers : AdaptiveBlocks.Answers Fields) : VirtualScanPrefix.Observation bound (PreValue bound Before) :=
  VirtualScanPrefix.before bound pool first pub fits alpha beta outside (split enough terminal contexts builders pre) answers

theorem labels_keep (prior : VirtualScanPrefix.Observation bound (PreValue bound Before)) :
    RetainedScanPrefix.KeepsOuter (labels enough pool first pub fits alpha outside contexts nonces attempted selected prior) :=
  SourceRetainedHistory.source_keeps enough pool first pub fits alpha outside (contexts prior.1.1.1.1) prior.1.1.1.2
    (nonces prior.1.1) (attempted prior.1.1) (some (selected prior.1.1))

theorem shadow_eq (answers : AdaptiveBlocks.Answers Fields) :
    RetainedCountingRun.shadow bound pool first pub fits alpha beta outside (split enough terminal contexts builders pre)
      (labels enough pool first pub fits alpha outside contexts nonces attempted selected) answers =
    SourceVisiblePrediction.boundary enough pool first pub fits outside alpha beta
      (fun value : PreValue bound Before => contexts value.1.1) (fun value => value.1.2) nonces attempted
      (split enough terminal contexts builders pre) answers := by
  unfold RetainedCountingRun.shadow RetainedCountingRun.marks
  rw [List.map_append]
  simp only [ErasedPostRead.visible, List.map_map, Function.comp_def]
  rw [show ((labels enough pool first pub fits alpha outside contexts nonces attempted selected)
      (VirtualScanPrefix.before bound pool first pub fits alpha beta outside (split enough terminal contexts builders pre) answers)).map Prod.snd = _ from
    SourceRetainedHistory.source_labels enough pool first pub fits alpha outside _ _ _ _ _]
  rfl

omit [DecidableEq Nonce] in
theorem flat_eq (offered : AllWords) (answers : AdaptiveBlocks.Answers Fields) :
    RetainedCountedSpend.flat pool first pub fits alpha beta outside (split enough terminal contexts builders pre)
      (released enough pool first pub fits outside contexts nonces selected) offered answers =
    SourceVisiblePrediction.current enough pool first pub fits outside alpha beta
      (fun value : PreValue bound Before => contexts value.1.1) (fun value => value.1.2)
      nonces (fun value => some (selected value)) (fun _ => offered) (split enough terminal contexts builders pre) answers := by
  symm
  exact SourceErasureExecution.release_flat enough pool first pub fits outside
    (fun value : PreValue bound Before => contexts value.1.1) (fun value => value.1.2)
    nonces (fun value => some (selected value)) (fun _ => offered) answers
    (before enough pool first pub fits alpha beta outside terminal contexts builders pre answers).1.1

variable (coins : UtxoSet) (candidate : Value → RawAcceptedPrefix.Candidate)
    (post : PreValue bound Before → OracleComp (splitSpec bound) (RawAcceptedPrefix.Result bound candidate coins))
    (offered : AllWords) (answers : AdaptiveBlocks.Answers Fields)

noncomputable def actual := RetainedCountedSpend.actual pool first pub fits alpha beta outside
  (split enough terminal contexts builders pre) (labels enough pool first pub fits alpha outside contexts nonces attempted selected)
  (released enough pool first pub fits outside contexts nonces selected) coins candidate (fun prior => post prior.1.1) offered answers

noncomputable def raw := RetainedCountedSpend.raw pool first pub fits alpha beta outside
  (split enough terminal contexts builders pre) (labels enough pool first pub fits alpha outside contexts nonces attempted selected)
  (released enough pool first pub fits outside contexts nonces selected) coins candidate (fun prior => post prior.1.1) offered answers (by omega)

noncomputable def tables : FullTables bound :=
  (CompletionExecution.byteSource (by omega) (actual enough pool first pub fits alpha beta outside terminal contexts builders pre
    nonces attempted selected coins candidate post offered answers).2, terminal)

attribute [local irreducible] PrefixCounting.observation WitnessTrace.Valid RawAcceptedPrefix.complete

/-- The visible retained history is exactly the history used by the
accepted-spend classifier, including chronological repeated queries. -/
theorem raw_eq
    (unchanged : RoutingPrefix.observe alpha beta
      (RetainedCountedSpend.flat pool first pub fits alpha beta outside (split enough terminal contexts builders pre)
        (released enough pool first pub fits outside contexts nonces selected) offered answers)
      (split enough terminal contexts builders pre) (PostRouting.state (empty _ _)) =
        before enough pool first pub fits alpha beta outside terminal contexts builders pre answers)
    (good : (actual enough pool first pub fits alpha beta outside terminal contexts builders pre
      nonces attempted selected coins candidate post offered answers).2.failed = false) :
    raw enough pool first pub fits alpha beta outside terminal contexts builders pre nonces attempted selected coins candidate post offered answers =
    unlabel (by omega : 32 ≤ bound) (SourceVisiblePrediction.visibleLog enough pool first pub fits outside alpha beta
      (fun value : PreValue bound Before => contexts value.1.1) (fun value => value.1.2)
      nonces attempted (fun value => some (selected value)) (fun _ => offered) (split enough terminal contexts builders pre) post answers) := by
  have sameFlat := flat_eq enough pool first pub fits alpha beta outside terminal contexts builders pre nonces selected offered answers
  have sameShadow := shadow_eq enough pool first pub fits alpha beta outside terminal contexts builders pre nonces attempted selected answers
  have goodSource := good
  dsimp only [actual, RetainedCountedSpend.actual] at goodSource
  rw [sameFlat, sameShadow] at goodSource
  rw [sameFlat] at unchanged
  have logEq := SourceVisibleCollision.retained_log enough pool first pub fits outside alpha beta
    (fun value : PreValue bound Before => contexts value.1.1) (fun value => value.1.2)
    nonces attempted (fun value => some (selected value)) (fun _ => offered) (split enough terminal contexts builders pre) post answers unchanged goodSource
  unfold raw RetainedCountedSpend.raw
  rw [sameFlat]
  exact congrArg (unlabel (by omega : 32 ≤ bound)) logEq

/-- Equal released Fields are interpreted using actual preread/sequence
receipts from this same restored execution, not supplied hash equalities. -/
theorem equal_context
    (references : Fin 113 → ReferenceOpening)
    (unchanged : RoutingPrefix.observe alpha beta
      (RetainedCountedSpend.flat pool first pub fits alpha beta outside (split enough terminal contexts builders pre)
        (released enough pool first pub fits outside contexts nonces selected) offered answers)
      (split enough terminal contexts builders pre) (PostRouting.state (empty _ _)) =
        before enough pool first pub fits alpha beta outside terminal contexts builders pre answers)
    (invariant : (RestoredPostCache.restore alpha beta
      (RetainedCountedSpend.flat pool first pub fits alpha beta outside (split enough terminal contexts builders pre)
        (released enough pool first pub fits outside contexts nonces selected) offered answers)
      (RetainedCountingRun.shadow bound pool first pub fits alpha beta outside (split enough terminal contexts builders pre)
        (labels enough pool first pub fits alpha outside contexts nonces attempted selected) answers)).Invariant)
    (good : (actual enough pool first pub fits alpha beta outside terminal contexts builders pre
      nonces attempted selected coins candidate post offered answers).2.failed = false)
    (evidence : RestoredAcceptedSpend.Evidence (by omega : 32 ≤ bound)
      (tables enough pool first pub fits alpha beta outside terminal contexts builders pre nonces attempted selected coins candidate post offered answers)
      references first pub coins candidate
      (actual enough pool first pub fits alpha beta outside terminal contexts builders pre nonces attempted selected coins candidate post offered answers).1.1
      (unlabel (by omega : 32 ≤ bound)
        (actual enough pool first pub fits alpha beta outside terminal contexts builders pre nonces attempted selected coins candidate post offered answers).1.2))
    (visited : selected (before enough pool first pub fits alpha beta outside terminal contexts builders pre answers).1.1 ∈
      attempted (before enough pool first pub fits alpha beta outside terminal contexts builders pre answers).1.1)
    (distinct : UniqueInputs.check evidence.checked.reported.prepared.context.tx = true)
    (noCollision : ¬ ObservedCompletion.RawCollision
      (raw enough pool first pub fits alpha beta outside terminal contexts builders pre nonces attempted selected coins candidate post offered answers))
    (same : ofContext (OraclePrimitives.algorithms
      (tables enough pool first pub fits alpha beta outside terminal contexts builders pre nonces attempted selected coins candidate post offered answers)).hash256
      evidence.checked.reported.prepared.context = released enough pool first pub fits outside contexts nonces selected
        (before enough pool first pub fits alpha beta outside terminal contexts builders pre answers)) :
    evidence.checked.reported.prepared.context = releasedContext contexts nonces selected
      (before enough pool first pub fits alpha beta outside terminal contexts builders pre answers) := by
  have sameFlat := flat_eq enough pool first pub fits alpha beta outside terminal contexts builders pre nonces selected offered answers
  have sameShadow := shadow_eq enough pool first pub fits alpha beta outside terminal contexts builders pre nonces attempted selected answers
  have goodSource := good
  dsimp only [actual, RetainedCountedSpend.actual] at goodSource
  rw [sameFlat, sameShadow] at goodSource
  have sourceInvariant := invariant
  rw [sameFlat, sameShadow] at sourceInvariant
  have sourceUnchanged := unchanged
  rw [sameFlat] at sourceUnchanged
  have covered := recovered_builder enough pool first pub fits outside alpha beta terminal contexts builders pre
    nonces attempted (fun value => some (selected value)) (fun _ => offered) post answers sourceUnchanged sourceInvariant goodSource
    (selected (before enough pool first pub fits alpha beta outside terminal contexts builders pre answers).1.1) visited
  have source := recovered_visible enough pool first pub fits outside alpha beta
    (fun value : PreValue bound Before => contexts value.1.1) (fun value => value.1.2)
    nonces attempted (fun value => some (selected value)) (fun _ => offered) (split enough terminal contexts builders pre) post answers
    sourceUnchanged sourceInvariant goodSource
  have rawEq := raw_eq enough pool first pub fits alpha beta outside terminal contexts builders pre
    nonces attempted selected coins candidate post offered answers unchanged good
  have resultEq : actual enough pool first pub fits alpha beta outside terminal contexts builders pre
      nonces attempted selected coins candidate post offered answers =
      PrefixCounting.observation alpha beta
        (SourceVisiblePrediction.current enough pool first pub fits outside alpha beta
          (fun value : PreValue bound Before => contexts value.1.1) (fun value => value.1.2)
          nonces (fun value => some (selected value)) (fun _ => offered) (split enough terminal contexts builders pre) answers)
        (post (before enough pool first pub fits alpha beta outside terminal contexts builders pre answers).1.1)
        (RestoredPostCache.restore alpha beta
          (SourceVisiblePrediction.current enough pool first pub fits outside alpha beta
            (fun value : PreValue bound Before => contexts value.1.1) (fun value => value.1.2)
            nonces (fun value => some (selected value)) (fun _ => offered) (split enough terminal contexts builders pre) answers)
          (SourceVisiblePrediction.boundary enough pool first pub fits outside alpha beta
            (fun value : PreValue bound Before => contexts value.1.1) (fun value => value.1.2) nonces attempted
            (split enough terminal contexts builders pre) answers)) := by
    dsimp only [actual, RetainedCountedSpend.actual]
    rw [sameFlat, sameShadow]
    rfl
  have recorded : ∀ entry ∈ raw enough pool first pub fits alpha beta outside terminal contexts builders pre
      nonces attempted selected coins candidate post offered answers,
      (tables enough pool first pub fits alpha beta outside terminal contexts builders pre nonces attempted selected coins candidate post offered answers).1 entry.1 = entry.2 := by
    rw [rawEq]
    dsimp only [tables]
    rw [resultEq]
    exact source
  have releasedCovered : ObservedContexts.CoversAll (ObservedCompletion.history (by omega : 32 ≤ bound)
      (raw enough pool first pub fits alpha beta outside terminal contexts builders pre nonces attempted selected coins candidate post offered answers))
      (releasedContext contexts nonces selected (before enough pool first pub fits alpha beta outside terminal contexts builders pre answers)) := by
    rw [rawEq]
    exact covered.1
  have labelEq : ofContext (OraclePrimitives.algorithms
      (tables enough pool first pub fits alpha beta outside terminal contexts builders pre nonces attempted selected coins candidate post offered answers)).hash256
      (releasedContext contexts nonces selected (before enough pool first pub fits alpha beta outside terminal contexts builders pre answers)) =
      released enough pool first pub fits outside contexts nonces selected
        (before enough pool first pub fits alpha beta outside terminal contexts builders pre answers) := by
    dsimp only [tables]
    rw [resultEq]
    exact covered.2
  apply ReleasedContextBinding.accepted_context_eq (by omega) _ references first pub coins candidate _ _ _ evidence
    (RetainedCountingRun.post_included bound pool first pub fits alpha beta outside (split enough terminal contexts builders pre)
      (labels enough pool first pub fits alpha outside contexts nonces attempted selected)
      (released enough pool first pub fits outside contexts nonces selected) (fun prior => post prior.1.1) offered
      (by omega) (labels_keep enough pool first pub fits alpha outside contexts nonces attempted selected) answers)
    recorded _ releasedCovered
    (builder_serializable _ (builders (before enough pool first pub fits alpha beta outside terminal contexts builders pre answers).1.1.1.1) _)
    distinct noCollision (same.trans labelEq.symm)

local notation "preProgram" => split enough terminal contexts builders pre
local notation "scanMarks" => labels enough pool first pub fits alpha outside contexts nonces attempted selected
local notation "releaseLabel" => released enough pool first pub fits outside contexts nonces selected
local notation "priorResult" => before enough pool first pub fits alpha beta outside terminal contexts builders pre answers
local notation "postResult" => actual enough pool first pub fits alpha beta outside terminal contexts builders pre nonces attempted selected coins candidate post offered answers
local notation "sourceTables" => tables enough pool first pub fits alpha beta outside terminal contexts builders pre nonces attempted selected coins candidate post offered answers
local notation "retainedRaw" => raw enough pool first pub fits alpha beta outside terminal contexts builders pre nonces attempted selected coins candidate post offered answers
local notation "patchedFlat" => RetainedCountedSpend.flat pool first pub fits alpha beta outside preProgram releaseLabel offered answers
local notation "initialShadow" => RetainedCountingRun.shadow bound pool first pub fits alpha beta outside preProgram scanMarks answers

/-- The same accepted-spend branch now contains exact released context
equality. Duplicate inputs and legitimate reuse remain explicit, and the
finite counting event is unchanged. -/
theorem classified (references : Fin 113 → ReferenceOpening) (supported : first ∈ [55, 56, 57, 58])
    (poolEq : pool = referencePool (OraclePrimitives.algorithms sourceTables).scriptHash references)
    (unchanged : RoutingPrefix.observe alpha beta patchedFlat preProgram (PostRouting.state (empty _ _)) = priorResult)
    (invariant : (RestoredPostCache.restore alpha beta patchedFlat initialShadow).Invariant)
    (good : postResult.2.failed = false)
    (evidence : RestoredAcceptedSpend.Evidence (by omega : 32 ≤ bound) sourceTables references first pub coins candidate
      postResult.1.1 (unlabel (by omega : 32 ≤ bound) postResult.1.2))
    (unique : Function.Injective pool)
    {requestCount : Nat} (priorTranscript : Requests (HashChain.Sel 113 1) (HashChain.Val Item Item) requestCount)
    (openings tags : Finset (Fin 113))
    (prior : DerivableIndices.PriorRequests (OracleDisclosure.tables (OraclePrimitives.algorithms sourceTables))
      (OracleDisclosure.secrets references) openings tags priorTranscript)
    (visited : selected priorResult.1.1 ∈ attempted priorResult.1.1)
    (noPrediction : ¬ PastInputPrediction.Prediction bytes retainedRaw)
    (noCollision : ¬ ObservedCompletion.RawCollision retainedRaw) :
    (¬ (WitnessPayloadDecoder.decode (OraclePrimitives.algorithms sourceTables) pool evidence.checked.reported.witness).Derivable
      (OraclePrimitives.algorithms sourceTables) priorTranscript) ∨
    UniqueInputs.check evidence.checked.reported.prepared.context.tx ≠ true ∨
    evidence.checked.reported.prepared.context = releasedContext contexts nonces selected priorResult ∨
    RetainedScanCounting.ReturnedHit bound pool first pub fits (by omega : 32 ≤ bound) alpha beta outside preProgram scanMarks releaseLabel
      (fun prior => post prior.1.1) offered (countingParameters references supported openings tags) answers := by
  have result := RetainedSpendClassification.classified pool first pub fits alpha beta outside preProgram scanMarks releaseLabel
    coins candidate (fun prior => post prior.1.1) offered answers (by omega : 32 ≤ bound) sourceTables references supported poolEq
    (labels_keep enough pool first pub fits alpha outside contexts nonces attempted selected) unchanged invariant good rfl evidence unique
    priorTranscript openings tags prior noPrediction noCollision
  rcases result with nonderivable | duplicate | equal | counted
  · exact Or.inl nonderivable
  · exact Or.inr (Or.inl duplicate)
  · by_cases distinct : UniqueInputs.check evidence.checked.reported.prepared.context.tx = true
    · exact Or.inr (Or.inr (Or.inl (equal_context enough pool first pub fits alpha beta outside terminal contexts builders pre
        nonces attempted selected coins candidate post offered answers references unchanged invariant good evidence visited distinct noCollision equal)))
    · exact Or.inr (Or.inl distinct)
  · exact Or.inr (Or.inr (Or.inr counted))

/-- Start at the actual charged verifier Boolean and one completed post.
Visible safety is transported by the proved log identity. The resulting
same-game dichotomy retains the actual metadata and exact released context. -/
theorem accepted (large : 4000000 ≤ bound)
    (references : Fin 113 → ReferenceOpening) (supported : first ∈ [55, 56, 57, 58]) (pubFits : pub.length ≤ 75)
    (clients : PreValue bound Before → OracleComp (byteSpec bound) Value)
    (unchanged : RoutingPrefix.observe alpha beta patchedFlat preProgram (PostRouting.state (empty _ _)) = priorResult)
    (invariant : (RestoredPostCache.restore alpha beta patchedFlat initialShadow).Invariant)
    (unique : Function.Injective pool)
    {requestCount : Nat} (priorTranscript : Requests (HashChain.Sel 113 1) (HashChain.Val Item Item) requestCount)
    (visited : selected priorResult.1.1 ∈ attempted priorResult.1.1) :
    let completed := fun value => compile bound (by omega : 32 ≤ bound)
      (RawAcceptedPrefix.complete large terminal pool first pub pubFits coins candidate (clients value))
    let result := actual enough pool first pub fits alpha beta outside terminal contexts builders pre
      nonces attempted selected coins candidate completed offered answers
    let source : FullTables bound := (CompletionExecution.byteSource (by omega : 32 ≤ bound) result.2, terminal)
    let visibleRaw := unlabel (by omega : 32 ≤ bound) (SourceVisiblePrediction.visibleLog enough pool first pub fits outside alpha beta
      (fun value : PreValue bound Before => contexts value.1.1) (fun value => value.1.2)
      nonces attempted (fun value => some (selected value)) (fun _ => offered) preProgram completed answers)
    ∀ openings tags : Finset (Fin 113),
      DerivableIndices.PriorRequests (OracleDisclosure.tables (OraclePrimitives.algorithms source))
        (OracleDisclosure.secrets references) openings tags priorTranscript →
      ¬ PastInputPrediction.Prediction bytes visibleRaw →
      ¬ ObservedCompletion.RawCollision visibleRaw →
      result.2.failed = false → result.1.1.2.1 = true →
      pool = referencePool (OraclePrimitives.algorithms source).scriptHash references →
      ∃ evidence : RestoredAcceptedSpend.Evidence (by omega : 32 ≤ bound) source references first pub coins candidate
          result.1.1 (unlabel (by omega : 32 ≤ bound) result.1.2),
        (¬ (WitnessPayloadDecoder.decode (OraclePrimitives.algorithms source) pool evidence.checked.reported.witness).Derivable
          (OraclePrimitives.algorithms source) priorTranscript) ∨
        UniqueInputs.check evidence.checked.reported.prepared.context.tx ≠ true ∨
        evidence.checked.reported.prepared.context = releasedContext contexts nonces selected priorResult ∨
        RetainedScanCounting.ReturnedHit bound pool first pub fits (by omega : 32 ≤ bound) alpha beta outside preProgram scanMarks releaseLabel
          (fun prior => completed prior.1.1) offered (countingParameters references supported openings tags) answers := by
  dsimp only
  intro openings tags prior noPrediction noCollision good verified poolEq
  let completed := fun value => compile bound (by omega : 32 ≤ bound)
    (RawAcceptedPrefix.complete large terminal pool first pub pubFits coins candidate (clients value))
  have sameLog := raw_eq enough pool first pub fits alpha beta outside terminal contexts builders pre
    nonces attempted selected coins candidate completed offered answers unchanged good
  have rawNoPrediction : ¬ PastInputPrediction.Prediction bytes
      (raw enough pool first pub fits alpha beta outside terminal contexts builders pre nonces attempted selected coins candidate completed offered answers) := by
    rw [sameLog]
    exact noPrediction
  have rawNoCollision : ¬ ObservedCompletion.RawCollision
      (raw enough pool first pub fits alpha beta outside terminal contexts builders pre nonces attempted selected coins candidate completed offered answers) := by
    rw [sameLog]
    exact noCollision
  obtain ⟨evidence, _⟩ := RetainedSpendClassification.accepted pool first pub fits alpha beta outside preProgram scanMarks releaseLabel
    coins candidate offered answers large terminal references supported pubFits (fun prior => clients prior.1.1)
    (labels_keep enough pool first pub fits alpha outside contexts nonces attempted selected) unchanged invariant unique priorTranscript
    openings tags prior rawNoPrediction rawNoCollision good verified poolEq
  refine ⟨evidence, ?_⟩
  exact classified enough pool first pub fits alpha beta outside terminal contexts builders pre nonces attempted selected
    coins candidate completed offered answers references supported poolEq unchanged invariant good evidence unique priorTranscript
    openings tags prior visited rawNoPrediction rawNoCollision

end PQSBImprove.Security.ReleasedSpendClassification
