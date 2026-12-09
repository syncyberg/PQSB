/- Classify the actual offered visible accepted spend. Phase alignment,
visible safety and the explicit transaction novelty restriction all refer
to the same returned candidate, release, raw history and restored source.
The setup/disclosure facts are consumed at that exact source. -/
import PQSBImprove.Security.OfferedRestoredExecution
import PQSBImprove.Security.SpendingNovelty

namespace PQSBImprove.Security.OfferedFreshClassification
open OracleComp OracleSpec Selection Segwit Sighash CanonicalFields Transaction
open TypedHashChain ByteDoubleHash ByteOracleDomains LazyDoubleHash CausalByteHistory
open Generator SigningWordFibers Introspection.Script Introspection.Malleable ReleasedContextHistory
open scoped Classical

variable {bound count : Nat} {Before Value : Type}
    (large : 4000000 ≤ bound) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (pubFits : pub.length ≤ 75) (fits : blockBound pool first pub ≤ bound)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
    (terminal : Input bound → Terminal) (contexts : Before → Context)
    (builders : ∀ before, GeneratedSourceExecution.Builder (contexts before))
    (pre : OracleComp (SharedBaseQueries.RawSpec bound) Before)
    (nonces : Fin count → SourceByteBounds.Nonce)
    (publicPost : SourceExecution.Prior bound Before → SourceExecution.Release count GeneralPayload.Payload →
      OracleComp (SharedBaseQueries.RawSpec bound) Value)
    (coins : UtxoSet) (raw : Value → Bytes) (index : Value → Nat)
    (oracle : UpstreamTable) (answers : AdaptiveBlocks.Answers Fields)
    (selected : Fin count) (payload : GeneralPayload.Payload) (words : WordBlock)

local notation "enough" => (Nat.le_trans (by decide : 520 ≤ 4000000) large)
local notation "components" => GeneratedSourceExecution.components enough contexts builders
local notation "splitClient" => ReleasedSpendClassification.split enough terminal contexts builders pre
local notation "attempted" => (fun _ : PreValue bound Before => OfferedRetainedAverage.positions selected)
local notation "selectedAt" => (fun _ : PreValue bound Before => selected)
local notation "nonceAt" => (fun _ : PreValue bound Before => nonces)
local notation "marks" => ReleasedSpendClassification.labels enough pool first pub fits alpha outside contexts nonceAt attempted selectedAt
local notation "released" => ReleasedSpendClassification.released enough pool first pub fits outside contexts nonceAt selectedAt
local notation "start" => OfferedRestoredExecution.before enough pool first pub fits alpha beta outside terminal contexts components pre answers
local notation "prefixCache" => OfferedRestoredExecution.cache enough pool first pub fits alpha beta outside terminal contexts components pre nonces answers selected
local notation "current" => OfferedRestoredExecution.current enough pool first pub fits alpha beta outside terminal contexts components pre nonces answers selected words
local notation "candidate" => (fun value => RawAcceptedPrefix.Candidate.mk (raw value) (index value))

noncomputable def post (prior : PreValue bound Before) (release : SourceExecution.Release count GeneralPayload.Payload) :=
  SourcePostCompletion.checked large terminal pool first pub pubFits coins raw index (publicPost prior release)

noncomputable def completed (prior : PreValue bound Before) :=
  compile bound (by omega : 32 ≤ bound) (RawAcceptedPrefix.complete large terminal pool first pub pubFits coins candidate
    (OracleScript.compile terminal (publicPost prior (some (selected, payload, words)))))

local notation "postProgram" => post large pool first pub pubFits terminal publicPost coins raw index
local notation "completedProgram" => completed large pool first pub pubFits terminal publicPost coins raw index selected payload words

noncomputable def actual := OfferedRestoredExecution.actual enough pool first pub fits alpha beta outside terminal contexts components pre
  nonces postProgram answers selected payload words
noncomputable def view := OfferedRestoredExecution.view enough pool first pub fits alpha beta outside terminal contexts components pre
  nonces postProgram oracle answers selected payload words

local notation "actualResult" => actual large pool first pub pubFits fits alpha beta outside terminal contexts builders pre nonces publicPost coins raw index answers selected payload words
local notation "sourceView" => view large pool first pub pubFits fits alpha beta outside terminal contexts builders pre nonces publicPost coins raw index oracle answers selected payload words

noncomputable def tables : FullTables bound := (CompletionExecution.byteSource (by omega : 32 ≤ bound) actualResult.2, terminal)

/-- The same verifier and one completion are already inside the source post. -/
theorem completed_eq (prior : PreValue bound Before) :
    completedProgram prior = SourceExecution.compileTyped enough terminal (postProgram prior (some (selected, payload, words))) := by
  unfold completed post SourceExecution.compileTyped
  rw [SourcePostCompletion.checked_compile]

/-- Every retained prefix starts at the actual enriched pre observation. -/
theorem before_eq : VirtualScanPrefix.before bound pool first pub fits alpha beta outside splitClient answers =
    (start.1, PostRouting.state start.2) :=
  PostRouting.observations_eq alpha beta _ _ _ (DeferredPrivateTables.consistent_empty _ _ _)

/-- The counting shadow is the full actual pre/scan shadow, including all
presence bits and the original failure flag. No hidden replies are assumed. -/
theorem shadow_eq : RetainedCountingRun.shadow bound pool first pub fits alpha beta outside splitClient marks answers =
    RoutingSafety.capture prefixCache := by
  rw [OfferedRestoredExecution.cache_shadow]
  unfold RetainedCountingRun.shadow RetainedCountingRun.marks
  rw [before_eq large pool first pub fits alpha beta outside terminal contexts builders pre answers]
  rw [List.map_append]
  simp only [ErasedPostRead.visible, List.map_map, Function.comp_def]
  rw [show (marks (start.1, PostRouting.state start.2)).map Prod.snd = _ from
    SourceRetainedHistory.source_labels enough pool first pub fits alpha outside (contexts start.1.1.1.1) start.1.1.1.2
      nonces (OfferedRetainedAverage.positions selected) (some selected)]
  rw [RoutingSafety.replay_append]
  have priorShadow := RoutingSafety.replay_observation alpha beta
    (PrefixCounting.flat bound pool first pub fits outside answers) splitClient (empty _ _)
  change RoutingSafety.capture start.2 = RoutingSafety.replay alpha (RoutingSafety.capture (empty _ _)) (start.1.2.map Sigma.fst) at priorShadow
  rw [← priorShadow]
  rfl

/-- The actual release patch is the exact same context label. -/
theorem flat_eq : RetainedCountedSpend.flat pool first pub fits alpha beta outside splitClient released words answers = current := by
  unfold RetainedCountedSpend.flat VirtualScanPrefix.patched
  rw [before_eq large pool first pub fits alpha beta outside terminal contexts builders pre answers]
  rfl

/-- Identification retains complete result, raw log and full final cache. -/
theorem actual_eq : ReleasedSpendClassification.actual enough pool first pub fits alpha beta outside terminal contexts builders pre
    nonceAt attempted selectedAt coins candidate completedProgram words answers = actualResult := by
  unfold ReleasedSpendClassification.actual RetainedCountedSpend.actual
  rw [flat_eq large pool first pub fits alpha beta outside terminal contexts builders pre nonces answers selected words,
    shadow_eq large pool first pub fits alpha beta outside terminal contexts builders pre nonces answers selected,
    before_eq large pool first pub fits alpha beta outside terminal contexts builders pre answers]
  dsimp only
  rw [completed_eq large pool first pub pubFits terminal publicPost coins raw index selected payload words]
  rfl


local notation "contextAt" => (fun value : PreValue bound Before => contexts (Prod.fst (Prod.fst value)))
local notation "valuesAt" => (fun value : PreValue bound Before => Prod.snd (Prod.fst value))
local notation "someSelected" => (fun _ : PreValue bound Before => some selected)
local notation "offeredWords" => (fun _ : PreValue bound Before => words)
local notation "later" => SourceVisiblePrediction.later enough pool first pub fits outside alpha beta contextAt valuesAt nonceAt attempted someSelected offeredWords splitClient completedProgram answers
local notation "prior" => VirtualScanPrefix.before bound pool first pub fits alpha beta outside splitClient answers

noncomputable def visibleRaw := unlabel (by omega : 32 ≤ bound)
  (SourceVisiblePrediction.visibleLog enough pool first pub fits outside alpha beta contextAt valuesAt
    nonceAt attempted someSelected offeredWords splitClient completedProgram answers)

noncomputable def Window : Prop := ObservableCoordinateEvent.sourceEvent enough pool first pub fits outside alpha
  contextAt valuesAt nonceAt attempted someSelected offeredWords prior later.1.2

/-- The whole carried view, including its original full prefix cache. -/
theorem view_eq : sourceView = ((start.1.1, start.2), some (selected, payload, words), later) := by
  unfold view OfferedRestoredExecution.view
  rw [OfferedPhaseAlignment.offered_later, OfferedPhaseAlignment.pre_run]
  have programs : (fun preceding => SourceExecution.compileTyped enough terminal (postProgram preceding (some (selected, payload, words)))) = completedProgram :=
    funext fun preceding => (completed_eq large pool first pub pubFits terminal publicPost coins raw index selected payload words preceding).symm
  rw [programs]
  rfl

/-- Visible collision and prediction/window safety are transported from
that actual source view without a full hidden-history hypothesis. -/
theorem safety
    (safe : SourcePhysicalSafety.SafeView enough pool first pub fits outside alpha contexts nonces sourceView) :
    ¬ ObservedCompletion.RawCollision
      (visibleRaw large pool first pub pubFits fits alpha beta outside terminal contexts builders pre nonces publicPost coins raw index answers selected payload words) ∧
    (¬ PastInputPrediction.Prediction bytes
      (visibleRaw large pool first pub pubFits fits alpha beta outside terminal contexts builders pre nonces publicPost coins raw index answers selected payload words) ∨
      Window large pool first pub pubFits fits alpha beta outside terminal contexts builders pre nonces publicPost coins raw index answers selected payload words) := by
  rw [view_eq large pool first pub pubFits fits alpha beta outside terminal contexts builders pre nonces publicPost coins raw index oracle answers selected payload words] at safe
  have rawPre := SourceTypedHistory.observed enough terminal alpha beta
    (PrefixCounting.flat bound pool first pub fits outside answers) (SourceSigningPrephase.enrich enough contexts components pre) (empty _ _)
  change start.1.2 = SourceTypedHistory.typedRawLog (by omega : 32 ≤ bound) start.1.1.2 at rawPre
  simp only [SourcePhysicalSafety.SafeView, SourcePhysicalSafety.beforeRecord,
    SourcePhysicalSafety.positions, SourcePhysicalSafety.chosen, SourcePhysicalSafety.releasedWords,
    Option.map_some] at safe
  rw [← rawPre] at safe
  have before := before_eq large pool first pub fits alpha beta outside terminal contexts builders pre answers
  unfold visibleRaw Window SourceVisiblePrediction.visibleLog SourceVisiblePrediction.visibleHistory
  change _ ∧ (_ ∨ ObservableCoordinateEvent.sourceEvent enough pool first pub fits outside alpha contextAt valuesAt
    nonceAt attempted someSelected offeredWords prior later.1.2)
  generalize later = final at safe ⊢
  change _ ∧ (_ ∨ ObservableCoordinateEvent.sourceEvent enough pool first pub fits outside alpha contextAt valuesAt
    nonceAt attempted someSelected offeredWords prior final.1.2)
  have priorSame : SourceVisiblePrediction.prior pool first pub fits outside alpha beta splitClient answers = prior := rfl
  rw [priorSame, before]
  generalize start = initial at safe ⊢
  simpa only [ObservableCoordinateEvent.sourceEvent, ObservableCoordinateEvent.Event,
    SourceErasureProbability.scanLabels, SourceCoordinateWindows.sourceInputs,
    SourceErasureProbability.release, OfferedRetainedAverage.positions] using safe


local notation "sourceTables" => tables large pool first pub pubFits fits alpha beta outside terminal contexts builders pre nonces publicPost coins raw index answers selected payload words

/-- The exact returned counting event uses the actual disclosed prior sets. -/
noncomputable def Counted (references : Fin 113 → ReferenceOpening)
    (supported : first ∈ [55, 56, 57, 58]) (openings tags : Finset (Fin 113)) : Prop :=
  RetainedScanCounting.ReturnedHit bound pool first pub fits (by omega : 32 ≤ bound) alpha beta outside
    splitClient marks released (fun preceding => completedProgram preceding.1.1) words
    (Transaction.countingParameters references supported openings tags) answers

/-- The witness and source in the nonderivability branch are reconstructed
from this actual restored execution. The counted alternative is the same run. -/
theorem classified
    (references : Fin 113 → ReferenceOpening) (supported : first ∈ [55, 56, 57, 58])
    (unique : Function.Injective pool)
    {requestCount : Nat} (transcript : Introspection.Malleable.Requests (HashChain.Sel 113 1) (HashChain.Val Item Item) requestCount)
    (openings tags : Finset (Fin 113))
    (disclosed : DerivableIndices.PriorRequests (OracleDisclosure.tables (OraclePrimitives.algorithms sourceTables))
      (OracleDisclosure.secrets references) openings tags transcript)
    (unchanged : RoutingPrefix.observe alpha beta current splitClient (PostRouting.state (empty _ _)) = prior)
    (good : actualResult.2.failed = false) (verified : actualResult.1.1.2.1 = true)
    (poolEq : pool = referencePool (OraclePrimitives.algorithms sourceTables).scriptHash references)
    (noPrediction : ¬ PastInputPrediction.Prediction bytes
      (visibleRaw large pool first pub pubFits fits alpha beta outside terminal contexts builders pre nonces publicPost coins raw index answers selected payload words))
    (noCollision : ¬ ObservedCompletion.RawCollision
      (visibleRaw large pool first pub pubFits fits alpha beta outside terminal contexts builders pre nonces publicPost coins raw index answers selected payload words))
    (fresh : SpendingNovelty.Fresh (raw actualResult.1.1.1) (index actualResult.1.1.1) coins
      (some (ReleasedSpendClassification.releasedContext contexts nonceAt selectedAt prior))) :
    ∃ evidence : RestoredAcceptedSpend.Evidence (by omega : 32 ≤ bound) sourceTables references first pub coins candidate
        actualResult.1.1 (unlabel (by omega : 32 ≤ bound) actualResult.1.2),
      (¬ (WitnessPayloadDecoder.decode (OraclePrimitives.algorithms sourceTables) pool evidence.checked.reported.witness).Derivable
        (OraclePrimitives.algorithms sourceTables) transcript) ∨
      Counted large pool first pub pubFits fits alpha beta outside terminal contexts builders pre nonces publicPost coins raw index answers selected payload words references supported openings tags := by
  have same := actual_eq large pool first pub pubFits fits alpha beta outside terminal contexts builders pre nonces publicPost coins raw index answers selected payload words
  have flatSame := flat_eq large pool first pub fits alpha beta outside terminal contexts builders pre nonces answers selected words
  have shadowSame := shadow_eq large pool first pub fits alpha beta outside terminal contexts builders pre nonces answers selected
  have unchanged' : RoutingPrefix.observe alpha beta
      (RetainedCountedSpend.flat pool first pub fits alpha beta outside splitClient released words answers)
      splitClient (PostRouting.state (empty _ _)) = prior := by rw [flatSame]; exact unchanged
  have invariant : (RestoredPostCache.restore alpha beta
      (RetainedCountedSpend.flat pool first pub fits alpha beta outside splitClient released words answers)
      (RetainedCountingRun.shadow bound pool first pub fits alpha beta outside splitClient marks answers)).Invariant := by
    rw [flatSame, shadowSame]
    exact OfferedRestoredExecution.restored_invariant enough pool first pub fits alpha beta outside terminal contexts components pre nonces answers selected words
  have visited : selected ∈ OfferedRetainedAverage.positions selected := by
    apply List.mem_of_getElem? (i := selected.val)
    simp only [OfferedRetainedAverage.positions, List.getElem?_take, Nat.lt_add_one, ↓reduceIte,
      List.getElem?_ofFn, selected.isLt, ↓reduceDIte, Fin.eta, id_eq]
  have result := ReleasedSpendClassification.accepted enough pool first pub fits alpha beta outside terminal contexts builders pre
    nonceAt attempted selectedAt coins candidate words answers large references supported pubFits
    (fun preceding => OracleScript.compile terminal (publicPost preceding (some (selected, payload, words))))
    unchanged' invariant unique transcript visited openings tags
  dsimp only at result
  erw [same] at result
  obtain ⟨evidence, alternatives⟩ := result disclosed noPrediction noCollision good verified poolEq
  refine ⟨evidence, ?_⟩
  have novel := SpendingNovelty.evidence evidence.checked fresh
  rcases alternatives with base | duplicate | reused | counted
  · exact Or.inl base
  · exact False.elim (duplicate novel.1)
  · exact False.elim (novel.2 _ rfl reused)
  · exact Or.inr counted


local notation "preStrategy" => SourceSigningPrephase.preStrategy enough pool first pub fits alpha beta outside terminal contexts components pre
local notation "indices" => SourceSigningPrephase.indices enough pool first pub fits outside contexts nonces
local notation "postStrategy" => SourceExecution.postStrategy enough pool first pub fits contexts nonces postProgram alpha beta outside terminal

/-- Classification of the visible offered event itself. Source safety and
release-cache freshness are the exact carried guards; transaction novelty
is an explicit restriction on the original returned bytes and context. -/
theorem accepted
    (references : Fin 113 → ReferenceOpening) (supported : first ∈ [55, 56, 57, 58])
    (unique : Function.Injective pool)
    {requestCount : Nat} (transcript : Requests (HashChain.Sel 113 1) (HashChain.Val Item Item) requestCount)
    (openings tags : Finset (Fin 113))
    (disclosed : DerivableIndices.PriorRequests (OracleDisclosure.tables (OraclePrimitives.algorithms sourceTables))
      (OracleDisclosure.secrets references) openings tags transcript)
    (poolEq : pool = referencePool (OraclePrimitives.algorithms sourceTables).scriptHash references)
    (uncached : ¬ FreshReleasedLabel.Cached indices
      (IndexedOfferedSimulation.afterRelease oracle preStrategy indices postStrategy answers (selected, payload, words)))
    (safe : SourceViewSafety.Safe enough pool first pub fits outside alpha contexts nonces sourceView)
    (verified : sourceView.2.2.1.1.2.1 = true)
    (fresh : SpendingNovelty.Fresh (raw sourceView.2.2.1.1.1) (index sourceView.2.2.1.1.1) coins
      (some ((contexts sourceView.1.1.1.1).withNonce (nonces selected).1 (nonces selected).2))) :
    Window large pool first pub pubFits fits alpha beta outside terminal contexts builders pre nonces publicPost coins raw index answers selected payload words ∨
    ∃ evidence : RestoredAcceptedSpend.Evidence (by omega : 32 ≤ bound) sourceTables references first pub coins candidate
        actualResult.1.1 (unlabel (by omega : 32 ≤ bound) actualResult.1.2),
      (¬ (WitnessPayloadDecoder.decode (OraclePrimitives.algorithms sourceTables) pool evidence.checked.reported.witness).Derivable
        (OraclePrimitives.algorithms sourceTables) transcript) ∨
      Counted large pool first pub pubFits fits alpha beta outside terminal contexts builders pre nonces publicPost coins raw index answers selected payload words references supported openings tags := by
  have visible := safety large pool first pub pubFits fits alpha beta outside terminal contexts builders pre nonces publicPost coins raw index oracle answers selected payload words safe.2
  rcases visible.2 with noPrediction | window
  · right
    have good := (OfferedRestoredExecution.good_iff enough pool first pub fits alpha beta outside terminal contexts components pre nonces postProgram oracle answers selected payload words).mp safe.1
    have unchanged := OfferedRestoredExecution.unchanged enough pool first pub fits alpha beta outside terminal contexts components pre nonces postProgram oracle answers selected payload words uncached
    have observed := OfferedRestoredExecution.post_eq enough pool first pub fits alpha beta outside terminal contexts components pre nonces postProgram oracle answers selected payload words
    change sourceView.2.2 = (actualResult.1, PostRouting.state actualResult.2) at observed
    rw [observed] at verified fresh
    have priorEq := OfferedRestoredExecution.view_before enough pool first pub fits alpha beta outside terminal contexts components pre nonces postProgram oracle answers selected payload words
    change sourceView.1 = (start.1.1, start.2) at priorEq
    have releasedEq : ReleasedSpendClassification.releasedContext contexts nonceAt selectedAt prior =
        (contexts sourceView.1.1.1.1).withNonce (nonces selected).1 (nonces selected).2 := by
      rw [before_eq large pool first pub fits alpha beta outside terminal contexts builders pre answers, priorEq]
      rfl
    rw [← releasedEq] at fresh
    exact classified large pool first pub pubFits fits alpha beta outside terminal contexts builders pre nonces publicPost coins raw index answers selected payload words
      references supported unique transcript openings tags disclosed unchanged good verified poolEq noPrediction visible.1 fresh
  · exact Or.inl window

end PQSBImprove.Security.OfferedFreshClassification
