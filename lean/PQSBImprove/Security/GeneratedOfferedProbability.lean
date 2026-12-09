/- The actual generated visible accepted-and-fresh event is bounded in
one fixed-background offered experiment. Its original adaptive prephase
and single completed post are retained. The public offer is fixed before
the canonical answer table; no conditional pre-return sampling is used.
The base term is the actual phase-local public event, awaiting the separate
whole-public-program interpretation theorem. -/
import PQSBImprove.Security.GeneratedOfferedWitness
import PQSBImprove.Security.GeneratedCompletedNovelty
import VCVio.EvalDist.Monad.Disagreement.Measure

noncomputable section
namespace PQSBImprove.Security.GeneratedOfferedProbability
open OracleComp OracleSpec Selection Segwit Sighash CanonicalFields Transaction
open TypedHashChain ByteOracleDomains ByteDoubleHash LazyDoubleHash CausalByteHistory
open Generator SigningWordFibers Introspection.Malleable FirstSuccess
open scoped ENNReal
noncomputable local instance : DecidableEq Fields := Classical.decEq _

variable {bound count : Nat} {Before Value : Type}
    (large : 4000000 ≤ bound) (level : SourceSimulation.Level) (pool : Bytecode.CommitmentPool) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (cells : Equiv.Perm KeyMaterial.Cell) (offsets : KeyMaterial.Cell → KeyMaterial.Offset)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (terminal : Input bound → Terminal)
local notation "enough" => (Nat.le_trans (by decide : 520 ≤ 4000000) large)
variable (fits : blockBound pool (55 + level.val) pub ≤ bound)
    (outside : CanonicalBlocks.Other bound pool (55 + level.val) pub fits → Curve.DigestSampling.Word)
    (contexts : Before → Context) (builders : ∀ before, GeneratedSourceExecution.Builder (contexts before))
    (pre : OracleComp (SharedBaseQueries.RawSpec bound) Before)
    (nonces : Fin count → SourceByteBounds.Nonce)
    (publicPost : SourceExecution.Prior bound Before → SourceExecution.Release count GeneralPayload.Payload →
      OracleComp (SharedBaseQueries.RawSpec bound) Value)
    (coins : UtxoSet) (raw : Value → Bytes) (index : Value → Nat)
    (answers : AdaptiveBlocks.Answers Fields) (selected : Fin count) (payload : GeneralPayload.Payload) (words : WordBlock)

local notation "components" => GeneratedSourceExecution.components enough contexts builders
local notation "references" => ReferenceKeys.references cells offsets
local notation "oracle" => liftTable (HonestOracleLocality.view enough alpha (GeneratedRecovered.terminalBytes terminal))
local notation "key" => HonestOracleLocality.key enough alpha (GeneratedRecovered.terminalBytes terminal) cells offsets
local notation "candidate" => (fun value => RawAcceptedPrefix.Candidate.mk (raw value) (index value))
local notation "postProgram" => OfferedFreshClassification.post large pool (55 + level.val) pub pubFits terminal publicPost coins raw index
local notation "original" => PrefixCounting.flat bound pool (55 + level.val) pub fits outside answers
local notation "split" => SourceExecution.compileTyped enough terminal (OracleComp.withQueryLog (SourceSigningPrephase.enrich enough contexts components pre))
local notation "before" => PrefixCounting.observation alpha beta original split (empty (Outside32 bound) Middle)
local notation "labels" => OfferedRestoredExecution.labels enough pool (55 + level.val) pub fits alpha beta outside terminal contexts components pre nonces answers selected
local notation "current" => OfferedRestoredExecution.current enough pool (55 + level.val) pub fits alpha beta outside terminal contexts components pre nonces answers selected words
local notation "cache" => PrefixCounting.observation alpha beta original (RoutingPrefix.scan labels) (Prod.snd before)
local notation "client" => SourceExecution.compileTyped enough terminal (postProgram (Prod.fst (Prod.fst before)) (some (selected, payload, words)))
local notation "actualResult" => PrefixCounting.observation alpha beta current client (RestoredPostCache.restore alpha beta current (RoutingSafety.capture (Prod.snd cache)))
local notation "sourceTables" => (CompletionExecution.byteSource (by omega : 32 ≤ bound) (Prod.snd actualResult), terminal)
local notation "sourceView" => OfferedFreshClassification.view large pool (55 + level.val) pub pubFits fits alpha beta outside terminal contexts builders pre nonces publicPost coins raw index oracle answers selected payload words
local notation "preStrategy" => SourceSigningPrephase.preStrategy enough pool (55 + level.val) pub fits alpha beta outside terminal contexts components pre
local notation "indices" => SourceSigningPrephase.indices enough pool (55 + level.val) pub fits outside contexts nonces
local notation "postStrategy" => SourceExecution.postStrategy enough pool (55 + level.val) pub fits contexts nonces postProgram alpha beta outside terminal

/-- This has exactly the source comparison's event shape: verified and
visible-safe, together with novelty of its actual caller projection. -/
def Visible : Prop :=
  (sourceView.2.2.1.1.2.1 = true ∧
    SourceViewSafety.Safe enough pool (55 + level.val) pub fits outside alpha contexts nonces sourceView) ∧
  GeneratedPhysicalNovelty.Fresh contexts nonces coins raw index
    (GeneratedCompletedNovelty.caller coins raw index sourceView)

/-- The public-prior projection changes only its log, not the released
context or returned transaction. Thus the original novelty predicate is
exactly the one consumed by actual accepted-spend classification. -/
theorem visible_iff :
    Visible large level pool pub pubFits alpha beta terminal fits outside contexts builders pre nonces publicPost
      coins raw index answers selected payload words ↔
    (sourceView.2.2.1.1.2.1 = true ∧
      SourceViewSafety.Safe enough pool (55 + level.val) pub fits outside alpha contexts nonces sourceView) ∧
    SpendingNovelty.Fresh (raw sourceView.2.2.1.1.1) (index sourceView.2.2.1.1.1) coins
      (some ((contexts sourceView.1.1.1.1).withNonce (nonces selected).1 (nonces selected).2)) := by
  unfold Visible GeneratedPhysicalNovelty.Fresh GeneratedPhysicalNovelty.releasedContext GeneratedCompletedNovelty.caller
  change _ ∧ SpendingNovelty.Fresh _ _ _
    (sourceView.2.1.map (fun released => (contexts sourceView.1.1.1.1).withNonce (nonces released.1).1 (nonces released.1).2)) ↔ _
  have release : sourceView.2.1 = some (selected, payload, words) :=
    OfferedRestoredExecution.view_release enough pool (55 + level.val) pub fits alpha beta outside terminal contexts components pre
      nonces postProgram oracle answers selected payload words
  rw [release]
  rfl

/-- The generated guard is an event, never a conditioning normalization.
Release-cache exclusion is the literal source-comparison predicate. -/
def Qualified : Prop :=
  GuardedSigning.Guard oracle key ∧
  ¬ FreshReleasedLabel.Cached indices
    (IndexedOfferedSimulation.afterRelease oracle preStrategy indices postStrategy answers (selected, payload, words)) ∧
  Visible large level pool pub pubFits alpha beta terminal fits outside contexts builders pre nonces publicPost
    coins raw index answers selected payload words

/-- The residual public base event retains the complete original guard.
In particular its visible good-cache condition is still available when
relating the local patch to the whole public interpreter. -/
def BaseEvent (secrets : ProbComp (Fin 113 → Item)) : Prop :=
  Qualified large level pool pub pubFits cells offsets alpha beta terminal fits outside contexts builders pre nonces publicPost
    coins raw index answers selected payload words ∧
  GeneratedOfferedWitness.BaseWin large level pool pub pubFits cells offsets alpha beta terminal fits outside contexts builders pre
    nonces publicPost coins raw index answers selected payload words secrets

/-- Exact same-table union bound. No acceptance-to-counting implication is
assumed: it is instantiated from the actual generated verifier theorem. -/
theorem cell_bound
    (generatedPool : pool = GeneratedSourceExecution.pool enough alpha terminal cells offsets)
    (publicPre : Bytecode.CommitmentPool → OracleComp (SharedBaseQueries.RawSpec bound) Before)
    (generated : pre = GeneratedSourcePrephase.generated (by omega : 60 ≤ bound) cells offsets terminal publicPre)
    (secrets : ProbComp (Fin 113 → Item))
    (checker : (Fin 113 → Item) → WordBlock → GeneralPayload.Payload → Bool)
    (tree : FixedScheduleSimulation.RequestTree) (supported : tree ∈ support (SourceSimulation.simulator level key.2))
    (returned : (SourceSimulation.construction secrets level checker).simOut oracle key tree = some (payload, words))
    (preQueries postQueries : Nat) (preBound : IsTotalQueryBound pre preQueries)
    (postBound : ∀ preceding release, IsTotalQueryBound (publicPost preceding release) postQueries) :
    Pr{let answers ← $ᵗ (AdaptiveBlocks.Answers Fields)}[
      Qualified large level pool pub pubFits cells offsets alpha beta terminal fits outside contexts builders pre nonces publicPost
        coins raw index answers selected payload words] ≤
    Pr{let answers ← $ᵗ (AdaptiveBlocks.Answers Fields)}[
      BaseEvent large level pool pub pubFits cells offsets alpha beta terminal fits outside contexts builders pre
        nonces publicPost coins raw index answers selected payload words secrets] +
      OfferedRetainedAverage.charge bound level count preQueries postQueries := by
  let baseEvent := fun answers => BaseEvent large level pool pub pubFits cells offsets alpha beta terminal fits outside
    contexts builders pre nonces publicPost coins raw index answers selected payload words secrets
  let exceptional := fun answers =>
    OfferedFreshClassification.Window large pool (55 + level.val) pub pubFits fits alpha beta outside terminal contexts builders pre
      nonces publicPost coins raw index answers selected payload words ∨
    OfferedFreshClassification.Counted large pool (55 + level.val) pub pubFits fits alpha beta outside terminal contexts builders pre
      nonces publicPost coins raw index answers selected payload words references (OfferedRetainedProbability.first_supported level)
      (CurveForgerBound.openingSet payload) (CurveForgerBound.tagSet payload)
  have covered := prEvent_mono ($ᵗ (AdaptiveBlocks.Answers Fields))
    (fun answers => Qualified large level pool pub pubFits cells offsets alpha beta terminal fits outside contexts builders pre nonces publicPost
      coins raw index answers selected payload words) (fun answers => baseEvent answers ∨ exceptional answers)
    (fun answers occurs => by
      have qualified := occurs
      obtain ⟨guarded, uncached, visible⟩ := occurs
      obtain ⟨⟨verified, safe⟩, fresh⟩ := (visible_iff large level pool pub pubFits alpha beta terminal fits outside contexts builders pre nonces
        publicPost coins raw index answers selected payload words).mp visible
      rcases GeneratedOfferedWitness.accepted large level pool pub pubFits cells offsets alpha beta terminal fits outside contexts builders pre
          nonces publicPost coins raw index answers selected payload words generatedPool publicPre generated secrets checker tree supported
          returned guarded uncached safe verified fresh with window | counted | wins
      · exact Or.inr (Or.inl window)
      · exact Or.inr (Or.inr counted)
      · exact Or.inl ⟨qualified, wins⟩)
  have exceptionalBound := OfferedFreshEvents.probability_bound large level pool pub pubFits fits alpha beta outside terminal contexts builders pre
    nonces publicPost coins raw index selected payload words references secrets checker
    (HonestOracleLocality.view enough alpha (GeneratedRecovered.terminalBytes terminal)) key tree supported returned
    preQueries postQueries preBound postBound
  exact covered.trans ((prEvent_or_le _ baseEvent exceptional).trans (add_le_add le_rfl exceptionalBound))

/-- The literal supported source offer is sampled before the answer table.
The adaptive pre and complete post are evaluated only inside the event. -/
def experiment (secrets : ProbComp (Fin 113 → Item))
    (checker : (Fin 113 → Item) → WordBlock → GeneralPayload.Payload → Bool)
    (tables : Tables) (actualKey : ConstructionRequests.Key)
    (event : Fin count → GeneralPayload.Payload → WordBlock → AdaptiveBlocks.Answers Fields → Prop) : ProbComp Prop := do
  let choice ← FixedScheduleSimulation.simulator level (List.ofFn (id : Fin count → Fin count)) actualKey.2
  let answers ← $ᵗ (AdaptiveBlocks.Answers Fields)
  pure (Picked (fun released => event released.1 released.2.1 released.2.2 answers)
    (GeometricRequests.execute ((SourceSimulation.construction secrets level checker).simOut (liftTable tables) actualKey) choice))

private theorem average_error {Draw : Type} (sample : ProbComp Draw)
    (left right : Draw → ProbComp Prop) (charge : ℝ≥0∞)
    (bounded : ∀ draw ∈ support sample, prEvent (left draw) ≤ prEvent (right draw) + charge) :
    prEvent (sample >>= left) ≤ prEvent (sample >>= right) + charge := by
  have estimate := prEvent_bind_le_sum_add_of_support (ι := Unit) sample left id
    (fun _ => right) charge (fun draw present => by
      simpa only [Fintype.sum_unique, id_eq, id_map] using bounded draw present)
  simpa only [Fintype.sum_unique, id_eq, id_map] using estimate

/-- Average the concrete classification over the same actual source offer.
Unsupported or aborted offers contribute zero; no actual prequery return
is sampled independently and no generated guard is normalized. -/
theorem average_bound
    (generatedPool : pool = GeneratedSourceExecution.pool enough alpha terminal cells offsets)
    (publicPre : Bytecode.CommitmentPool → OracleComp (SharedBaseQueries.RawSpec bound) Before)
    (generated : pre = GeneratedSourcePrephase.generated (by omega : 60 ≤ bound) cells offsets terminal publicPre)
    (secrets : ProbComp (Fin 113 → Item))
    (checker : (Fin 113 → Item) → WordBlock → GeneralPayload.Payload → Bool)
    (preQueries postQueries : Nat) (preBound : IsTotalQueryBound pre preQueries)
    (postBound : ∀ preceding release, IsTotalQueryBound (publicPost preceding release) postQueries) :
    prEvent (experiment level secrets checker (HonestOracleLocality.view enough alpha (GeneratedRecovered.terminalBytes terminal)) key
      (fun selected payload words answers => Qualified large level pool pub pubFits cells offsets alpha beta terminal fits outside
        contexts builders pre nonces publicPost coins raw index answers selected payload words)) ≤
    prEvent (experiment level secrets checker (HonestOracleLocality.view enough alpha (GeneratedRecovered.terminalBytes terminal)) key
      (fun selected payload words answers => BaseEvent large level pool pub pubFits cells offsets alpha beta terminal fits outside
        contexts builders pre nonces publicPost coins raw index answers selected payload words secrets)) +
      OfferedRetainedAverage.charge bound level count preQueries postQueries := by
  unfold experiment
  apply average_error
  intro choice present
  cases choice with
  | none =>
      simp only [GeometricRequests.execute, Option.bind_none, Picked, prEvent_norm, prEvent_false, zero_add]
      exact zero_le
  | some pair =>
      obtain ⟨selected, tree⟩ := pair
      have supported := GeometricRequests.offered_tree_support
        (SigningCoin.coin (SourceSimulation.lengths level)) (SourceSimulation.simulator level key.2)
        (List.ofFn (id : Fin count → Fin count)) selected tree present
      cases returned : (SourceSimulation.construction secrets level checker).simOut oracle key tree with
      | none =>
          simp only [GeometricRequests.execute, Option.bind_some, returned, Option.map_none, Picked, prEvent_norm, prEvent_false, zero_add]
          exact zero_le
      | some output =>
          obtain ⟨payload, words⟩ := output
          have estimate := cell_bound large level pool pub pubFits cells offsets alpha beta terminal fits outside contexts builders pre nonces
            publicPost coins raw index selected payload words generatedPool publicPre generated secrets checker tree supported returned
            preQueries postQueries preBound postBound
          simpa only [GeometricRequests.execute, Option.bind_some, returned, Option.map_some, Picked, prEvent_norm] using estimate

/-- The actual generated loader contributes113 queries to the original
prephase. The checker and one completion remain the already charged post. -/
theorem generated_bound
    (generatedPool : pool = GeneratedSourceExecution.pool enough alpha terminal cells offsets)
    (publicPre : Bytecode.CommitmentPool → OracleComp (SharedBaseQueries.RawSpec bound) Before)
    (generated : pre = GeneratedSourcePrephase.generated (by omega : 60 ≤ bound) cells offsets terminal publicPre)
    (secrets : ProbComp (Fin 113 → Item))
    (checker : (Fin 113 → Item) → WordBlock → GeneralPayload.Payload → Bool)
    (preQueries postQueries : Nat) (preBound : ∀ pool, IsTotalQueryBound (publicPre pool) preQueries)
    (postBound : ∀ preceding release, IsTotalQueryBound (publicPost preceding release) postQueries) :
    prEvent (experiment level secrets checker (HonestOracleLocality.view enough alpha (GeneratedRecovered.terminalBytes terminal)) key
      (fun selected payload words answers => Qualified large level pool pub pubFits cells offsets alpha beta terminal fits outside
        contexts builders pre nonces publicPost coins raw index answers selected payload words)) ≤
    prEvent (experiment level secrets checker (HonestOracleLocality.view enough alpha (GeneratedRecovered.terminalBytes terminal)) key
      (fun selected payload words answers => BaseEvent large level pool pub pubFits cells offsets alpha beta terminal fits outside
        contexts builders pre nonces publicPost coins raw index answers selected payload words secrets)) +
      OfferedRetainedAverage.charge bound level count (113 + preQueries) postQueries := by
  apply average_bound large level pool pub pubFits cells offsets alpha beta terminal fits outside contexts builders pre nonces publicPost
    coins raw index generatedPool publicPre generated secrets checker (113 + preQueries) postQueries _ postBound
  rw [generated]
  exact GeneratedSourcePrephase.generated_bound (by omega) cells offsets terminal publicPre preQueries preBound

end PQSBImprove.Security.GeneratedOfferedProbability
