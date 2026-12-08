/- The actual generated-key curve count with arbitrary non-ALL answers
selected from a strict first-query prefix and the outside ALL table. Only
the nine ALL words at the tested block are resampled uniformly. The source
search, honest payload, prior Mall relation and first tag plan are retained.

The concrete SHA/component routing must still be proved to have this
prefix/outside dependence off its explicit prediction/collision events.
This module does not assert that physical non-ALL answers are independent. -/
import PQSBImprove.Security.AdaptivePuzzle
import Introspection.Script.Step2

namespace PQSBImprove.Security.AdaptiveCurve
open OracleComp OracleSpec Introspection.Script Introspection.Malleable
open TypedHashChain FixedQueries Curve.DigestSampling Generator
open scoped ENNReal

attribute [local irreducible] PQSB.RelaxedAccepts Curve.curveData PQSB.pairsD
  Curve.TaggedDigestSet PQSB.IsTagArrangement PQSB.TagAccepts PQSB.tagArrangementCount
  SigningSupport.choices FixedQueries.successes

/-- The prior arrangement count is one for the actual supported release,
for every fixed alternative table, before any averaging over alternatives. -/
theorem counted_words (secrets : ProbComp (Fin 113 → Item)) (oracle : UpstreamTable)
    (key : ConstructionRequests.Key) (setup : GuardedSigning.Setup)
    (assignment : SigningFibers.Assignment) (supported : assignment ∈ SigningSupport.choices)
    (limits : Fin 8 → Nat) (bounded : ∀ index, limits index ≤ 59) (alternative : AlternativeWords) :
    Pr{let words ← $ᵗ AllWords}[reduceVector words ∈ CurveForgerBound.events limits setup
      (GeneralPayload.embed (ConstructionRequests.honestPayload secrets oracle key assignment)) alternative] ≤
        CurveForgerBound.alpha limits := by
  rw [AdaptiveBlocks.uniform_block_mass]
  apply ENNReal.ofReal_le_ofReal
  apply Rat.cast_le.mpr
  have counted := Curve.WordCounting.tagged_wordProbability_le limits bounded
    (fun index => (KeyMaterial.generated setup.cells setup.noise index : ZMod Encoding.scalarOrder))
    (alternativeAfter alternative) (alternativeBefore alternative)
    (CurveForgerBound.openingSet (GeneralPayload.embed (ConstructionRequests.honestPayload secrets oracle key assignment)))
    (CurveForgerBound.tagSet (GeneralPayload.embed (ConstructionRequests.honestPayload secrets oracle key assignment)))
  rw [CurveForgerBound.released_count secrets oracle key assignment supported] at counted
  exact counted

theorem fixed_alternative_probability (secrets : ProbComp (Fin 113 → Item)) (oracle : UpstreamTable)
    (key : ConstructionRequests.Key) (setup : GuardedSigning.Setup)
    (represented : GuardedSigning.Represents key setup)
    (committed : key.2 = HashChain.commit oracle key.1) (distinct : Function.Injective key.2)
    (assignment : SigningFibers.Assignment) (supported : assignment ∈ SigningSupport.choices)
    (limits : Fin 8 → Nat) (bounded : ∀ index, limits index ≤ 59) (alternative : AlternativeWords) :
    Pr{let words ← $ᵗ AllWords}[∃ forged : GeneralPayload.Payload,
      CurvePuzzle.check limits key.2 (combine alternative words) forged = true ∧
      (ConstructionRequests.base secrets).verify oracle key.2 forged.baseOf.1 forged.baseOf.2 = true ∧
      forged.baseOf ∈ (ConstructionRequests.base secrets).mall oracle key.2
        (GeneralPayload.embed (ConstructionRequests.honestPayload secrets oracle key assignment)).full] ≤
      CurveForgerBound.alpha limits := by
  refine le_trans (prEvent_mono _ _ _ ?_)
    (counted_words secrets oracle key setup assignment supported limits bounded alternative)
  rintro words ⟨forged, checked, _, member⟩
  have counted := CurveForgerBound.mall_counted secrets oracle key setup represented committed distinct _ forged
    (CurveForgerBound.honest_full secrets oracle key assignment) limits (combine alternative words) checked member
  simpa only [successes, Finset.mem_filter, Finset.mem_univ, true_and,
    allAnswers_combine, alternativeAnswers_combine] using counted

noncomputable def source (secrets : ProbComp (Fin 113 → Item)) (level : SourceSimulation.Level) :=
  SourceSimulation.construction secrets level (fun _ _ _ => true)

theorem source_search (secrets : ProbComp (Fin 113 → Item)) (level : SourceSimulation.Level)
    (oracle : UpstreamTable) (key : ConstructionRequests.Key) (words : AllWords) :
    (source secrets level).search oracle key words =
      (GuardedSigning.search secrets (SourceSimulation.lengths level) oracle key words).map GeneralPayload.embed := rfl

/-- Reachability is the literal source search image, which supplies the
setup guard and supported first-plan release. No forgery bound is assumed. -/
theorem source_probability (secrets : ProbComp (Fin 113 → Item)) (level : SourceSimulation.Level)
    (oracle : UpstreamTable) (key : ConstructionRequests.Key) (released : GeneralPayload.Payload)
    (reachable : ∃ words, (source secrets level).search oracle key words = some released)
    (alternative : AlternativeWords) :
    Pr{let words ← $ᵗ AllWords}[∃ forged : GeneralPayload.Payload,
      CurvePuzzle.check (SourceSimulation.lengths level) key.2 (combine alternative words) forged = true ∧
      (source secrets level).base.verify oracle key.2 forged.baseOf.1 forged.baseOf.2 = true ∧
      forged.baseOf ∈ (source secrets level).base.mall oracle key.2 released.full] ≤
        CurveForgerBound.alpha (SourceSimulation.lengths level) := by
  obtain ⟨words, found⟩ := reachable
  rw [source_search] at found
  obtain ⟨original, returned, same⟩ := Option.map_eq_some_iff.mp found
  subst released
  have guard := GuardedSigning.search_requires_guard secrets (SourceSimulation.lengths level) oracle key words original returned
  obtain ⟨setup, represented⟩ := guard.generated
  obtain ⟨assignment, supported, _, originalEq⟩ :=
    (GuardedSigning.search_output_iff secrets (SourceSimulation.lengths level)
      (SourceSimulation.lengths_bounded level) oracle key guard setup represented words original).mp returned
  rw [originalEq]
  exact fixed_alternative_probability secrets oracle key setup represented guard.committed guard.distinct
    assignment supported (SourceSimulation.lengths level) (SourceSimulation.lengths_bounded level) alternative

abbrev Selector (Label : Type) := (target : Label) → List ((_ : Label) × AllWords) →
  ({label : Label // label ≠ target} → AllWords) → AlternativeWords

noncomputable def checker {Label Result : Type} [DecidableEq Label]
    (limits : Fin 8 → Nat) (publicKey : Fin 113 → Item) (selector : Selector Label)
    (client : OracleComp (Label →ₒ AllWords) Result) (label : Label) (table : Label → AllWords)
    (payload : GeneralPayload.Payload) : Bool :=
  CurvePuzzle.check limits publicKey
    (combine (PrefixPuzzle.select selector client label table) (table label)) payload

/-- Only the tested ALL block changes under this resampling; its checker
uses the same selected alternative table for every candidate response. -/
theorem checker_update {Label Result : Type} [DecidableEq Label]
    (limits : Fin 8 → Nat) (publicKey : Fin 113 → Item) (selector : Selector Label)
    (client : OracleComp (Label →ₒ AllWords) Result) (label : Label) (table : Label → AllWords)
    (words : AllWords) (payload : GeneralPayload.Payload) :
    checker limits publicKey selector client label (Function.update table label words) payload =
      CurvePuzzle.check limits publicKey (combine (PrefixPuzzle.select selector client label table) words) payload := by
  simp only [checker, PrefixPuzzle.select_update, Function.update_self]

/-- The labelled/history-selected curve checker has a derived Step 3
bound for the ALL-only source construction and the same literal verifier
query program. Non-ALL values are arbitrary outside-selected functions. -/
theorem step3 {M R : Type} [Fintype M] [Fintype R] [DecidableEq M] [DecidableEq R]
    (secrets : ProbComp (Fin 113 → Item)) (level : SourceSimulation.Level)
    (oracle : UpstreamTable) (key : ConstructionRequests.Key)
    (adversary : Tree UpstreamInput Item M R AllWords GeneralPayload.Payload)
    (queries : Nat) (bounded : adversary.Within queries)
    (reply : Option (R × GeneralPayload.Payload × AllWords))
    (reachable : ∀ nonce payload words, reply = some (nonce, payload, words) →
      (source secrets level).search oracle key words = some payload)
    (selector : Selector (M × R)) :
    Pr{let table ← $ᵗ (M × R → AllWords)}[
      AdaptivePuzzle.Variant (source secrets level)
        (checker (SourceSimulation.lengths level) key.2 selector (program oracle reply adversary))
        oracle table key adversary reply] ≤
      (queries + 1) * CurveForgerBound.alpha (SourceSimulation.lengths level) := by
  apply AdaptivePuzzle.step3 (source secrets level) _ oracle key adversary queries bounded reply reachable
  intro released reachable label background
  simp only [checker_update]
  exact source_probability secrets level oracle key released reachable
    (PrefixPuzzle.select selector (program oracle reply adversary) label background)

/-- The complete ideal win splits into the unchanged literal base-forgery
event and the derived history-selected curve bound. -/
theorem win_bound {M R : Type} [Fintype M] [Fintype R] [DecidableEq M] [DecidableEq R]
    (secrets : ProbComp (Fin 113 → Item)) (level : SourceSimulation.Level)
    (oracle : UpstreamTable) (key : ConstructionRequests.Key)
    (adversary : Tree UpstreamInput Item M R AllWords GeneralPayload.Payload)
    (queries : Nat) (bounded : adversary.Within queries)
    (reply : Option (R × GeneralPayload.Payload × AllWords))
    (reachable : ∀ nonce payload words, reply = some (nonce, payload, words) →
      (source secrets level).search oracle key words = some payload)
    (selector : Selector (M × R)) :
    Pr{let table ← $ᵗ (M × R → AllWords)}[
      AdaptivePuzzle.Win (source secrets level)
        (checker (SourceSimulation.lengths level) key.2 selector (program oracle reply adversary))
        oracle table key adversary reply] ≤
    Pr{let table ← $ᵗ (M × R → AllWords)}[
      (source secrets level).badH oracle table key adversary reply] +
      (queries + 1) * CurveForgerBound.alpha (SourceSimulation.lengths level) := by
  have covered := (prEvent_mono ($ᵗ (M × R → AllWords))
    (fun table => AdaptivePuzzle.Win (source secrets level)
      (checker (SourceSimulation.lengths level) key.2 selector (program oracle reply adversary))
      oracle table key adversary reply) _ (fun table wins =>
    AdaptivePuzzle.win_cover (source secrets level) _ oracle table key adversary reply wins)).trans
      (prEvent_or_le _ _ _)
  exact covered.trans (add_le_add le_rfl
    (step3 secrets level oracle key adversary queries bounded reply reachable selector))

/-- The pinned Step 2 is reused literally with ALL-only challenge words
and the proved request-only source simulator. No checker or non-ALL sampler
appears in this base reduction. The nonce draws here remain explicit. -/
theorem base_step2 {M R : Type} [DecidableEq M] [DecidableEq R] [SampleableType R]
    (secrets : ProbComp (Fin 113 → Item)) (level : SourceSimulation.Level)
    (oracle : UpstreamTable) (key : ConstructionRequests.Key)
    (adversary : Tree UpstreamInput Item M R AllWords GeneralPayload.Payload)
    (table : M × R → AllWords) (attempts : Nat) :
    Pr{let rounds ← $ᵗ (Fin attempts → R × AllWords)}[
      (source secrets level).badH oracle table key adversary
        ((source secrets level).rounds oracle key (List.ofFn rounds))] ≤
      SigningSimulation.factor *
        Pr{let nonce ← $ᵗ R; let tree ← SourceSimulation.simulator level ((source secrets level).base.pk key)}[
          Introspection.Malleable.wins (source secrets level).base oracle key
            ((source secrets level).simTree table nonce tree adversary)] +
        prEvent (pure (Introspection.Malleable.wins (source secrets level).base oracle key
          ((source secrets level).botTree table adversary)) : ProbComp Prop) :=
  (source secrets level).step2 (SourceSimulation.simulator level) SigningSimulation.factor
    (SourceSimulation.simulatable secrets level _) oracle key adversary table attempts

end PQSBImprove.Security.AdaptiveCurve
