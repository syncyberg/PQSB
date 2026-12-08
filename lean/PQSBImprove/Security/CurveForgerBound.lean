/- Concrete-curve forgery counting for one independently uniform full query
table. Literal Mall membership under a generated, consistently committed,
injective setup recovers the exact prior occurrence and opening bytes. The
checker permits arbitrary existential ECV data, including every short mode.

This is the full-table intermediate game. It does not identify independently
sampled challenges with actual shared SHA/component-hash query executions. -/
import PQSBImprove.Security.CurvePuzzle
import PQSBImprove.Security.GuardedSigning
import PQSBImprove.Security.SourceSimulation
import PQSBImprove.Security.ChallengeExtension

namespace PQSBImprove.Security.CurveForgerBound
open Selection Segwit Encoding Generator TypedHashChain FixedQueries
open Curve.DigestSampling OracleComp OracleSpec Introspection.Malleable
open GeneralPayload
open scoped ENNReal

attribute [local irreducible] PQSB.RelaxedAccepts Curve.curveData PQSB.pairsD
  Curve.TaggedDigestSet PQSB.IsTagArrangement PQSB.TagAccepts PQSB.tagArrangementCount
  SigningSupport.choices FixedQueries.successes

def openingSet (payload : GeneralPayload.Payload) : Finset (Fin 113) := Finset.univ.image payload.openingIndices
def tagSet (payload : GeneralPayload.Payload) : Finset (Fin 113) := Finset.univ.image payload.tagIndices

theorem openingSet_card_le (payload : GeneralPayload.Payload) : (openingSet payload).card ≤ 8 := by
  exact (Finset.card_image_le).trans (by simp)

theorem full_entries (payload : GeneralPayload.Payload) (position : Fin 11)
    (entry : ConstructionRequests.Entry) (value : ConstructionRequests.Value)
    (answered : payload.full position = some (entry, value)) :
    if entry.2 = 0 then entry.1 ∈ openingSet payload else entry.1 ∈ tagSet payload := by
  have same : payload.selections position = entry := congrArg Prod.fst (Option.some.inj answered)
  rw [← same]
  refine Fin.addCases (m := 8) (n := 3) (fun index => ?_) (fun index => ?_) position
  · simp only [selections_opening, ↓reduceIte, openingSet]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ index)
  · simp only [selections_tag, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, tagSet]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ index)

theorem honest_full (secrets : ProbComp (Fin 113 → Item)) (oracle : UpstreamTable)
    (key : ConstructionRequests.Key) (assignment : SigningFibers.Assignment) :
    DerivableIndices.HonestRequests oracle key.1
      (GeneralPayload.embed (ConstructionRequests.honestPayload secrets oracle key assignment)).full := by
  intro position entry value answered
  have same := Option.some.inj answered
  have entryEq : entry = ConstructionRequests.selections assignment position := (congrArg Prod.fst same).symm
  have valueEq : value = (ConstructionRequests.base secrets).sign oracle key position
      (ConstructionRequests.selections assignment position) := (congrArg Prod.snd same).symm
  rw [valueEq, entryEq]
  rfl

/-- Generic upstream derivability applies to every oracle H. No typed-table
restriction or global collision-freedom assumption is inserted here. -/
theorem mall_origins (secrets : ProbComp (Fin 113 → Item)) (oracle : UpstreamTable)
    (key : ConstructionRequests.Key) (released forged : GeneralPayload.Payload)
    (committed : key.2 = HashChain.commit oracle key.1)
    (distinct : Function.Injective key.2)
    (honest : DerivableIndices.HonestRequests oracle key.1 released.full)
    (member : forged.baseOf ∈ (ConstructionRequests.base secrets).mall oracle key.2 released.full) :
    PQSB.TagAccepts 113 forged.openingIndices forged.tagIndices ∧
      DisclosedIndices (openingSet released) (tagSet released) forged.openingIndices forged.tagIndices ∧
      (∀ index : Fin 8, forged.values (index.castAdd 3) = .inl (key.1 (forged.openingIndices index))) := by
  rw [ConstructionRequests.base, HashChain.mem_mall_iff] at member
  obtain ⟨verified, derived⟩ := member
  rw [HashChain.verify_iff] at verified
  have arranged := (GeneralPayload.admissible_iff forged).mp verified.1
  have unique : Function.Injective (HashChain.commit oracle key.1) := committed ▸ distinct
  have checks := verified.2
  rw [committed] at checks
  have opening : ∀ index : Fin 8,
      forged.openingIndices index ∈ openingSet released ∧
        forged.values (index.castAdd 3) = .inl (key.1 (forged.openingIndices index)) := by
    intro index
    have checked := checks (index.castAdd 3)
    have derivation := derived (index.castAdd 3)
    simp only [Payload.baseOf, selections_opening] at checked derivation
    obtain ⟨⟨position, earlier, atMost, answered⟩, exactValue⟩ :=
      DerivableIndices.verified_derivable_source honest unique (forged.openingIndices index) 0
        (forged.values (index.castAdd 3)) checked derivation
    have zero : earlier = 0 := le_antisymm atMost (Fin.zero_le _)
    subst earlier
    exact ⟨by simpa only [↓reduceIte] using full_entries released position _ _ answered, exactValue⟩
  have tags : ∀ index : Fin 3, forged.tagIndices index ∈ openingSet released ∪ tagSet released := by
    intro index
    have checked := checks (index.natAdd 8)
    have derivation := derived (index.natAdd 8)
    simp only [Payload.baseOf, selections_tag] at checked derivation
    obtain ⟨⟨position, earlier, _, answered⟩, _⟩ :=
      DerivableIndices.verified_derivable_source honest unique (forged.tagIndices index) 1
        (forged.values (index.natAdd 8)) checked derivation
    have included := full_entries released position _ _ answered
    by_cases root : earlier = 0
    · exact Finset.mem_union_left _ (by simpa only [root, ↓reduceIte] using included)
    · exact Finset.mem_union_right _ (by simpa only [root, ↓reduceIte] using included)
  exact ⟨arranged, ⟨fun index => (opening index).1, tags⟩, fun index => (opening index).2⟩

noncomputable def events (limits : Fin 8 → Nat) (setup : GuardedSigning.Setup)
    (released : GeneralPayload.Payload) (alternative : AlternativeWords) : Finset (Fin 9 → ZMod scalarOrder) :=
  Curve.TaggedDigestSet limits (fun index => (Generator.KeyMaterial.generated setup.cells setup.noise index : ZMod scalarOrder))
    (alternativeAfter alternative) (alternativeBefore alternative) (openingSet released) (tagSet released)

/-- Literal Mall and the actual curve checker imply the already-counted
event for the same prior payload and same full digest table. -/
theorem mall_counted (secrets : ProbComp (Fin 113 → Item)) (oracle : UpstreamTable)
    (key : ConstructionRequests.Key) (setup : GuardedSigning.Setup)
    (represented : GuardedSigning.Represents key setup)
    (committed : key.2 = HashChain.commit oracle key.1) (distinct : Function.Injective key.2)
    (released forged : GeneralPayload.Payload)
    (honest : DerivableIndices.HonestRequests oracle key.1 released.full)
    (limits : Fin 8 → Nat) (table : Table)
    (checked : CurvePuzzle.check limits key.2 table forged = true)
    (member : forged.baseOf ∈ (ConstructionRequests.base secrets).mall oracle key.2 released.full) :
    table ∈ successes (events limits setup released) := by
  obtain ⟨accepted, disclosed, values⟩ := mall_origins secrets oracle key released forged committed distinct honest member
  have arrangement := Segwit.prior_arrangement accepted disclosed (openingSet_card_le released)
  have puzzle := (CurvePuzzle.check_iff limits key.2 table forged).mp checked
  have gates : ∀ index, CurvePuzzle.Gate limits table index
      (Generator.KeyMaterial.generated setup.cells setup.noise (forged.openingIndices index)) := by
    intro index
    have parsed : parseSignature (bytes (key.1 (forged.openingIndices index))) =
        some (ReferenceKeys.references setup.cells setup.noise (forged.openingIndices index)).signature := by
      rw [represented]
      exact (ReferenceKeys.references _ _ _).parsed
    have gate := CurvePuzzle.scalar_from_value limits table forged puzzle index _ _ (values index) parsed
    simpa only [ReferenceKeys.references_scalar] using gate
  simp only [successes, Finset.mem_filter, Finset.mem_univ, true_and]
  exact CurvePuzzle.counted limits table forged _ (openingSet released) (tagSet released) arrangement gates

/-- The actual first-plan check fixes the arrangement count of the released
eight roots and three tags. Forged payloads remain unrestricted. -/
theorem released_count (secrets : ProbComp (Fin 113 → Item)) (oracle : UpstreamTable)
    (key : ConstructionRequests.Key) (assignment : SigningFibers.Assignment)
    (supported : assignment ∈ SigningSupport.choices) :
    PQSB.tagArrangementCount 113
      (openingSet (GeneralPayload.embed (ConstructionRequests.honestPayload secrets oracle key assignment)))
      (tagSet (GeneralPayload.embed (ConstructionRequests.honestPayload secrets oracle key assignment))) = 1 := by
  obtain ⟨_, _, _, _, _, count⟩ := ConstructionRequests.supported_plan assignment supported
  exact count

noncomputable def rationalAlpha (limits : Fin 8 → Nat) : ℚ :=
  (PQSB.arrNum 1 limits : ℚ) / (scalarOrder : ℚ) ^ 9 + Curve.WordCounting.reductionBias

noncomputable def alpha (limits : Fin 8 → Nat) : ℝ≥0∞ :=
  ENNReal.ofReal (rationalAlpha limits : ℝ)

/-- A finite set has its cardinality fraction under the literal VCV uniform
sampler. Keeping this generic avoids evaluating concrete finite enumerators. -/
theorem uniform_finset_mass {Value : Type} [Fintype Value] [SampleableType Value]
    (accepted : Finset Value) :
    Pr{let value ← $ᵗ Value}[value ∈ accepted] =
      ENNReal.ofReal (((accepted.card : ℚ) / Fintype.card Value : ℚ) : ℝ) := by
  classical
  rw [SampleableType.prEvent_uniformSample_eq_ofReal]
  have filtered : Finset.univ.filter (fun value => value ∈ accepted) = accepted := by ext; simp
  rw [filtered]
  simp only [Rat.cast_div, Rat.cast_natCast]

theorem uniform_table_mass
    (family : AlternativeWords → Finset (Fin 9 → ZMod scalarOrder)) :
    Pr{let table ← $ᵗ Table}[table ∈ successes family] =
      ENNReal.ofReal (tableProbability family : ℝ) :=
  uniform_finset_mass (successes family)

theorem counted_probability (secrets : ProbComp (Fin 113 → Item)) (oracle : UpstreamTable)
    (key : ConstructionRequests.Key) (setup : GuardedSigning.Setup)
    (assignment : SigningFibers.Assignment) (supported : assignment ∈ SigningSupport.choices)
    (limits : Fin 8 → Nat) (bounded : ∀ index, limits index ≤ 59) :
    Pr{let table ← $ᵗ Table}[table ∈ successes
      (events limits setup (GeneralPayload.embed (ConstructionRequests.honestPayload secrets oracle key assignment)))] ≤
      alpha limits := by
  rw [uniform_table_mass]
  apply ENNReal.ofReal_le_ofReal
  apply Rat.cast_le.mpr
  apply tableProbability_le
  intro alternative
  have counted := Curve.WordCounting.tagged_wordProbability_le limits bounded
    (fun index => (Generator.KeyMaterial.generated setup.cells setup.noise index : ZMod scalarOrder))
    (alternativeAfter alternative) (alternativeBefore alternative)
    (openingSet (GeneralPayload.embed (ConstructionRequests.honestPayload secrets oracle key assignment)))
    (tagSet (GeneralPayload.embed (ConstructionRequests.honestPayload secrets oracle key assignment)))
  rw [released_count secrets oracle key assignment supported] at counted
  exact counted

/-- Count every arbitrary forged payload admitted by the curve checker and
literal Mall relation, conditional only on an actual supported release and
the generated setup guard. -/
theorem forgery_probability (secrets : ProbComp (Fin 113 → Item)) (oracle : UpstreamTable)
    (key : ConstructionRequests.Key) (setup : GuardedSigning.Setup)
    (represented : GuardedSigning.Represents key setup)
    (committed : key.2 = HashChain.commit oracle key.1) (distinct : Function.Injective key.2)
    (assignment : SigningFibers.Assignment) (supported : assignment ∈ SigningSupport.choices)
    (limits : Fin 8 → Nat) (bounded : ∀ index, limits index ≤ 59) :
    Pr{let table ← $ᵗ Table}[∃ forged : GeneralPayload.Payload,
      CurvePuzzle.check limits key.2 table forged = true ∧
      (ConstructionRequests.base secrets).verify oracle key.2 forged.baseOf.1 forged.baseOf.2 = true ∧
      forged.baseOf ∈ (ConstructionRequests.base secrets).mall oracle key.2
        (GeneralPayload.embed (ConstructionRequests.honestPayload secrets oracle key assignment)).full] ≤
      alpha limits := by
  refine le_trans (prEvent_mono _ _ _ ?_) (counted_probability secrets oracle key setup assignment supported limits bounded)
  rintro table ⟨forged, checked, _, member⟩
  exact mall_counted secrets oracle key setup represented committed distinct _ forged
    (honest_full secrets oracle key assignment) limits table checked member

/-- The actual guarded source search, with its complete enlarged payload
space, now receives the independent full-table challenge and concrete curve
checker. The source's former checker is unused by search or simulation. -/
noncomputable def construction (secrets : ProbComp (Fin 113 → Item)) (level : SourceSimulation.Level) :=
  ChallengeExtension.construction
    (SourceSimulation.construction secrets level (fun _ _ _ => true))
    (CurvePuzzle.check (SourceSimulation.lengths level))

theorem construction_search (secrets : ProbComp (Fin 113 → Item)) (level : SourceSimulation.Level)
    (oracle : UpstreamTable) (key : ConstructionRequests.Key) (table : Table) :
    (construction secrets level).search oracle key table =
      (GuardedSigning.search secrets (SourceSimulation.lengths level) oracle key (allAnswers table)).map
        GeneralPayload.embed := rfl

theorem construction_base (secrets : ProbComp (Fin 113 → Item)) (level : SourceSimulation.Level) :
    (construction secrets level).base = ConstructionRequests.base secrets := rfl

theorem construction_baseOf (secrets : ProbComp (Fin 113 → Item)) (level : SourceSimulation.Level) :
    (construction secrets level).baseOf = GeneralPayload.Payload.baseOf := rfl

theorem construction_full (secrets : ProbComp (Fin 113 → Item)) (level : SourceSimulation.Level)
    (payload : GeneralPayload.Payload) :
    (construction secrets level).full payload = payload.full := rfl

theorem construction_check (secrets : ProbComp (Fin 113 → Item)) (level : SourceSimulation.Level) :
    (construction secrets level).check = CurvePuzzle.check (SourceSimulation.lengths level) := rfl

/-- Literal upstream ForgerBound, for every H and key. Reachable releases
supply the guard and actual first-plan certificate; adversarial payloads are
not restricted to the search image or to the honest source predicate. -/
theorem forgerBound (secrets : ProbComp (Fin 113 → Item)) (level : SourceSimulation.Level) :
    (construction secrets level).ForgerBound (alpha (SourceSimulation.lengths level)) := by
  intro oracle key released reachable
  obtain ⟨table, found⟩ := reachable
  rw [construction_search] at found
  obtain ⟨original, returned, same⟩ := Option.map_eq_some_iff.mp found
  subst released
  have guard := GuardedSigning.search_requires_guard secrets (SourceSimulation.lengths level)
    oracle key (allAnswers table) original returned
  obtain ⟨setup, represented⟩ := guard.generated
  obtain ⟨assignment, supported, _, originalEq⟩ :=
    (GuardedSigning.search_output_iff secrets (SourceSimulation.lengths level)
      (SourceSimulation.lengths_bounded level) oracle key guard setup represented
      (allAnswers table) original).mp returned
  rw [originalEq]
  exact forgery_probability secrets oracle key setup represented guard.committed guard.distinct
    assignment supported (SourceSimulation.lengths level) (SourceSimulation.lengths_bounded level)

noncomputable def simulator (level : SourceSimulation.Level) :=
  ChallengeExtension.simulator (SourceSimulation.simulator level)

/-- Independent challenge extension preserves the already-derived source
simulation factor and its full payload/challenge output law. -/
theorem simulatable (secrets : ProbComp (Fin 113 → Item)) (level : SourceSimulation.Level) :
    (construction secrets level).Simulatable (simulator level) SigningSimulation.factor :=
  ChallengeExtension.simulatable _ _ _ _ (SourceSimulation.simulatable secrets level _)

theorem simulator_within (level : SourceSimulation.Level) (publicKey : Fin 113 → Item)
    (tree : Introspection.Script.SimTree UpstreamInput Item ConstructionRequests.Entry
      ConstructionRequests.Value 11 (GeneralPayload.Payload × Table))
    (member : tree ∈ support (simulator level publicKey)) : tree.Within 0 :=
  ChallengeExtension.simulator_within _ publicKey 0 (SourceSimulation.simulator_within level publicKey)
    tree member

end PQSBImprove.Security.CurveForgerBound
