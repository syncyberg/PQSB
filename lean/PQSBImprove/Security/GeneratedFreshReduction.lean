/- Preserve the concrete spending-context novelty qualification through
original byte-oracle accounting and source-visible simulation. Every event
uses the actual caller value or its proved identical source-view projection.
The remaining offered/idle classification is explicit, not assumed. -/
import PQSBImprove.Security.GeneratedVisibleReduction
import PQSBImprove.Security.GeneratedCompletedNovelty

namespace PQSBImprove.Security.GeneratedFreshReduction
open OracleComp OracleSpec Selection Segwit Transaction Sighash CanonicalFields
open TypedHashChain ByteDoubleHash LazyDoubleHash GeneratedSourceExecution Generator
open scoped ENNReal

theorem raw_qualified_guard {bound : Nat} {Result View : Type} (enough : 32 ≤ bound)
    (good : Prop) (accepted : Result → Bool) (qualifies : Result → Prop)
    (observed : (Result × QueryLog (splitSpec bound)) × Cache (Outside32 bound) Middle)
    (view : View) (event : View → Prop) (result : Bool × View)
    (same : result = (observed.2.failed, view))
    (implication : good → accepted observed.1.1 = true → qualifies observed.1.1 → observed.2.failed = false →
      ¬ CausalBadBound.Bad (CausalByteHistory.unlabel enough observed.1.2) → event view) :
    (good ∧ (accepted (GeneratedSourceComparison.rawObservation enough observed).1.1 = true ∧
      qualifies (GeneratedSourceComparison.rawObservation enough observed).1.1) ∧
      ¬ CausalBadBound.Bad (GeneratedSourceComparison.rawObservation enough observed).1.2 ∧
      (GeneratedSourceComparison.rawObservation enough observed).2.failed = false) →
    good ∧ result.1 = false ∧ event result.2 := by
  rw [same]
  rintro ⟨setupGood, ⟨verified, qualified⟩, safe, cacheGood⟩
  exact ⟨setupGood, cacheGood, implication setupGood verified qualified cacheGood safe⟩

noncomputable local instance : DecidableEq Fields := Classical.decEq Fields
noncomputable local instance : SampleableType (Middle → Middle) := instSampleableTypePiFintype

variable {bound count : Nat} {Before After : Type}
    (large : 4000000 ≤ bound) (secrets : ProbComp (Fin 113 → Item)) (level : SourceSimulation.Level)
    (pub : Bytes) (pubFits : pub.length ≤ 75)
    (fits : ∀ pool, blockBound pool (55 + level.val) pub ≤ bound)
    (contexts : Before → Context) (builders : ∀ before, Builder (contexts before))
    (publicPre : Bytecode.CommitmentPool → OracleComp (SharedBaseQueries.RawSpec bound) Before)
    (scheduleBound : count ≤ NonceSchedule.count)
    (publicPost : Bytecode.CommitmentPool → SourceExecution.Prior bound Before →
      SourceExecution.Release count GeneralPayload.Payload → OracleComp (SharedBaseQueries.RawSpec bound) After)
    (coins : UtxoSet) (raw : After → Bytes) (index : After → Nat)

noncomputable def event (background : GeneratedSourceAverage.Background large level pub fits)
    (view : GeneratedCompletedSource.View bound count Before After raw index coins) : Prop :=
  GeneratedCompletedNovelty.Event large level pub fits contexts scheduleBound coins raw index
    background.1.2.1 background.1.2.2 background.1.1 background.2.2 view

variable (checker : (Fin 113 → Item) → SigningWordFibers.WordBlock → GeneralPayload.Payload → Bool)

noncomputable def offeredMass (setups : ProbComp GuardedSigning.Setup) : ℝ≥0∞ :=
  Pr{let background ← GeneratedSourceAverage.backgrounds (count := count) large level pub fits setups;
     let result ← GeneratedSourceAverage.offered large secrets level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index checker
       (event large level pub fits contexts scheduleBound coins raw index) background}[
    GeneratedSetupCharge.Good (by omega) background.1 ∧ result]

noncomputable def idleMass (setups : ProbComp GuardedSigning.Setup) : ℝ≥0∞ :=
  Pr{let background ← GeneratedSourceAverage.backgrounds (count := count) large level pub fits setups;
     let result ← GeneratedSourceAverage.idle large level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index
       (event large level pub fits contexts scheduleBound coins raw index) background}[
    GeneratedSetupCharge.Good (by omega) background.1 ∧ result]

attribute [local irreducible] GeneratedCompletedSource.observed GeneratedCompletedSource.view
  GeneratedSourceAverage.actual GeneratedCompletedNovelty.Event

include checker in
theorem pointwise_guard (background : GeneratedSourceAverage.Background large level pub fits)
    (answers : AdaptiveBlocks.Answers Fields) :
    let original := GeneratedVisibleReduction.originalDraw large level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index background answers
    (GeneratedSetupCharge.Good (by omega) original.1 ∧
      (original.2.1.1.2.1 = true ∧ GeneratedPhysicalNovelty.Fresh contexts (DeterministicSchedule.productionSchedule scheduleBound)
        coins raw index original.2.1.1.1.2) ∧
      ¬ CausalBadBound.Bad original.2.1.2 ∧ original.2.2.failed = false) →
    GeneratedSetupCharge.Good (by omega) background.1 ∧
      (GeneratedVisibleReduction.actualDraw large secrets level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index background answers).1 = false ∧
      event large level pub fits contexts scheduleBound coins raw index background
        (GeneratedVisibleReduction.actualDraw large secrets level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index background answers).2 := by
  exact raw_qualified_guard (by omega) _ (fun value => value.2.1)
    (fun value => GeneratedPhysicalNovelty.Fresh contexts (DeterministicSchedule.productionSchedule scheduleBound) coins raw index value.1.2)
    (GeneratedCompletedSource.observed large level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index
      background.1.2.1 background.1.2.2 background.1.1 background.2.1 background.2.2 answers)
    (GeneratedCompletedSource.view large secrets level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index
      background.1.2.1 background.1.2.2 background.1.1 background.2.1 background.2.2 answers)
    (event large level pub fits contexts scheduleBound coins raw index background)
    (GeneratedVisibleReduction.actualDraw large secrets level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index background answers) rfl
    (fun distinct => GeneratedCompletedNovelty.original_event large secrets level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index
      background.1.2.1 background.1.2.2 background.1.1 background.2.1 background.2.2 checker distinct answers)

include checker in
/-- The actual qualifier and original full-log safety are transported
before the source comparison, on the same joint setup/canonical draw. -/
theorem residual_bound (setups : ProbComp GuardedSigning.Setup) :
    Pr{let result ← GeneratedVisibleReduction.originalJoint large level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index setups}[
      GeneratedSetupCharge.Good (by omega) result.1 ∧
        (result.2.1.1.2.1 = true ∧ GeneratedPhysicalNovelty.Fresh contexts (DeterministicSchedule.productionSchedule scheduleBound)
          coins raw index result.2.1.1.1.2) ∧
        ¬ CausalBadBound.Bad result.2.1.2 ∧ result.2.2.failed = false] ≤
      Pr{let background ← GeneratedSourceAverage.backgrounds (count := count) large level pub fits setups;
         let result ← GeneratedSourceAverage.actual large secrets level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index background}[
        GeneratedSetupCharge.Good (by omega) background.1 ∧ result.1 = false ∧
          event large level pub fits contexts scheduleBound coins raw index background result.2] := by
  exact GeneratedVisibleReduction.draw_sampled_bound _ _ _ _
    (GeneratedVisibleReduction.actualDraw large secrets level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index) _ _ _
    (GeneratedVisibleReduction.joint_law large level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index setups)
    (GeneratedVisibleReduction.actual_definition large secrets level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index)
    (pointwise_guard large secrets level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index checker)

/-- Source comparison retains context novelty in both the successful
public-offer branch and the exact exhaustion branch. -/
theorem source_bound (setups : ProbComp GuardedSigning.Setup) (preQueries postQueries : Nat)
    (preBound : ∀ pool, IsTotalQueryBound (publicPre pool) preQueries)
    (postBound : ∀ pool prior released, IsTotalQueryBound (publicPost pool prior released) postQueries) :
    Pr{let result ← GeneratedVisibleReduction.originalJoint large level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index setups}[
      GeneratedSetupCharge.Good (by omega) result.1 ∧
        (result.2.1.1.2.1 = true ∧ GeneratedPhysicalNovelty.Fresh contexts (DeterministicSchedule.productionSchedule scheduleBound)
          coins raw index result.2.1.1.1.2) ∧
        ¬ CausalBadBound.Bad result.2.1.2 ∧ result.2.2.failed = false] ≤
      SigningSimulation.factor * offeredMass large secrets level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index checker setups +
      idleMass large level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index setups +
      (3 * ((113 + preQueries + 4 : Nat) : ℝ≥0∞) + (postQueries + 80068 : Nat)) *
        SigningRate.upperRate (SourceSimulation.lengths level) := by
  exact (residual_bound large secrets level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index checker setups).trans
    (GeneratedSourceAverage.source_bound large secrets level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index checker
      (event large level pub fits contexts scheduleBound coins raw index) setups preQueries postQueries preBound postBound)

/-- Actual byte-level acceptance for a new, duplicate-free spending context
is reduced to visible public-offer/exhaustion events with one copy of every
proved source, setup and raw-oracle error term. -/
theorem original_bound (setups : ProbComp GuardedSigning.Setup) (preQueries postQueries : Nat)
    (preBound : ∀ pool, IsTotalQueryBound (publicPre pool) preQueries)
    (postBound : ∀ pool prior released, IsTotalQueryBound (publicPost pool prior released) postQueries) :
    Pr{let result ← GeneratedPhysicalNovelty.original large level pub fits contexts
          (components (by omega) contexts builders) publicPre (DeterministicSchedule.productionSchedule scheduleBound) publicPost coins raw index setups}[
      result.2 = true ∧ GeneratedPhysicalNovelty.Fresh contexts (DeterministicSchedule.productionSchedule scheduleBound) coins raw index result.1] ≤
      SigningSimulation.factor * offeredMass large secrets level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index checker setups +
      idleMass large level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index setups +
      (3 * ((113 + preQueries + 4 : Nat) : ℝ≥0∞) + (postQueries + 80068 : Nat)) * SigningRate.upperRate (SourceSimulation.lengths level) +
      GeneratedChain.collisionBound + RawTableReduction.birthday (113 + (preQueries + 4 + 20 * count + postQueries) + 80068) +
      CausalBadBound.charge bound (113 + (preQueries + 4 + 20 * count + postQueries) + 80068) := by
  have initial := GeneratedPhysicalNovelty.guarded_bound large level pub fits contexts
    (components (by omega) contexts builders) publicPre (DeterministicSchedule.productionSchedule scheduleBound) publicPost coins raw index
    pubFits setups preQueries postQueries preBound postBound
  have remaining := source_bound large secrets level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index checker
    setups preQueries postQueries preBound postBound
  simp only [GeneratedVisibleReduction.originalJoint, prEvent_norm] at remaining
  exact initial.trans (add_le_add (add_le_add (add_le_add remaining le_rfl) le_rfl) le_rfl)

end PQSBImprove.Security.GeneratedFreshReduction
