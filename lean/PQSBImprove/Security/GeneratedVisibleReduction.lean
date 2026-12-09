/- Compare original byte-level acceptance with the proved source-visible
offered/idle experiments. The original raw safety guard is consumed by the
same-run visibility theorem before applying source simulation. Legitimate
released-context spending remains inside these events; no negligible bound
on unqualified acceptance is asserted. -/
import PQSBImprove.Security.GeneratedCompletedVisible
import PQSBImprove.Security.GeneratedSourceAverage

namespace PQSBImprove.Security.GeneratedVisibleReduction
open OracleComp OracleSpec Selection Segwit Transaction Sighash CanonicalFields
open TypedHashChain ByteDoubleHash LazyDoubleHash GeneratedSourceExecution Generator
open scoped ENNReal

theorem draw_bound {Background Draw Left Right : Type} (backgrounds : ProbComp Background)
    (draws : ProbComp Draw) (original : ProbComp Left)
    (left : Background → Draw → Left) (right : Background → Draw → Right)
    (leftEvent : Left → Prop) (rightEvent : Background → Right → Prop)
    (law : original =ᵈ (do let background ← backgrounds; let draw ← draws; pure (left background draw)))
    (implication : ∀ background draw, leftEvent (left background draw) → rightEvent background (right background draw)) :
    Pr{let result ← original}[leftEvent result] ≤
      Pr{let background ← backgrounds; let result ← (do let draw ← draws; pure (right background draw))}[
        rightEvent background result] := by
  rw [law.prEvent_eq leftEvent]
  have mono := prEvent_mono (do let background ← backgrounds; let draw ← draws; pure (background, draw))
    (fun pair => leftEvent (left pair.1 pair.2)) (fun pair => rightEvent pair.1 (right pair.1 pair.2))
    (fun pair => implication pair.1 pair.2)
  simpa only [prEvent_norm] using mono

theorem draw_sampled_bound {Background Draw Left Right : Type} (backgrounds : ProbComp Background)
    (draws : ProbComp Draw) (original : ProbComp Left)
    (left : Background → Draw → Left) (right : Background → Draw → Right)
    (sampled : Background → ProbComp Right)
    (leftEvent : Left → Prop) (rightEvent : Background → Right → Prop)
    (law : original =ᵈ (do let background ← backgrounds; let draw ← draws; pure (left background draw)))
    (sampledLaw : ∀ background, sampled background = do let draw ← draws; pure (right background draw))
    (implication : ∀ background draw, leftEvent (left background draw) → rightEvent background (right background draw)) :
    Pr{let result ← original}[leftEvent result] ≤
      Pr{let background ← backgrounds; let result ← sampled background}[rightEvent background result] := by
  simp only [sampledLaw]
  exact draw_bound backgrounds draws original left right leftEvent rightEvent law implication

theorem raw_guard {bound : Nat} {Result View : Type} (enough : 32 ≤ bound)
    (good : Prop) (accepted : Result → Bool)
    (observed : (Result × QueryLog (splitSpec bound)) × Cache (Outside32 bound) Middle)
    (view : View) (event : View → Prop)
    (implication : good → accepted observed.1.1 = true → observed.2.failed = false →
      ¬ CausalBadBound.Bad (CausalByteHistory.unlabel enough observed.1.2) → event view) :
    (good ∧ accepted (GeneratedSourceComparison.rawObservation enough observed).1.1 = true ∧
      ¬ CausalBadBound.Bad (GeneratedSourceComparison.rawObservation enough observed).1.2 ∧
      (GeneratedSourceComparison.rawObservation enough observed).2.failed = false) →
    good ∧ observed.2.failed = false ∧ event view := by
  rintro ⟨setupGood, verified, safe, cacheGood⟩
  exact ⟨setupGood, cacheGood, implication setupGood verified cacheGood safe⟩

theorem raw_guard_result {bound : Nat} {Result View : Type} (enough : 32 ≤ bound)
    (good : Prop) (accepted : Result → Bool)
    (observed : (Result × QueryLog (splitSpec bound)) × Cache (Outside32 bound) Middle)
    (view : View) (event : View → Prop) (result : Bool × View)
    (same : result = (observed.2.failed, view))
    (implication : good → accepted observed.1.1 = true → observed.2.failed = false →
      ¬ CausalBadBound.Bad (CausalByteHistory.unlabel enough observed.1.2) → event view) :
    (good ∧ accepted (GeneratedSourceComparison.rawObservation enough observed).1.1 = true ∧
      ¬ CausalBadBound.Bad (GeneratedSourceComparison.rawObservation enough observed).1.2 ∧
      (GeneratedSourceComparison.rawObservation enough observed).2.failed = false) →
    good ∧ result.1 = false ∧ event result.2 := by
  rw [same]
  exact raw_guard enough good accepted observed view event implication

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
  GeneratedCompletedVisible.Event large level pub fits contexts scheduleBound coins raw index
    background.1.2.1 background.1.2.2 background.1.1 background.2.2 view

noncomputable def originalJoint (setups : ProbComp GuardedSigning.Setup) := do
  let state ← GeneratedSetupCharge.experiment (bound := bound) setups
  let result ← GeneratedSecurityPrefix.afterSetup large (55 + level.val) pub pubFits coins
    (fun value : GeneratedPhysicalAcceptance.Value bound count Before After => raw value.2.2)
    (fun value => index value.2.2)
    (GeneratedPhysicalAcceptance.continuation large level pub fits contexts
      (components (by omega) contexts builders) publicPre (DeterministicSchedule.productionSchedule scheduleBound) publicPost) state
  pure (state, result)

noncomputable def originalDraw (background : GeneratedSourceAverage.Background large level pub fits)
    (answers : AdaptiveBlocks.Answers Fields) :=
  (background.1, GeneratedSourceComparison.rawObservation (by omega : 32 ≤ bound)
    (GeneratedCompletedSource.observed large level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index
      background.1.2.1 background.1.2.2 background.1.1 background.2.1 background.2.2 answers))

theorem joint_law (setups : ProbComp GuardedSigning.Setup) :
    originalJoint large level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index setups =ᵈ
      (do let background ← GeneratedSourceAverage.backgrounds (count := count) large level pub fits setups
          let answers ← $ᵗ (AdaptiveBlocks.Answers Fields)
          pure (originalDraw large level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index background answers)) := by
  simpa only [originalJoint, originalDraw, GeneratedSourceAverage.backgrounds, bind_assoc, pure_bind] using
    GeneratedSourceComparison.joint_law large level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index setups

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
  GeneratedSourceAverage.actual GeneratedCompletedVisible.Event

noncomputable def actualDraw (background : GeneratedSourceAverage.Background large level pub fits)
    (answers : AdaptiveBlocks.Answers Fields) : Bool × GeneratedCompletedSource.View bound count Before After raw index coins :=
  ((GeneratedCompletedSource.observed large level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index
    background.1.2.1 background.1.2.2 background.1.1 background.2.1 background.2.2 answers).2.failed,
   GeneratedCompletedSource.view large secrets level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index
    background.1.2.1 background.1.2.2 background.1.1 background.2.1 background.2.2 answers)

theorem actual_definition (background : GeneratedSourceAverage.Background large level pub fits) :
    GeneratedSourceAverage.actual large secrets level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index background =
      (do let answers ← $ᵗ (AdaptiveBlocks.Answers Fields)
          pure (actualDraw large secrets level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index background answers)) := by
  unfold GeneratedSourceAverage.actual
  rfl

include checker in
theorem pointwise_guard (background : GeneratedSourceAverage.Background large level pub fits)
    (answers : AdaptiveBlocks.Answers Fields) :
    let original := originalDraw large level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index background answers
    (GeneratedSetupCharge.Good (by omega) original.1 ∧ original.2.1.1.2.1 = true ∧
      ¬ CausalBadBound.Bad original.2.1.2 ∧ original.2.2.failed = false) →
    GeneratedSetupCharge.Good (by omega) background.1 ∧
      (actualDraw large secrets level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index background answers).1 = false ∧
      event large level pub fits contexts scheduleBound coins raw index background
        (actualDraw large secrets level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index background answers).2 := by
  exact raw_guard_result (by omega) _ (fun value => value.2.1)
    (GeneratedCompletedSource.observed large level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index
      background.1.2.1 background.1.2.2 background.1.1 background.2.1 background.2.2 answers)
    (GeneratedCompletedSource.view large secrets level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index
      background.1.2.1 background.1.2.2 background.1.1 background.2.1 background.2.2 answers)
    (event large level pub fits contexts scheduleBound coins raw index background)
    (actualDraw large secrets level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index background answers) rfl
    (fun distinct => GeneratedCompletedVisible.original_event large secrets level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index
      background.1.2.1 background.1.2.2 background.1.1 background.2.1 background.2.2 checker distinct answers)

include checker in
/-- The original full-log safety predicate disappears only after its
same-run implication to the visible event has been proved. -/
theorem residual_bound (setups : ProbComp GuardedSigning.Setup) :
    Pr{let result ← originalJoint large level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index setups}[
      GeneratedSetupCharge.Good (by omega) result.1 ∧ result.2.1.1.2.1 = true ∧
        ¬ CausalBadBound.Bad result.2.1.2 ∧ result.2.2.failed = false] ≤
      Pr{let background ← GeneratedSourceAverage.backgrounds (count := count) large level pub fits setups;
         let result ← GeneratedSourceAverage.actual large secrets level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index background}[
        GeneratedSetupCharge.Good (by omega) background.1 ∧ result.1 = false ∧
          event large level pub fits contexts scheduleBound coins raw index background result.2] := by
  exact draw_sampled_bound _ _ _ _
    (actualDraw large secrets level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index) _ _ _
    (joint_law large level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index setups)
    (actual_definition large secrets level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index)
    (pointwise_guard large secrets level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index checker)

/-- Compare the original guarded accepted event with public offered and
idle events, retaining visible history safety on each side. -/
theorem source_bound (setups : ProbComp GuardedSigning.Setup) (preQueries postQueries : Nat)
    (preBound : ∀ pool, IsTotalQueryBound (publicPre pool) preQueries)
    (postBound : ∀ pool prior released, IsTotalQueryBound (publicPost pool prior released) postQueries) :
    Pr{let result ← originalJoint large level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index setups}[
      GeneratedSetupCharge.Good (by omega) result.1 ∧ result.2.1.1.2.1 = true ∧
        ¬ CausalBadBound.Bad result.2.1.2 ∧ result.2.2.failed = false] ≤
      SigningSimulation.factor * offeredMass large secrets level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index checker setups +
      idleMass large level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index setups +
      (3 * ((113 + preQueries + 4 : Nat) : ℝ≥0∞) + (postQueries + 80068 : Nat)) *
        SigningRate.upperRate (SourceSimulation.lengths level) := by
  exact (residual_bound large secrets level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index checker setups).trans
    (GeneratedSourceAverage.source_bound large secrets level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index checker
      (event large level pub fits contexts scheduleBound coins raw index) setups preQueries postQueries preBound postBound)

/-- The original actual-byte verifier is compared with visible offered and
idle outcomes. These events still contain legitimate released-context
spends; this theorem does not bound unqualified acceptance negligibly. -/
theorem original_bound (setups : ProbComp GuardedSigning.Setup) (preQueries postQueries : Nat)
    (preBound : ∀ pool, IsTotalQueryBound (publicPre pool) preQueries)
    (postBound : ∀ pool prior released, IsTotalQueryBound (publicPost pool prior released) postQueries) :
    Pr{let accepted ← GeneratedPhysicalAcceptance.original large level pub fits contexts
          (components (by omega) contexts builders) publicPre (DeterministicSchedule.productionSchedule scheduleBound) publicPost coins raw index setups}[accepted = true] ≤
      SigningSimulation.factor * offeredMass large secrets level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index checker setups +
      idleMass large level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index setups +
      (3 * ((113 + preQueries + 4 : Nat) : ℝ≥0∞) + (postQueries + 80068 : Nat)) * SigningRate.upperRate (SourceSimulation.lengths level) +
      GeneratedChain.collisionBound + RawTableReduction.birthday (113 + (preQueries + 4 + 20 * count + postQueries) + 80068) +
      CausalBadBound.charge bound (113 + (preQueries + 4 + 20 * count + postQueries) + 80068) := by
  have initial := GeneratedPhysicalAcceptance.guarded_bound large level pub fits contexts
    (components (by omega) contexts builders) publicPre (DeterministicSchedule.productionSchedule scheduleBound) publicPost coins raw index
    pubFits setups preQueries postQueries preBound postBound
  have remaining := source_bound large secrets level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index checker
    setups preQueries postQueries preBound postBound
  simp only [originalJoint, prEvent_norm] at remaining
  exact initial.trans (add_le_add (add_le_add (add_le_add remaining le_rfl) le_rfl) le_rfl)

end PQSBImprove.Security.GeneratedVisibleReduction
