/- Public-rate domination for the actual legal request-only simulator.
The simulator samples only public assignments and response-indexed private
coins, then uses its eleven actual signing replies. No cell permutation or
secret offset vector is supplied to it. The public lower success rate is
derived from the actual source's disjoint complete-word fibers.

These are fixed-oracle/key ideal-word laws. Shared physical SHA dependence
between the base scheme and challenge table remains a composition obligation. -/
import PQSBImprove.Generator.SigningCoin
import PQSBImprove.Security.SourceSimulation

namespace PQSBImprove.Security.SourceRate
open OracleComp OracleSpec Introspection.Script TypedHashChain Generator
open KeyMaterial SigningFibers SigningWordFibers ConstructionRequests
open scoped ENNReal

/-- Universal one-draw density at a public rate: off-guard keys have zero
release mass; on-guard keys use the derived source-rate theorem. -/
theorem guarded_rate (secrets : ProbComp (Fin 113 → Item)) (lengths : Fin 8 → Nat)
    (puzzleCheck : (Fin 113 → Item) → WordBlock → Payload → Bool)
    (present : SigningSupport.choices.Nonempty)
    (valid : ∀ index, 30 ≤ lengths index) (bounded : ∀ index, lengths index ≤ 59)
    (oracle : UpstreamTable) (key : Key) (event : Set (Payload × WordBlock)) :
    Pr{let words ← $ᵗ WordBlock}[
      ∃ payload, (GuardedSigning.construction secrets lengths puzzleCheck).search oracle key words = some payload ∧
        (payload, words) ∈ event] ≤
      SigningSimulation.factor * SigningRate.lowerRate lengths *
        Pr{let tree ← GuardedSigning.simulator lengths present key.2}[
          ∃ output ∈ (GuardedSigning.construction secrets lengths puzzleCheck).simOut oracle key tree, output ∈ event] := by
  classical
  by_cases guarded : GuardedSigning.Guard oracle key
  · let setup := GuardedSigning.chosen oracle key guarded
    have represented := GuardedSigning.chosen_represents oracle key guarded
    have mass := SigningRate.source_rate_le setup.cells setup.noise lengths present valid bounded inferInstance
      (fun output words => (honestPayload secrets oracle key (GuardedSigning.assignmentOfList output), words) ∈ event)
    have source : ∀ words, (GuardedSigning.construction secrets lengths puzzleCheck).search oracle key words =
        GuardedSigning.sourcePayload secrets oracle key setup lengths words :=
      GuardedSigning.search_on_guard secrets lengths bounded oracle key guarded setup represented
    simp only [source, GuardedSigning.sourcePayload_event]
    rw [GuardedSigning.simulator_event secrets lengths puzzleCheck present valid bounded oracle key setup represented event]
    simpa only [GuardedSigning.assignmentOfList_ofFn] using mass
  · have impossible : ∀ words payload,
        (GuardedSigning.construction secrets lengths puzzleCheck).search oracle key words ≠ some payload := by
      intro words payload
      rw [show (GuardedSigning.construction secrets lengths puzzleCheck).search oracle key words = none from
        GuardedSigning.search_off_guard secrets lengths oracle key guarded words]
      simp
    exact (le_of_eq (prEvent_eq_zero_of_forall_not _ _
      (fun words ⟨payload, returned, _⟩ => impossible words payload returned))).trans zero_le

private theorem option_map_event {Original Target : Type} (encode : Original → Target)
    (value : Option (Original × WordBlock)) (event : Set (Target × WordBlock)) :
    (∃ output ∈ value.map (GeneralPayload.outputMap encode), output ∈ event) ↔
      ∃ output ∈ value, GeneralPayload.outputMap encode output ∈ event := by
  cases value <;> simp

/-- The public-rate law transports to the unrestricted forged-payload
space and the literal SourceSimulation request tree without changing any
ordered values or the full word challenge. -/
theorem source_rate (secrets : ProbComp (Fin 113 → Item)) (level : SourceSimulation.Level)
    (checker : (Fin 113 → Item) → WordBlock → GeneralPayload.Payload → Bool)
    (oracle : UpstreamTable) (key : Key) (event : Set (GeneralPayload.Payload × WordBlock)) :
    Pr{let words ← $ᵗ WordBlock}[
      ∃ payload, (SourceSimulation.construction secrets level checker).search oracle key words = some payload ∧
        (payload, words) ∈ event] ≤
      SigningSimulation.factor * SigningRate.lowerRate (SourceSimulation.lengths level) *
        Pr{let tree ← SourceSimulation.simulator level key.2}[
          ∃ output ∈ (SourceSimulation.construction secrets level checker).simOut oracle key tree, output ∈ event] := by
  have original := guarded_rate secrets (SourceSimulation.lengths level)
    (fun publicKey words payload => checker publicKey words (GeneralPayload.embed payload))
    SigningInhabited.choices_nonempty (SourceSimulation.lengths_valid level) (SourceSimulation.lengths_bounded level)
    oracle key {result | GeneralPayload.outputMap GeneralPayload.embed result ∈ event}
  simpa only [SourceSimulation.construction, GeneralPayload.construction, GeneralPayload.enlarge_search_event,
    SourceSimulation.simulator, GeneralPayload.liftSimulator, prEvent_map,
    GeneralPayload.enlarge_simOut, option_map_event, Set.mem_ofPred_eq] using original

/-- The public coin's rejection mass dominates the actual source on every
guarded setup. Off-guard search aborts and is treated separately. -/
theorem source_failure_le (secrets : ProbComp (Fin 113 → Item)) (level : SourceSimulation.Level)
    (checker : (Fin 113 → Item) → WordBlock → GeneralPayload.Payload → Bool)
    (oracle : UpstreamTable) (key : Key) (guarded : GuardedSigning.Guard oracle key) :
    FirstSuccess.failure ($ᵗ WordBlock) ((SourceSimulation.construction secrets level checker).search oracle key) ≤
      Pr{let result ← SigningCoin.coin (SourceSimulation.lengths level)}[result = false] := by
  let setup := GuardedSigning.chosen oracle key guarded
  have represented := GuardedSigning.chosen_represents oracle key guarded
  have failed (words : WordBlock) :
      (SourceSimulation.construction secrets level checker).search oracle key words = none ↔
        NonceSearch.checkedAttempt setup.cells setup.noise (SourceSimulation.lengths level) words = none := by
    change (GuardedSigning.search secrets (SourceSimulation.lengths level) oracle key words).map GeneralPayload.embed = none ↔ _
    rw [Option.map_eq_none_iff, GuardedSigning.search_on_guard secrets (SourceSimulation.lengths level)
      (SourceSimulation.lengths_bounded level) oracle key guarded setup represented words]
    simp only [GuardedSigning.sourcePayload, Option.map_eq_none_iff]
  rw [FirstSuccess.failure, prEvent_congr _ _ _ failed]
  exact SigningCoin.failure_le setup.cells setup.noise (SourceSimulation.lengths level)
    (SourceSimulation.lengths_valid level) (SourceSimulation.lengths_bounded level) inferInstance

end PQSBImprove.Security.SourceRate
