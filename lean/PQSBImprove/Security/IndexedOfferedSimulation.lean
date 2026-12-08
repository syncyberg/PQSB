/- Compose adaptive-address signing replacement with the public source
request-tree simulator, retaining full observations and paying one factor.
Exhaustion is excluded explicitly from the successful-release event.
Generated-setup locality remains a separate physical-byte obligation. -/
import PQSBImprove.Security.IndexedSigningDraws
import PQSBImprove.Security.FixedScheduleSimulation

namespace PQSBImprove.Security.IndexedOfferedSimulation
open OracleComp OracleSpec Introspection.Script TypedHashChain Generator
open SigningWordFibers ConstructionRequests FirstSuccess
open scoped ENNReal

/-- Integrating a pointwise domination pays its factor once. -/
theorem average_factor {Original : Type} (sample : ProbComp Original)
    (left right : Original → ProbComp Prop) (factor : ℝ≥0∞)
    (bounded : ∀ original, prEvent (left original) ≤ factor * prEvent (right original)) :
    prEvent (sample >>= left) ≤ factor * prEvent (sample >>= right) := by
  rw [prEvent_bind_eq_tsum_prEvent, prEvent_bind_eq_tsum_prEvent, ← ENNReal.tsum_mul_left]
  apply tsum_le_tsum
  intro original
  simpa only [id_map, mul_left_comm] using
    mul_le_mul_of_nonneg_left (bounded original)
      (show 0 ≤ Pr{let other ← sample}[other = original] from zero_le)

variable {Original : Type} {count : Nat}

/-- Independent observations remain inside both experiments. -/
theorem release_bound (secrets : ProbComp (Fin 113 → Item)) (level : SourceSimulation.Level)
    (checker : (Fin 113 → Item) → WordBlock → GeneralPayload.Payload → Bool)
    (oracle : UpstreamTable) (key : Key) (sample : ProbComp Original)
    (event : Original → Fin count × GeneralPayload.Payload × WordBlock → Prop) :
    Pr{let draws ← $ᵗ (Fin count → WordBlock); let original ← sample}[
      Picked (event original) (IndexedSigningDraws.release
        (SourceSimulation.construction secrets level checker) oracle key draws)] ≤
      SigningSimulation.factor *
        Pr{let offered ← FixedScheduleSimulation.simulator level (List.ofFn (id : Fin count → Fin count)) key.2;
           let original ← sample}[
          Picked (event original) (GeometricRequests.execute
            ((SourceSimulation.construction secrets level checker).simOut oracle key) offered)] := by
  have leftSwap := (EvalDistEq.bind_bind_swap ($ᵗ (Fin count → WordBlock)) sample
    (fun draws original => pure (Picked (event original) (IndexedSigningDraws.release
      (SourceSimulation.construction secrets level checker) oracle key draws)))).prEvent_eq id
  have rightSwap := (EvalDistEq.bind_bind_swap
    (FixedScheduleSimulation.simulator level (List.ofFn (id : Fin count → Fin count)) key.2) sample
    (fun offered original => pure (Picked (event original) (GeometricRequests.execute
      ((SourceSimulation.construction secrets level checker).simOut oracle key) offered)))).prEvent_eq id
  simp only [id_map, prEvent_norm] at leftSwap rightSwap
  rw [leftSwap, rightSwap]
  apply average_factor
  intro original
  simpa only [IndexedSigningDraws.release, SigningPostGame.outcome, id_eq, prEvent_norm] using
    FixedScheduleSimulation.table_released_event_le secrets level checker oracle key count id (event original)

variable {Domain Before After : Type} [DecidableEq Domain] [Fintype Domain]

abbrev Observation (Before After Domain : Type) (count : Nat) :=
  SigningGame.Observation Before After Domain WordBlock GeneralPayload.Payload count

def successful (event : Observation Before After Domain count → Prop)
    (observation : Observation Before After Domain count) : Prop :=
  observation.2.1.isSome = true ∧ event observation

def afterRelease (oracle : UpstreamTable)
    (pre : Strategy UpstreamInput Item Domain WordBlock Before)
    (indices : Before → Fin count → Domain)
    (post : Before → SigningPostGame.Outcome count GeneralPayload.Payload WordBlock →
      Strategy UpstreamInput Item Domain WordBlock After)
    (original : Domain → WordBlock) (released : Fin count × GeneralPayload.Payload × WordBlock) :
    Observation Before After Domain count :=
  let before := CacheRefresh.observed oracle pre original
  (before, some released, RejectedQueries.observe oracle
    (SigningPatch.patch (indices before.1) original (some released)) (post before.1 (some released)))

/-- The public sampler is independent of the original table. Its request
execution can later be replaced by the proved honest root-only view. -/
noncomputable def offered (secrets : ProbComp (Fin 113 → Item)) (level : SourceSimulation.Level)
    (checker : (Fin 113 → Item) → WordBlock → GeneralPayload.Payload → Bool)
    (oracle : UpstreamTable) (key : Key)
    (pre : Strategy UpstreamInput Item Domain WordBlock Before)
    (indices : Before → Fin count → Domain)
    (post : Before → SigningPostGame.Outcome count GeneralPayload.Payload WordBlock →
      Strategy UpstreamInput Item Domain WordBlock After)
    (event : Observation Before After Domain count → Prop) : ProbComp Prop := do
  let choice ← FixedScheduleSimulation.simulator level (List.ofFn (id : Fin count → Fin count)) key.2
  let original ← $ᵗ (Domain → WordBlock)
  pure (Picked (fun released => event (afterRelease oracle pre indices post original released))
    (GeometricRequests.execute ((SourceSimulation.construction secrets level checker).simOut oracle key) choice))

theorem indexed_bound (secrets : ProbComp (Fin 113 → Item)) (level : SourceSimulation.Level)
    (checker : (Fin 113 → Item) → WordBlock → GeneralPayload.Payload → Bool)
    (oracle : UpstreamTable) (key : Key)
    (pre : Strategy UpstreamInput Item Domain WordBlock Before)
    (indices : Before → Fin count → Domain)
    (post : Before → SigningPostGame.Outcome count GeneralPayload.Payload WordBlock →
      Strategy UpstreamInput Item Domain WordBlock After)
    (event : Observation Before After Domain count → Prop) :
    prEvent (IndexedSigningDraws.indexed (SourceSimulation.construction secrets level checker)
      oracle key pre indices post (successful event)) ≤
      SigningSimulation.factor * prEvent (offered secrets level checker oracle key pre indices post event) := by
  have pointwise (original : Domain → WordBlock) (released : SigningPostGame.Outcome count GeneralPayload.Payload WordBlock) :
      successful event (CacheRefresh.observed oracle pre original, released,
        RejectedQueries.observe oracle
          (SigningPatch.patch (indices (CacheRefresh.observed oracle pre original).1) original released)
          (post (CacheRefresh.observed oracle pre original).1 released)) ↔
        Picked (fun value => event (afterRelease oracle pre indices post original value)) released := by
    cases released <;> simp only [successful, Option.isSome_none, Bool.false_eq_true,
      false_and, Picked, Option.isSome_some, true_and, afterRelease]
  simpa only [IndexedSigningDraws.indexed, offered, prEvent_norm, pointwise] using
    release_bound secrets level checker oracle key ($ᵗ (Domain → WordBlock))
      (fun original released => event (afterRelease oracle pre indices post original released))

/-- One source simulation factor and the original adaptive exposure charge. -/
theorem actual_bound (secrets : ProbComp (Fin 113 → Item)) (level : SourceSimulation.Level)
    (checker : (Fin 113 → Item) → WordBlock → GeneralPayload.Payload → Bool)
    (oracle : UpstreamTable) (key : Key)
    (pre : Strategy UpstreamInput Item Domain WordBlock Before)
    (indices : Before → Fin count → Domain) (injective : ∀ before, Function.Injective (indices before))
    (post : Before → SigningPostGame.Outcome count GeneralPayload.Payload WordBlock →
      Strategy UpstreamInput Item Domain WordBlock After)
    (preQueries postQueries : Nat) (preBound : pre.Within (fun _ _ => True) preQueries)
    (postBound : ∀ before released, (post before released).Within (fun _ _ => True) postQueries)
    (event : Observation Before After Domain count → Prop) :
    Pr{let table ← $ᵗ (Domain → WordBlock)}[
      SigningGame.actual (SourceSimulation.construction secrets level checker)
        oracle key pre indices post (successful event) table] ≤
      SigningSimulation.factor * prEvent (offered secrets level checker oracle key pre indices post event) +
        (2 * (preQueries : ℝ≥0∞) + postQueries) * SigningRate.upperRate (SourceSimulation.lengths level) := by
  have first := IndexedSigningDraws.actual_le_indexed (SourceSimulation.construction secrets level checker)
    oracle key pre indices injective post preQueries postQueries preBound postBound (successful event)
  exact first.trans (add_le_add (indexed_bound secrets level checker oracle key pre indices post event)
    (mul_le_mul_of_nonneg_left (SigningExposure.source_success_le secrets level checker oracle key) zero_le))

end PQSBImprove.Security.IndexedOfferedSimulation
