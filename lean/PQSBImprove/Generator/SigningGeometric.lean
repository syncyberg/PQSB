/- Deterministic nonce-list simulation for the actual signing source in a
fresh finite ideal-word table. The public coin uses the proved lower source
success rate, and every released event keeps its exact nonce, ordered
signed assignment and full nine-word challenge. The loss is one copy of the
joint fiber factor, independent of the scan length.

The mathematical reply sampler here is connected to the legal request-only
simulator by the separate disclosed-fiber law. Prequery cache exposures and
shared raw-hash/base-oracle composition are not asserted by this theorem. -/
import PQSBImprove.Generator.SigningCoin
import PQSBImprove.Generator.SigningFirstSuccess
import PQSBImprove.Security.GeometricSchedule

namespace PQSBImprove.Generator.SigningGeometric
open OracleComp OracleSpec KeyMaterial SigningFibers SigningWordFibers
open Security Security.FirstSuccess
open scoped ENNReal

noncomputable def replies (cells : Equiv.Perm Cell) (noise : Cell → Offset) (lengths : Fin 8 → Nat)
    (present : SigningSupport.choices.Nonempty)
    (valid : ∀ index, 30 ≤ lengths index) (bounded : ∀ index, lengths index ≤ 59) :
    ProbComp SigningFirstSuccess.Release :=
  (fun result : SigningSimulation.Accepted cells noise lengths => (List.ofFn result.1.val, result.2.val)) <$>
    SigningSimulation.simulate cells noise lengths present valid bounded

theorem rejection_le (cells : Equiv.Perm Cell) (noise : Cell → Offset) (lengths : Fin 8 → Nat)
    (valid : ∀ index, 30 ≤ lengths index) (bounded : ∀ index, lengths index ≤ 59)
    (sampler : SampleableType WordBlock) :
    failure (@uniformSample WordBlock sampler) (SigningFirstSuccess.attempt cells noise lengths) ≤
      Pr{let result ← SigningCoin.coin lengths}[result = false] := by
  simpa only [Security.FirstSuccess.failure, SigningFirstSuccess.attempt, Option.map_eq_none_iff] using
    SigningCoin.failure_le cells noise lengths valid bounded sampler

theorem one_draw (cells : Equiv.Perm Cell) (noise : Cell → Offset) (lengths : Fin 8 → Nat)
    (present : SigningSupport.choices.Nonempty)
    (valid : ∀ index, 30 ≤ lengths index) (bounded : ∀ index, lengths index ≤ 59)
    (sampler : SampleableType WordBlock) (event : SigningFirstSuccess.Release → Prop) :
    Pr{let words ← @uniformSample WordBlock sampler}[Picked event (SigningFirstSuccess.attempt cells noise lengths words)] ≤
      SigningSimulation.factor * Pr{let result ← SigningCoin.coin lengths}[result = true] *
        Pr{let result ← replies cells noise lengths present valid bounded}[event result] := by
  rw [SigningCoin.coin_true lengths valid bounded]
  simp only [replies, prEvent_map]
  rw [prEvent_congr _ _ _ (SigningFirstSuccess.attempt_picked cells noise lengths (fun output words => event (output, words)))]
  exact SigningRate.source_rate_le cells noise lengths present valid bounded sampler _

/-- A fresh draw at each fixed nonce is dominated by the same public
geometric schedule and full reply sampler, with no scan-length factor. -/
theorem released_event_le {Nonce : Type}
    (cells : Equiv.Perm Cell) (noise : Cell → Offset) (lengths : Fin 8 → Nat)
    (present : SigningSupport.choices.Nonempty)
    (valid : ∀ index, 30 ≤ lengths index) (bounded : ∀ index, lengths index ≤ 59)
    (sampler : SampleableType WordBlock) (schedule : List Nonce)
    (event : Nonce × SigningFirstSuccess.Release → Prop) :
    Pr{let result ← (GeometricSchedule.search (@uniformSample WordBlock sampler)
      (SigningFirstSuccess.attempt cells noise lengths) schedule)}[Picked event result] ≤
      SigningSimulation.factor *
        Pr{let result ← (GeometricSchedule.simulate (SigningCoin.coin lengths)
          (replies cells noise lengths present valid bounded) schedule)}[Picked event result] :=
  GeometricSchedule.released_event_le _ _ _ _ _
    (rejection_le cells noise lengths valid bounded sampler)
    (one_draw cells noise lengths present valid bounded sampler) schedule event

/-- The original complete uniform word table scanned in the specified
deterministic nonce order has this same bound. Nonce randomness is absent. -/
theorem table_released_event_le {Nonce : Type}
    (cells : Equiv.Perm Cell) (noise : Cell → Offset) (lengths : Fin 8 → Nat)
    (present : SigningSupport.choices.Nonempty)
    (valid : ∀ index, 30 ≤ lengths index) (bounded : ∀ index, lengths index ≤ 59)
    (count : Nat) (schedule : Fin count → Nonce)
    (event : Nonce × SigningFirstSuccess.Release → Prop) :
    Pr{let table ← $ᵗ (Fin count → WordBlock)}[
      Picked event (GeometricSchedule.tableSearch (SigningFirstSuccess.attempt cells noise lengths) schedule table)] ≤
      SigningSimulation.factor *
        Pr{let result ← (GeometricSchedule.simulate (SigningCoin.coin lengths)
          (replies cells noise lengths present valid bounded) (List.ofFn schedule))}[Picked event result] := by
  rw [GeometricSchedule.table_law]
  exact released_event_le cells noise lengths present valid bounded inferInstance _ event

/-- Exhaustion remains an explicit unconditioned term for arbitrary full
output events, rather than being removed by conditioning on success. -/
theorem table_all_event_le {Nonce : Type}
    (cells : Equiv.Perm Cell) (noise : Cell → Offset) (lengths : Fin 8 → Nat)
    (present : SigningSupport.choices.Nonempty)
    (valid : ∀ index, 30 ≤ lengths index) (bounded : ∀ index, lengths index ≤ 59)
    (count : Nat) (schedule : Fin count → Nonce)
    (event : Option (Nonce × SigningFirstSuccess.Release) → Prop) :
    Pr{let table ← $ᵗ (Fin count → WordBlock)}[
      event (GeometricSchedule.tableSearch (SigningFirstSuccess.attempt cells noise lengths) schedule table)] ≤
      SigningSimulation.factor *
        Pr{let result ← (GeometricSchedule.simulate (SigningCoin.coin lengths)
          (replies cells noise lengths present valid bounded) (List.ofFn schedule))}[
            Picked (fun reply => event (some reply)) result] +
      Pr{let table ← $ᵗ (Fin count → WordBlock)}[
        GeometricSchedule.tableSearch (SigningFirstSuccess.attempt cells noise lengths) schedule table = none ∧ event none] := by
  rw [GeometricSchedule.table_law (SigningFirstSuccess.attempt cells noise lengths) count schedule event,
    GeometricSchedule.table_law (SigningFirstSuccess.attempt cells noise lengths) count schedule
      (fun result => result = none ∧ event none)]
  exact GeometricSchedule.all_event_le _ _ _ _ _
    (rejection_le cells noise lengths valid bounded inferInstance)
    (one_draw cells noise lengths present valid bounded inferInstance) _ event

end PQSBImprove.Generator.SigningGeometric
