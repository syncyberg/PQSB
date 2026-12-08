/- Public-rate specialization of both post-signing continuation branches.
The exact source search fixes each feasible release or exhaustion event;
the original cache and full post-query observation are preserved. These
are witnessed conditional bounds, not unconditional game probabilities. -/
import PQSBImprove.Security.ExhaustedContinuation

namespace PQSBImprove.Security.SigningPostRate
open OracleComp OracleSpec Introspection.Script TypedHashChain Generator
open ConstructionRequests SigningWordFibers
open scoped ENNReal

variable {Domain Return Nonce : Type} {count : Nat}
  [DecidableEq Domain] [Fintype Domain]

theorem success_bounds (secrets : ProbComp (Fin 113 → Item)) (level : SourceSimulation.Level)
    (checker : (Fin 113 → Item) → WordBlock → GeneralPayload.Payload → Bool)
    (oracle : UpstreamTable) (key : Key) (indices : Fin count → Domain)
    (schedule : Fin count → Nonce) (distinct : Function.Injective schedule)
    (chosen : Fin count) (value : WordBlock) (payload : GeneralPayload.Payload)
    (accepted : (SourceSimulation.construction secrets level checker).search oracle key value = some payload)
    (witness : Domain → WordBlock)
    (released : (SourceSimulation.construction secrets level checker).rounds oracle key
      (List.ofFn fun index => (schedule index, witness (indices index))) = some (schedule chosen, payload, value))
    (cache : Domain → Option WordBlock) (postquery : Strategy UpstreamInput Item Domain WordBlock Return)
    (queries : Nat) (bounded : postquery.Within (fun _ _ => True) queries)
    (event : Return × List (Domain × WordBlock) → Prop) :
    let construction := SourceSimulation.construction secrets level checker
    let conditioned := Pr{let table ← $ᵗ (Domain → WordBlock)}[
      CachedContinuation.Release construction oracle key indices schedule chosen value payload table ∧
        event (RejectedQueries.observe oracle (completeTable (QueryCache.ofFn cache) table) postquery)] /
      Pr{let table ← $ᵗ (Domain → WordBlock)}[
        CachedContinuation.Release construction oracle key indices schedule chosen value payload table]
    let fresh := Pr{let table ← $ᵗ (Domain → WordBlock)}[
      event (RejectedQueries.observe oracle
        (completeTable (QueryCache.ofFn (CachedContinuation.afterCache indices chosen value cache)) table) postquery)]
    let error := queries * SigningRate.upperRate (SourceSimulation.lengths level)
    conditioned ≤ fresh + error ∧ fresh ≤ conditioned + error := by
  dsimp only
  have raised := mul_le_mul_of_nonneg_left
    (SigningExposure.source_success_le secrets level checker oracle key) (show (0 : ℝ≥0∞) ≤ queries from zero_le)
  exact ⟨(CachedContinuation.success_le _ oracle key indices schedule distinct chosen value payload accepted
      witness released cache postquery queries bounded event).trans (add_le_add le_rfl raised),
    (CachedContinuation.fresh_le_success _ oracle key indices schedule distinct chosen value payload accepted
      witness released cache postquery queries bounded event).trans (add_le_add le_rfl raised)⟩

theorem exhaustion_bounds (secrets : ProbComp (Fin 113 → Item)) (level : SourceSimulation.Level)
    (checker : (Fin 113 → Item) → WordBlock → GeneralPayload.Payload → Bool)
    (oracle : UpstreamTable) (key : Key) (indices : Fin count → Domain)
    (schedule : Fin count → Nonce) (witness : Domain → WordBlock)
    (exhausted : ExhaustedContinuation.Exhausted (SourceSimulation.construction secrets level checker)
      oracle key indices schedule witness)
    (cache : Domain → Option WordBlock) (postquery : Strategy UpstreamInput Item Domain WordBlock Return)
    (queries : Nat) (bounded : postquery.Within (fun _ _ => True) queries)
    (event : Return × List (Domain × WordBlock) → Prop) :
    let construction := SourceSimulation.construction secrets level checker
    let conditioned := Pr{let table ← $ᵗ (Domain → WordBlock)}[
      ExhaustedContinuation.Exhausted construction oracle key indices schedule table ∧
        event (RejectedQueries.observe oracle (completeTable (QueryCache.ofFn cache) table) postquery)] /
      Pr{let table ← $ᵗ (Domain → WordBlock)}[ExhaustedContinuation.Exhausted construction oracle key indices schedule table]
    let fresh := Pr{let table ← $ᵗ (Domain → WordBlock)}[
      event (RejectedQueries.observe oracle (completeTable (QueryCache.ofFn cache) table) postquery)]
    let error := queries * SigningRate.upperRate (SourceSimulation.lengths level)
    conditioned ≤ fresh + error ∧ fresh ≤ conditioned + error := by
  dsimp only
  have bounds := ExhaustedContinuation.event_bounds _ oracle key indices schedule witness exhausted
    cache postquery queries bounded event
  have raised := mul_le_mul_of_nonneg_left
    (SigningExposure.source_success_le secrets level checker oracle key) (show (0 : ℝ≥0∞) ≤ queries from zero_le)
  exact ⟨bounds.1.trans (add_le_add le_rfl raised), bounds.2.trans (add_le_add le_rfl raised)⟩

end PQSBImprove.Security.SigningPostRate
