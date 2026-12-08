/- Project the exact generated physical experiment to its actual verifier
Boolean and cache flag. The stronger joint observation law remains available
for visible-history safety events. This is no bound on bare acceptance. -/
import PQSBImprove.Security.GeneratedSourceAverage

namespace PQSBImprove.Security.GeneratedSourceAcceptance
open OracleComp OracleSpec Selection Segwit Transaction Sighash CanonicalFields
open TypedHashChain ByteDoubleHash ByteOracleDomains LazyDoubleHash Generator GeneratedSourceExecution
open scoped ENNReal

theorem map_samples {A B C D E : Type} (first : ProbComp A) (second : ProbComp B) (third : ProbComp C)
    (left : A → B → C → D) (project : D → E) (right : A → B → C → E)
    (same : ∀ a b c, project (left a b c) = right a b c) :
    project <$> (do let a ← first; let b ← second; let c ← third; pure (left a b c)) =ᵈ
      (do let a ← first; let b ← second; let c ← third; pure (right a b c)) := by
  simp only [map_bind, map_pure, same, EvalDistEq.refl]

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

def accepted (value : GeneratedCompletedSource.View bound count Before After raw index coins) : Prop :=
  value.2.2.1.1.2.1 = true

abbrev Result := RawAcceptedPrefix.Result bound
  (fun value : List Middle × GeneratedPhysicalAcceptance.Value bound count Before After =>
    ⟨raw value.2.2.2, index value.2.2.2⟩) coins

def status (value : (Result (bound := bound) (count := count) (Before := Before) coins raw index × QueryLog (byteSpec bound)) × Cache (Outside32 bound) Middle) : Bool × Bool :=
  (value.1.1.2.1, value.2.failed)

theorem status_raw (enough : 32 ≤ bound)
    (value : (Result (bound := bound) (count := count) (Before := Before) coins raw index × QueryLog (splitSpec bound)) × Cache (Outside32 bound) Middle) :
    status coins raw index (GeneratedSourceComparison.rawObservation enough value) =
      (value.1.1.2.1, value.2.failed) := rfl

theorem status_of_accept (enough : 32 ≤ bound)
    (value : (Result (bound := bound) (count := count) (Before := Before) coins raw index × QueryLog (splitSpec bound)) × Cache (Outside32 bound) Middle)
    (accepted : Bool) (same : value.1.1.2.1 = accepted) :
    status coins raw index (GeneratedSourceComparison.rawObservation enough value) =
      (accepted, value.2.failed) := Prod.ext same rfl

attribute [local irreducible] GeneratedCompletedSource.observed GeneratedCompletedSource.view

/-- The exact status law retains the actual loaded setup state and does
not condition on its generated pool being collision-free. -/
theorem status_law (state : GeneratedSetupCharge.State bound) :
    status coins raw index <$> GeneratedSecurityPrefix.afterSetup large (55 + level.val) pub pubFits coins
      (fun value : GeneratedPhysicalAcceptance.Value bound count Before After => raw value.2.2)
      (fun value => index value.2.2)
      (GeneratedPhysicalAcceptance.continuation large level pub fits contexts
        (components (by omega) contexts builders) publicPre (DeterministicSchedule.productionSchedule scheduleBound) publicPost) state =ᵈ
      (do let beta ← $ᵗ (Middle → Middle)
          let outside ← $ᵗ (CanonicalBlocks.Other bound
            (pool (by omega) state.2.1 state.2.2 state.1.cells state.1.noise) (55 + level.val) pub (fits _) → Curve.DigestSampling.Word)
          let answers ← $ᵗ (AdaptiveBlocks.Answers Fields)
          pure ((GeneratedCompletedSource.view large secrets level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index
            state.2.1 state.2.2 state.1 beta outside answers).2.2.1.1.2.1,
            (GeneratedCompletedSource.observed large level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index
              state.2.1 state.2.2 state.1 beta outside answers).2.failed)) := by
  have law := (GeneratedSourceComparison.afterSetup_law large level pub pubFits fits contexts builders publicPre scheduleBound
    publicPost coins raw index state).map (status coins raw index)
  refine law.trans (map_samples _ _ _ _ _ _ ?_)
  intro beta outside answers
  exact status_of_accept coins raw index (by omega) _ _
    (GeneratedCompletedSource.accepted_eq large secrets level pub pubFits fits contexts builders publicPre scheduleBound
      publicPost coins raw index state.2.1 state.2.2 state.1 beta outside answers)

end PQSBImprove.Security.GeneratedSourceAcceptance
