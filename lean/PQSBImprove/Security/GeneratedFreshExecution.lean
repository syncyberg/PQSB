/- The concrete generated CLI execution inherits the fresh-release source
comparison. Four real component prereads enter the prequery budget. The
successful public offered event retains freshness in its actual prelog, while
the no-signature branch and all query exposure terms remain explicit. -/
import PQSBImprove.Security.GeneratedSourceExecution
import PQSBImprove.Security.FreshReleasedLabel

namespace PQSBImprove.Security.GeneratedFreshExecution
open OracleComp OracleSpec Selection Segwit Sighash CanonicalFields TypedHashChain ByteDoubleHash
open Generator SigningWordFibers ConstructionRequests GeneratedSourceExecution
open scoped ENNReal

noncomputable local instance : DecidableEq Fields := Classical.decEq Fields

variable {bound : Nat} {Before After : Type} {count : Nat}
    (enough : 520 ≤ bound) (secrets : ProbComp (Fin 113 → Item)) (level : SourceSimulation.Level)
    (alpha : Outside32 bound → Middle) (terminal : Input bound → Terminal)
    (cells : Equiv.Perm KeyMaterial.Cell) (offsets : KeyMaterial.Cell → KeyMaterial.Offset)
    (checker : (Fin 113 → Item) → WordBlock → GeneralPayload.Payload → Bool)
    (pub : Bytes) (fits : blockBound (pool enough alpha terminal cells offsets) (55 + level.val) pub ≤ bound)
    (contexts : Before → Context) (builders : ∀ before, Builder (contexts before))
    (pre : OracleComp (SharedBaseQueries.RawSpec bound) Before)
    (scheduleBound : count ≤ NonceSchedule.count)
    (post : SourceExecution.Prior bound Before → SourceExecution.Release count GeneralPayload.Payload →
      OracleComp (SharedBaseQueries.RawSpec bound) After)
    (beta : Middle → Middle)
    (outside : CanonicalBlocks.Other bound (pool enough alpha terminal cells offsets) (55 + level.val) pub fits →
      Curve.DigestSampling.Word)

theorem source_bound (distinct : Function.Injective (pool enough alpha terminal cells offsets))
    (preQueries postQueries : Nat) (preBound : IsTotalQueryBound pre preQueries)
    (postBound : ∀ before released, IsTotalQueryBound (post before released) postQueries)
    (event : SourceExecution.View bound count Before After GeneralPayload.Payload → Prop) :
    Pr{let answers ← $ᵗ (AdaptiveBlocks.Answers Fields)}[
      Good enough secrets level alpha terminal cells offsets pub fits contexts builders pre scheduleBound post beta outside answers ∧
        event (physical enough secrets level alpha terminal cells offsets pub fits contexts builders pre scheduleBound post beta outside answers)] ≤
      SigningSimulation.factor * prEvent (IndexedOfferedSimulation.offered secrets level checker
        (oracle enough alpha terminal) (key enough alpha terminal cells offsets)
        (preStrategy enough level alpha terminal cells offsets pub fits contexts builders pre beta outside)
        (indices enough level alpha terminal cells offsets pub fits contexts scheduleBound outside)
        (postStrategy enough level alpha terminal cells offsets pub fits contexts scheduleBound post beta outside)
        (fun observed => ¬ FreshReleasedLabel.Cached
          (indices enough level alpha terminal cells offsets pub fits contexts scheduleBound outside) observed ∧
            event (observed.1.1, observed.2.1, observed.2.2.1))) +
      prEvent (WholeSigningSimulation.idle (oracle enough alpha terminal)
        (preStrategy enough level alpha terminal cells offsets pub fits contexts builders pre beta outside)
        (postStrategy enough level alpha terminal cells offsets pub fits contexts scheduleBound post beta outside)
        (fun observed => event (observed.1.1, observed.2.1, observed.2.2.1))) +
      (3 * ((preQueries + 4 : Nat) : ℝ≥0∞) + postQueries) * SigningRate.upperRate (SourceSimulation.lengths level) := by
  refine (prEvent_mono _ _ _ ?_).trans
    (FreshReleasedLabel.source_bound secrets level checker (oracle enough alpha terminal)
      (key enough alpha terminal cells offsets)
      (preStrategy enough level alpha terminal cells offsets pub fits contexts builders pre beta outside)
      (indices enough level alpha terminal cells offsets pub fits contexts scheduleBound outside)
      (indices_injective enough level alpha terminal cells offsets pub fits contexts scheduleBound outside)
      (postStrategy enough level alpha terminal cells offsets pub fits contexts scheduleBound post beta outside)
      (preQueries + 4) postQueries
      (preStrategy_bound enough level alpha terminal cells offsets pub fits contexts builders pre beta outside preQueries preBound)
      (postStrategy_bound enough level alpha terminal cells offsets pub fits contexts scheduleBound post beta outside postQueries postBound)
      (fun observed => event (observed.1.1, observed.2.1, observed.2.2.1)))
  rintro answers ⟨good, accepted⟩
  rw [actual_eq enough secrets level alpha terminal cells offsets checker pub fits contexts builders pre
    scheduleBound post beta outside distinct answers good event]
  exact accepted


end PQSBImprove.Security.GeneratedFreshExecution
