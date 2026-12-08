/- Account for actual physical signing queries separately from the public
base adversary's budget. Every attempted candidate costs twenty typed hash
queries after the four component prereads. Early success can only reduce
that cost. Setup and checker completion are charged once when composed. -/
import PQSBImprove.Security.GeneratedSourcePrephase

namespace PQSBImprove.Security.PhysicalSourceBudget
open OracleComp OracleSpec Selection Sighash Sighash.CanonicalFields TypedHashChain ByteDoubleHash

variable {bound count : Nat} {Before After Payload : Type}
    (enough : 520 ≤ bound) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound) (contexts : Before → Context)
    (components : ∀ before, FullChallengeProgram.ComponentFits bound (contexts before))
    (pre : OracleComp (SharedBaseQueries.RawSpec bound) Before)
    (accept : Generator.SigningWordFibers.WordBlock → Option Payload)
    (nonces : Fin count → SourceByteBounds.Nonce)
    (post : SourceExecution.Prior bound Before → SourceExecution.Release count Payload →
      OracleComp (SharedBaseQueries.RawSpec bound) After)

theorem scan_bound (prior : SourceExecution.Prior bound Before) :
    IsTotalQueryBound (SourceExecution.scanClient enough pool first pub fits contexts accept nonces prior) (20 * count) := by
  simpa only [SourceExecution.scanClient, List.length_ofFn] using
    SourceScan.scan_bound accept
      (fun index => SourceScan.afterPreread enough pool first pub fits (contexts prior.1.1) prior.1.2 (nonces index))
      20 (fun _ => SourceScan.afterPreread_bound enough pool first pub fits _ _ _) (List.ofFn id)

theorem client_bound (preQueries postQueries : Nat) (preBound : IsTotalQueryBound pre preQueries)
    (postBound : ∀ prior release, IsTotalQueryBound (post prior release) postQueries) :
    IsTotalQueryBound (SourceExecution.client enough pool first pub fits contexts components pre accept nonces post)
      (preQueries + 4 + 20 * count + postQueries) := by
  unfold SourceExecution.client
  have enriched := SourceSigningPrephase.enrich_bound enough contexts components pre preQueries preBound
  rw [Nat.add_assoc]
  apply isTotalQueryBound_bind ((isTotalQueryBound_withQueryLog_iff _ _).mpr enriched)
  intro prior
  apply isTotalQueryBound_bind (scan_bound enough pool first pub fits contexts accept nonces prior)
  intro released
  exact isTotalQueryBound_bind (postBound prior released) (n₂ := 0) (fun _ => by trivial)

/-- Compiling terminal calls to the fixed table never increases SHA calls.
The displayed bound conservatively counts all original typed queries. -/
theorem compiled_bound (terminal : Input bound → Terminal) (preQueries postQueries : Nat)
    (preBound : IsTotalQueryBound pre preQueries)
    (postBound : ∀ prior release, IsTotalQueryBound (post prior release) postQueries) :
    IsTotalQueryBound (OracleScript.compile terminal
      (SourceExecution.client enough pool first pub fits contexts components pre accept nonces post))
      (preQueries + 4 + 20 * count + postQueries) :=
  OracleScript.compile_budget terminal _ _
    (client_bound enough pool first pub fits contexts components pre accept nonces post preQueries postQueries preBound postBound)

end PQSBImprove.Security.PhysicalSourceBudget
