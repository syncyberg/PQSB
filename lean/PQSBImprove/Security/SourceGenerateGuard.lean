/- Both constructor checks in fixed TagLock.generate have the same abort
event as the original generated setup guard. The preliminary plain Lock
does not add a second collision loss. The event is evaluated on the full
original setup law, before any successful-key conditioning or retries.
This does not identify the ideal sampler with operating-system randomness. -/
import PQSBImprove.Generator.SourceBaseSetup
import PQSBImprove.Security.SourceSetupGuard

namespace PQSBImprove.Security.SourceGenerateGuard
open Selection Segwit Generator KeyMaterial ByteDoubleHash TypedHashChain
open OracleComp OracleSpec
open scoped ENNReal

variable {bound : Nat} (enough : 520 ≤ bound)
    {first : Nat} (supported : first ∈ [55, 56, 57, 58]) (pub : Bytes) (small : pub.length ≤ 75)

def checked (state : GeneratedSetupCharge.State bound) : Except SourceSetupCheck.Failure Unit :=
  SourceBaseSetup.generateChecks state.1.cells state.1.noise
    (GeneratedSourceExecution.pool enough state.2.1 state.2.2 state.1.cells state.1.noise) first pub

include supported small

theorem checked_eq (state : GeneratedSetupCharge.State bound) :
    checked (first := first) enough pub state =
      SourceSetupCheck.check (SourceSetupCheck.scalars state.1.cells state.1.noise)
        (Bytecode.poolBytes (GeneratedSourceExecution.pool enough state.2.1 state.2.2 state.1.cells state.1.noise))
        (fullBytes (GeneratedSourceExecution.pool enough state.2.1 state.2.2 state.1.cells state.1.noise) first pub) :=
  SourceBaseSetup.generateChecks_eq_final _ _ _ supported pub small

theorem accepted_iff (state : GeneratedSetupCharge.State bound) :
    checked (first := first) enough pub state = .ok () ↔ GeneratedSetupCharge.Good enough state := by
  rw [checked_eq enough supported pub small state,
    SourceSetupCheck.check_generated _ _ _ supported pub small]
  unfold GeneratedSetupCharge.Good
  split <;> simp_all

theorem failed_iff (state : GeneratedSetupCharge.State bound) :
    checked (first := first) enough pub state = .error .duplicateCommitments ↔ ¬ GeneratedSetupCharge.Good enough state := by
  rw [checked_eq enough supported pub small state]
  exact SourceSetupGuard.failed_iff enough supported pub small state

theorem abort_le (setups : ProbComp GuardedSigning.Setup) :
    Pr{let state ← GeneratedSetupCharge.experiment (bound := bound) setups}[
      checked (first := first) enough pub state = .error .duplicateCommitments] ≤ GeneratedChain.collisionBound := by
  simp_rw [failed_iff enough supported pub small]
  exact GeneratedSetupCharge.failure enough setups

end PQSBImprove.Security.SourceGenerateGuard
