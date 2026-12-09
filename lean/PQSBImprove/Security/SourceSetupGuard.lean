/- The literal final tagged-constructor check is exactly the existing
generated setup guard. The same unconditioned ideal setup charge therefore
bounds its duplicate-commitment abort, without retrying or renormalizing
successful keys. This is not a production random-source refinement. -/
import PQSBImprove.Generator.SourceSetupCheck
import PQSBImprove.Security.GeneratedSetupCharge

namespace PQSBImprove.Security.SourceSetupGuard
open Selection Segwit Generator KeyMaterial ByteDoubleHash TypedHashChain ByteOracleDomains
open OracleComp OracleSpec
open scoped ENNReal

variable {bound : Nat} (enough : 520 ≤ bound)
    (alpha : Outside32 bound → Middle) (terminal : Input bound → Terminal)
    (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    {first : Nat} (supported : first ∈ [55, 56, 57, 58]) (pub : Bytes) (small : pub.length ≤ 75)

local notation "pool" => GeneratedSourceExecution.pool enough alpha terminal cells offsets

noncomputable local instance (oracle : UpstreamTable) (key : ConstructionRequests.Key) :
    Decidable (GuardedSigning.Guard oracle key) := Classical.propDecidable _

include supported small

/-- Every actual scalar, gap and parsed-opcount check has been discharged;
the sole surviving source abort is exactly failure of the generated guard. -/
theorem check_eq :
    SourceSetupCheck.check (SourceSetupCheck.scalars cells offsets) (Bytecode.poolBytes pool)
      (fullBytes pool first pub) =
    if GuardedSigning.Guard (GeneratedSourceExecution.oracle enough alpha terminal)
      (GeneratedSourceExecution.key enough alpha terminal cells offsets) then .ok ()
    else .error .duplicateCommitments := by
  classical
  rw [SourceSetupCheck.check_generated cells offsets pool supported pub small]
  simp only [GeneratedSourceExecution.guard_iff]

theorem accepted_iff :
    SourceSetupCheck.check (SourceSetupCheck.scalars cells offsets) (Bytecode.poolBytes pool)
      (fullBytes pool first pub) = .ok () ↔
    GuardedSigning.Guard (GeneratedSourceExecution.oracle enough alpha terminal)
      (GeneratedSourceExecution.key enough alpha terminal cells offsets) := by
  rw [check_eq enough alpha terminal cells offsets supported pub small]
  split <;> simp_all

/-- The event is an abort of the actual constructor on the original
sample, not a property asserted after conditioning on key generation. -/
theorem failed_iff (state : GeneratedSetupCharge.State bound) :
    SourceSetupCheck.check (SourceSetupCheck.scalars state.1.cells state.1.noise)
      (Bytecode.poolBytes (GeneratedSourceExecution.pool enough state.2.1 state.2.2 state.1.cells state.1.noise))
      (fullBytes (GeneratedSourceExecution.pool enough state.2.1 state.2.2 state.1.cells state.1.noise) first pub) =
        .error .duplicateCommitments ↔ ¬ GeneratedSetupCharge.Good enough state := by
  rw [SourceSetupCheck.check_generated _ _ _ supported pub small]
  unfold GeneratedSetupCharge.Good
  split <;> simp_all

theorem abort_le (setups : ProbComp GuardedSigning.Setup) :
    Pr{let state ← GeneratedSetupCharge.experiment (bound := bound) setups}[
      SourceSetupCheck.check (SourceSetupCheck.scalars state.1.cells state.1.noise)
        (Bytecode.poolBytes (GeneratedSourceExecution.pool enough state.2.1 state.2.2 state.1.cells state.1.noise))
        (fullBytes (GeneratedSourceExecution.pool enough state.2.1 state.2.2 state.1.cells state.1.noise) first pub) =
          .error .duplicateCommitments] ≤ GeneratedChain.collisionBound := by
  simp_rw [failed_iff enough supported pub small]
  exact GeneratedSetupCharge.failure enough setups

end PQSBImprove.Security.SourceSetupGuard
