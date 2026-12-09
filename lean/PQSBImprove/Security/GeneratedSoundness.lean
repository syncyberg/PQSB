/- Numerical classical soundness for the original fixed generated PQSB
experiment. The event concerns actual returned transaction bytes accepted
by the reference verifier and fresh relative to the one released context.
All semantic event reductions and probability charges are discharged.

The experiment uses independent ideal SHA/RIPEMD tables and the explicit
ideal separated-cell setup. It does not identify concrete hashes with those
tables, prove Core/Python runtime equivalence, authenticate the supplied
UTXO snapshot, or assert quantum-query security. -/
import PQSBImprove.Security.GeneratedOfferedBound
import PQSBImprove.Security.GeneratedSoundnessCharge
import PQSBImprove.Security.CanonicalDomainBound

noncomputable section
namespace PQSBImprove.Security.GeneratedSoundness
open OracleComp OracleSpec Selection Segwit Transaction Sighash CanonicalFields
open TypedHashChain ByteDoubleHash Generator
open scoped ENNReal

variable {bound count : Nat} {Before After : Type}
    (large : 4000000 ≤ bound) (level : SourceSimulation.Level) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (contexts : Before → Context) (builders : ∀ before, GeneratedSourceExecution.Builder (contexts before))
    (publicPre : Bytecode.CommitmentPool → OracleComp (SharedBaseQueries.RawSpec bound) Before)
    (scheduleBound : count ≤ NonceSchedule.count)
    (publicPost : Bytecode.CommitmentPool → SourceExecution.Prior bound Before →
      SourceExecution.Release count GeneralPayload.Payload → OracleComp (SharedBaseQueries.RawSpec bound) After)
    (coins : UtxoSet) (raw : After → Bytes) (index : After → Nat)

local notation "fits" => CanonicalDomainBound.fits large (55 + level.val) pub pubFits
local notation "nonces" => DeterministicSchedule.productionSchedule scheduleBound

/-- Complete numerical bound for the literal original ideal-table
experiment, with no residual event mass or semantic soundness premise.
Canonical-domain fit is derived, and no puzzle-checker interface appears
in the statement. The left event still uses the actual reference checker.
The scope is one finite production-prefix signing session. -/
theorem original_bound (permutations : ProbComp (Equiv.Perm KeyMaterial.Cell))
    (preQueries postQueries : Nat)
    (preBound : ∀ pool, IsTotalQueryBound (publicPre pool) preQueries)
    (postBound : ∀ pool prior released, IsTotalQueryBound (publicPost pool prior released) postQueries) :
    Pr{let result ← GeneratedPhysicalNovelty.original large level pub fits contexts
        (GeneratedSourceExecution.components (by omega) contexts builders) publicPre nonces publicPost coins raw index
        (GeneratedIdealSetup.sample permutations)}[
      result.2 = true ∧ GeneratedPhysicalNovelty.Fresh contexts nonces coins raw index result.1] ≤
      GeneratedSoundnessCharge.total bound count level preQueries postQueries := by
  have original := GeneratedResidualBound.original_bound large level pub pubFits fits contexts builders publicPre scheduleBound publicPost
    coins raw index (fun _ _ _ => true) permutations preQueries postQueries preBound postBound
  have base := GeneratedOfferedBound.base_bound large level pub pubFits fits contexts builders publicPre scheduleBound publicPost
    coins raw index (fun _ _ _ => true) permutations preQueries postQueries preBound postBound
  have offered := mul_le_mul_of_nonneg_left (add_le_add base (le_refl (OfferedRetainedAverage.charge bound level count (113 + preQueries) postQueries)))
    (show 0 ≤ SigningSimulation.factor from zero_le)
  have combined := original.trans
    (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add offered le_rfl) le_rfl) le_rfl) le_rfl) le_rfl)
  simpa only [GeneratedSoundnessCharge.total, GeneratedSoundnessCharge.exposure,
    GeneratedSoundnessCharge.preWork, GeneratedSoundnessCharge.postWork, GeneratedSoundnessCharge.rawQueries] using combined

end PQSBImprove.Security.GeneratedSoundness
