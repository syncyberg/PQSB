/- The idle verifier/completion may be placed inside the post phase or
after the complete physical idle caller. These are identical oracle
programs after retaining the same original prior/value and dependent report.
The public idle base tree is exactly that physical completed program followed
by its ordinary decoder; no queries are erased in these equalities. -/
import PQSBImprove.Security.CheckedIdleTrees

namespace PQSBImprove.Security.IdlePostCompletion
open OracleComp OracleSpec Selection Segwit Transaction Sighash CanonicalFields
open TypedHashChain ByteOracleDomains ByteDoubleHash Generator SigningWordFibers
open WitnessBaseReduction

variable {bound count : Nat} {Before Value : Type}
    (large : 4000000 ≤ bound) (terminal : Input bound → Terminal)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (fits : blockBound pool first pub ≤ bound) (contexts : Before → Context)
    (components : ∀ before, FullChallengeProgram.ComponentFits bound (contexts before))
    (pre : OracleComp (SharedBaseQueries.RawSpec bound) Before)
    (nonces : Fin count → SourceByteBounds.Nonce)
    (post : SourceExecution.Prior bound Before → SourceExecution.Release count GeneralPayload.Payload →
      OracleComp (SharedBaseQueries.RawSpec bound) Value)
    (coins : UtxoSet) (raw : Value → Bytes) (index : Value → Nat)

abbrev Prior (bound : Nat) (Before : Type) := SourceExecution.Prior bound Before

def pack (value : Prior bound Before × SourcePostCompletion.Checked bound Value raw index coins) :
    SourcePostCompletion.Checked bound (Prior bound Before × Value)
      (fun value => raw value.2) (fun value => index value.2) coins :=
  ⟨(value.1, value.2.1), value.2.2⟩

/-- The final original candidate is checked once in either placement. -/
theorem checked_physical :
    SourcePostCompletion.checked large terminal pool first pub pubFits coins
      (fun value : Prior bound Before × Value => raw value.2) (fun value => index value.2)
      (IdlePhysicalExecution.physical (by omega) pool first pub fits contexts components pre nonces post) =
    pack coins raw index <$>
      IdlePhysicalExecution.physical (by omega) pool first pub fits contexts components pre nonces
        (fun prior release => SourcePostCompletion.checked large terminal pool first pub pubFits coins raw index (post prior release)) := by
  simp only [IdlePhysicalExecution.physical, SourcePostCompletion.checked,
    bind_assoc, pure_bind, map_bind, map_pure, pack]

/-- The actual instrumented base program includes the complete physical
source caller, the same checked suffix, and the ordinary raw decoder. -/
theorem decoded_physical :
    PublicOfferedWitness.idle (CompletedWitnessBase.output large terminal pool first pub pubFits coins
      (fun value : Prior bound Before × Value => raw value.2) (fun value => index value.2)
      (IdlePhysicalExecution.physical (by omega) pool first pub fits contexts components pre nonces post)) =
    IdleBaseProgram.instrumented (by omega) pool first pub fits contexts components pre nonces
      (fun prior => post prior none)
      (fun _ => RawWitnessAdapter.output pool coins (fun value => ⟨raw value, index value⟩))
      (fun _ => CheckedIdleTrees.suffix large first pub pubFits coins raw index terminal pool) := by
  simp only [PublicOfferedWitness.idle, CompletedWitnessBase.output, SourcePostCompletion.checked,
    IdlePhysicalExecution.physical, IdleBaseProgram.instrumented, CheckedIdleTrees.suffix,
    bind_assoc, map_bind, map_pure, pure_bind]
  rfl

end PQSBImprove.Security.IdlePostCompletion
