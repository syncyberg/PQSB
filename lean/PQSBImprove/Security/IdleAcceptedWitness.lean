/- An accepted spend in the explicit no-release branch yields an original
base forgery. The answered transcript is empty, so its malleability set is
empty. No zero exhaustion probability is assumed. -/
import PQSBImprove.Security.PublicOfferedWitness
import PQSBImprove.Security.RawWitnessAdapter

namespace PQSBImprove.Security.IdleAcceptedWitness
open OracleComp OracleSpec Selection Segwit Transaction
open TypedHashChain ByteOracleDomains Introspection.Malleable WitnessBaseReduction

variable {bound : Nat} {Value : Type}

theorem permissive_verified (algorithms : OracleSoundness.Algorithms) (pool : Bytecode.CommitmentPool)
    (unique : Function.Injective pool) (context : Sighash.Context) (first : Nat) (pub : Bytes)
    (witness : Stack) (bounded : WitnessPayloadDecoder.Bounded witness) (trace : WitnessTrace)
    (valid : trace.Valid (algorithms.environment context) pool first pub witness)
    (secrets : ProbComp (Fin 113 → Item)) :
    let decoded := WitnessPayloadDecoder.decode algorithms pool witness
    (PatchedWitnessDecoder.base secrets).verify (liftTable (OracleDisclosure.tables algorithms))
      (fun index => embedTerminal (pool index)) decoded.selections decoded.values = true := by
  have verified := WitnessPayloadDecoder.verified algorithms pool unique context first pub witness bounded trace valid secrets
  rw [OracleDisclosure.scheme, HashChain.verify_iff] at verified
  rw [PatchedWitnessDecoder.base, HashChain.verify_iff]
  exact ⟨rfl, verified.2⟩

theorem accepted (enough : 520 ≤ bound) (secrets : ProbComp (Fin 113 → Item))
    (tables : FullTables bound) (key : ByteChainSecurity.Key) (client : Program bound)
    (output : Output) (produced : evalWithAnswerFn (QueryImpl.ofFn (liftFull tables)) client = output)
    (publicKey : key.2 = fun index => embedTerminal (output.pool index))
    (unique : Function.Injective output.pool) (context : Sighash.Context) (first : Nat) (pub : Bytes)
    (bounded : WitnessPayloadDecoder.Bounded output.witness) (trace : WitnessTrace)
    (valid : trace.Valid ((OraclePrimitives.algorithms tables).environment context) output.pool first pub output.witness) :
    wins (fullScheme bound enough (PatchedWitnessDecoder.base secrets)) (liftFull tables) key
      (PublicOfferedWitness.finish (PublicOfferedWitness.idle client)) := by
  apply (winsFrom_empty _ _ _ _).mp
  rw [PublicOfferedWitness.finish_wins, PublicOfferedWitness.idle_eval enough, produced]
  constructor
  · rw [PublicOfferedWitness.full_verify]
    change (PatchedWitnessDecoder.base secrets).verify _ key.2 _ _ = true
    rw [publicKey]
    exact permissive_verified _ output.pool unique context first pub output.witness bounded trace valid secrets
  · rw [Scheme.mall_empty]
    exact Set.notMem_empty _

/-- Completed acceptance fixes the witness returned by the pure byte
adapter. Checker calls are proof instrumentation, not public post work. -/
theorem completed (large : 4000000 ≤ bound) (secrets : ProbComp (Fin 113 → Item))
    (tables : FullTables bound) (key : ByteChainSecurity.Key)
    (references : Fin 113 → ReferenceOpening) (pool : Bytecode.CommitmentPool)
    (poolEq : pool = referencePool (OraclePrimitives.algorithms tables).scriptHash references)
    (first : Nat) (pub : Bytes) (pubFits : pub.length ≤ 75) (coins : UtxoSet)
    (candidate : Value → RawAcceptedPrefix.Candidate)
    (client : OracleComp (SharedBaseQueries.RawSpec bound) Value)
    (publicKey : key.2 = fun index => embedTerminal (pool index)) (unique : Function.Injective pool)
    (proof : RawAcceptedPrefix.Evidence tables references first pub coins candidate
      (evalWithAnswerFn (QueryImpl.ofFn tables.1)
        (RawAcceptedPrefix.complete large tables.2 pool first pub pubFits coins candidate
          (OracleScript.compile tables.2 client)))) :
    wins (fullScheme bound (by omega) (PatchedWitnessDecoder.base secrets)) (liftFull tables) key
      (PublicOfferedWitness.finish (PublicOfferedWitness.idle (RawWitnessAdapter.program pool coins candidate client))) := by
  apply accepted (by omega) secrets tables key (RawWitnessAdapter.program pool coins candidate client)
    ⟨pool, proof.reported.witness⟩
    (RawWitnessAdapter.completed_output large tables references pool first pub pubFits coins candidate client proof)
    publicKey unique proof.reported.prepared.context first pub
    (WitnessPayloadDecoder.bounded_of_items _ proof.bounded) proof.trace
  simpa only [poolEq] using proof.valid

end PQSBImprove.Security.IdleAcceptedWitness
