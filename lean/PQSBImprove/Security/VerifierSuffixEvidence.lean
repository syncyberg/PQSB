/- Preserve the exact locality of the differing-script collision branch.
Both collision receipts belong to the actual completed verifier suffix,
after the caller returns its raw transaction. Earlier discarded signing
queries need not be collision-free to eliminate this particular branch. -/
import PQSBImprove.Security.IdleCheckedAcceptance

namespace PQSBImprove.Security.VerifierSuffixEvidence
open OracleComp OracleSpec Selection Segwit Transaction
open TypedHashChain ByteOracleDomains ByteDoubleHash LazyDoubleHash
open Introspection.Malleable WitnessBaseReduction

variable {bound : Nat} {Value : Type}

/-- Actual raw verification derives the trace or two colliding receipts
in its own suffix. There is no assumed trace or collision extraction. -/
theorem evidence (large : 4000000 ≤ bound) (tables : FullTables bound)
    (references : Fin 113 → ReferenceOpening) (pool : Bytecode.CommitmentPool)
    (poolEq : pool = referencePool (OraclePrimitives.algorithms tables).scriptHash references)
    {first : Nat} (supported : first ∈ [55, 56, 57, 58]) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (coins : UtxoSet) (candidate : Value → RawAcceptedPrefix.Candidate)
    (client : OracleComp (byteSpec bound) Value)
    (accepted : (evalWithAnswerFn (QueryImpl.ofFn tables.1)
      (RawAcceptedPrefix.complete large tables.2 pool first pub pubFits coins candidate client)).2.1 = true) :
    let value := evalWithAnswerFn (QueryImpl.ofFn tables.1) client
    RawCollisionBound.Collision (tableQueryLog
      (RawCheckedMetadata.complete large tables.2 pool first pub pubFits (candidate value).raw (candidate value).index coins) tables.1) ∨
    Nonempty (RawAcceptedPrefix.Evidence tables references first pub coins candidate
      (evalWithAnswerFn (QueryImpl.ofFn tables.1)
        (RawAcceptedPrefix.complete large tables.2 pool first pub pubFits coins candidate client))) := by
  let value := evalWithAnswerFn (QueryImpl.ofFn tables.1) client
  have returned : evalWithAnswerFn (QueryImpl.ofFn tables.1)
      (RawAcceptedPrefix.complete large tables.2 pool first pub pubFits coins candidate client) =
      ⟨value, evalWithAnswerFn (QueryImpl.ofFn tables.1)
        (RawCheckedMetadata.complete large tables.2
          (referencePool (OraclePrimitives.algorithms tables).scriptHash references) first pub pubFits
          (candidate value).raw (candidate value).index coins)⟩ := by
    rw [RawAcceptedPrefix.complete_eval, RawAcceptedPrefix.program_eval, RawCheckedMetadata.complete_eval, poolEq]
  have rawAccepted : (evalWithAnswerFn (QueryImpl.ofFn tables.1)
      (RawCheckedMetadata.complete large tables.2 (referencePool (OraclePrimitives.algorithms tables).scriptHash references)
        first pub pubFits (candidate value).raw (candidate value).index coins)).1 = true := by
    rwa [returned] at accepted
  rcases RawCheckedMetadata.complete_classify large tables references supported pub pubFits
    (candidate value).raw (candidate value).index coins rawAccepted with collision | reported
  · exact Or.inl (by simpa only [poolEq] using collision)
  · obtain ⟨report, trace, present, found, locking, wire, empty, count, bounded, valid, interpreted⟩ := reported
    right
    refine ⟨⟨value, report, ?_, found, locking, wire, empty, count, bounded, trace, valid, interpreted⟩⟩
    rw [returned]
    apply congrArg (Sigma.mk value)
    exact Prod.ext rawAccepted present

end PQSBImprove.Security.VerifierSuffixEvidence
