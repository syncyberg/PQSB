/- Bind an equal released canonical label to the exact BIP143 context.
Both contexts' component hashes must be covered by the same actual raw
history. A raw SHA collision or duplicate input is explicit; equality of
opaque hash fields alone is never called transaction-byte equality. -/
import PQSBImprove.Security.RetainedAcceptance

namespace PQSBImprove.Security.ReleasedContextBinding
open OracleComp OracleSpec Selection Segwit Sighash CanonicalFields Transaction
open TypedHashChain ByteOracleDomains ByteDoubleHash CausalByteHistory

variable {bound : Nat}

/-- Equal canonical labels recover the exact signed BIP143 transaction,
selected input and amount on a collision-free observed history. This does
not recover scriptSig/witness bytes or authenticate the supplied UTXO set. -/
theorem context_eq (enough : 32 ≤ bound) (raw : QueryLog (byteSpec bound))
    (algorithms : OracleSoundness.Algorithms) (left right : Context)
    (consistent : ObservedContexts.Consistent algorithms.hash256 (ObservedCompletion.history enough raw))
    (leftCovered : ObservedContexts.CoversAll (ObservedCompletion.history enough raw) left)
    (rightCovered : ObservedContexts.CoversAll (ObservedCompletion.history enough raw) right)
    (leftValid : left.tx.Serializable) (rightValid : right.tx.Serializable)
    (distinct : UniqueInputs.check left.tx = true)
    (noCollision : ¬ ObservedCompletion.RawCollision raw)
    (same : ofContext algorithms.hash256 left = ofContext algorithms.hash256 right) :
    left = right := by
  rcases AlternativeContexts.context_eq_or_bad same leftValid rightValid with equal | collision | duplicate
  · exact equal
  · exact False.elim (noCollision (ObservedCompletion.history_collision enough raw
      (ObservedContexts.component_collision consistent leftCovered rightCovered collision)))
  · exact False.elim (UniqueInputs.no_selected_duplicate left distinct duplicate)

/-- All hash consistency is obtained from the actual raw receipts and the
same reconstructed source; no independent semantic hash interface is assumed. -/
theorem recorded_context_eq (enough : 32 ≤ bound) (tables : FullTables bound)
    (raw : QueryLog (byteSpec bound)) (recorded : ∀ entry ∈ raw, tables.1 entry.1 = entry.2)
    (left right : Context)
    (leftCovered : ObservedContexts.CoversAll (ObservedCompletion.history enough raw) left)
    (rightCovered : ObservedContexts.CoversAll (ObservedCompletion.history enough raw) right)
    (leftValid : left.tx.Serializable) (rightValid : right.tx.Serializable)
    (distinct : UniqueInputs.check left.tx = true)
    (noCollision : ¬ ObservedCompletion.RawCollision raw)
    (same : ofContext (OraclePrimitives.algorithms tables).hash256 left =
      ofContext (OraclePrimitives.algorithms tables).hash256 right) : left = right := by
  have sameSource (input : Input bound) : tables.1 input = (OraclePrimitives.algorithms tables).sha256 (bytes input) := by
    rw [GeneratedRecovered.algorithms_eq]
    exact CompletionExecution.algorithms_source _ _ input
  exact context_eq enough raw (OraclePrimitives.algorithms tables) left right
    (RetainedAcceptance.history_consistent enough raw tables.1 (OraclePrimitives.algorithms tables) sameSource recorded)
    leftCovered rightCovered leftValid rightValid distinct noCollision same

/-- The accepted transaction's coverage and serializability come from its
literal verifier metadata. Only the actual released context's receipts
remain to be supplied by the signing execution. -/
theorem accepted_context_eq {Value : Type} (enough : 32 ≤ bound) (tables : FullTables bound)
    (references : Fin 113 → ReferenceOpening) (first : Nat) (pub : Bytes) (coins : UtxoSet)
    (candidate : Value → RawAcceptedPrefix.Candidate) (result : RawAcceptedPrefix.Result bound candidate coins)
    (post raw : QueryLog (byteSpec bound))
    (evidence : RestoredAcceptedSpend.Evidence enough tables references first pub coins candidate result post)
    (included : post ⊆ raw) (recorded : ∀ entry ∈ raw, tables.1 entry.1 = entry.2)
    (released : Context)
    (covered : ObservedContexts.CoversAll (ObservedCompletion.history enough raw) released)
    (valid : released.tx.Serializable)
    (distinct : UniqueInputs.check evidence.checked.reported.prepared.context.tx = true)
    (noCollision : ¬ ObservedCompletion.RawCollision raw)
    (same : ofContext (OraclePrimitives.algorithms tables).hash256 evidence.checked.reported.prepared.context =
      ofContext (OraclePrimitives.algorithms tables).hash256 released) :
    evidence.checked.reported.prepared.context = released := by
  exact recorded_context_eq enough tables raw recorded evidence.checked.reported.prepared.context released
    (RetainedAcceptance.evidence_completed enough tables references first pub coins candidate result post raw evidence included).all
    covered (evidence.checked.reported.prepared.tx.toSighash_serializable evidence.checked.reported.prepared.wellFormed)
    valid distinct noCollision same

end PQSBImprove.Security.ReleasedContextBinding
