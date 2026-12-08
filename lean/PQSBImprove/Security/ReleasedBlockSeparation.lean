/- Different spend contexts cannot share a released ALL block unless
actual component receipts expose a collision. This is separation from the
released block, not freshness from every adversarial query. -/
import PQSBImprove.Security.ObservedCompletion
import PQSBImprove.Security.CanonicalBlocks
import PQSBImprove.Transaction.UniqueInputs

namespace PQSBImprove.Security.ReleasedBlockSeparation
open Selection Segwit Sighash CanonicalFields OracleComp OracleSpec
open TypedHashChain ByteDoubleHash ObservedContexts Transaction

section Raw
variable {bound : Nat} (enough : 32 ≤ bound) (raw : QueryLog (byteSpec bound))
    (hash : Hash256) (forged released : Context)
    (consistent : Consistent hash (ObservedCompletion.history enough raw))
    (forgedCovered : CoversAll (ObservedCompletion.history enough raw) forged)
    (releasedCovered : CoversAll (ObservedCompletion.history enough raw) released)
    (forgedValid : forged.tx.Serializable) (releasedValid : released.tx.Serializable)
    (unique : UniqueInputs.check forged.tx = true) (different : forged ≠ released)

include consistent forgedCovered releasedCovered forgedValid releasedValid unique different

/-- Both component input families occur in the same raw log. The semantic
forgery condition compares transaction, selected input and amount contexts;
changing only a witness is not declared a different signed message. -/
theorem raw_fields_or_collision :
    ofContext hash forged ≠ ofContext hash released ∨ ObservedCompletion.RawCollision raw := by
  classical
  by_cases same : ofContext hash forged = ofContext hash released
  · rcases AlternativeContexts.context_eq_or_bad same forgedValid releasedValid with equal | collision | duplicate
    · exact (different equal).elim
    · exact Or.inr (ObservedCompletion.history_collision enough raw
        (component_collision consistent forgedCovered releasedCovered collision))
    · exact (UniqueInputs.no_selected_duplicate forged unique duplicate).elim
  · exact Or.inl same

/-- All nine coordinates are disjoint off the actual recorded collision
branch; no global hash injectivity or independent component table is used. -/
theorem raw_blocks_or_collision (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) :
    (∀ i j, canonicalGatePreimages hash forged pool first pub i ≠
      canonicalGatePreimages hash released pool first pub j) ∨ ObservedCompletion.RawCollision raw := by
  rcases raw_fields_or_collision enough raw hash forged released consistent forgedCovered releasedCovered
    forgedValid releasedValid unique different with distinct | collision
  · exact Or.inl (blocks_disjoint distinct)
  · exact Or.inr collision

theorem raw_inputs_disjoint (safe : ¬ ObservedCompletion.RawCollision raw)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound) (i j : Fin 9) :
    CanonicalBlocks.input bound pool first pub fits (ofContext hash forged, i) ≠
      CanonicalBlocks.input bound pool first pub fits (ofContext hash released, j) := by
  obtain distinct | collision := raw_blocks_or_collision enough raw hash forged released consistent
    forgedCovered releasedCovered forgedValid releasedValid unique different pool first pub
  · intro same
    exact distinct i j (congrArg (fun input : Outside32 bound => bytes input.val) same)
  · exact (safe collision).elim

/-- The one released-block update leaves the forged word vector unchanged.
This does not assert that the release is independent of other block words. -/
theorem released_update {Value : Type} [DecidableEq Fields]
    (safe : ¬ ObservedCompletion.RawCollision raw) (table : Fields → Value) (replacement : Value) :
    Function.update table (ofContext hash released) replacement (ofContext hash forged) =
      table (ofContext hash forged) := by
  obtain distinct | collision := raw_fields_or_collision enough raw hash forged released consistent
    forgedCovered releasedCovered forgedValid releasedValid unique different
  · exact Function.update_of_ne distinct replacement table
  · exact (safe collision).elim
end Raw

/-- Serializability and uniqueness concern the original decoded spending
transactions, with their UTXO-associated amounts and selected inputs. -/
theorem prepared_fields_or_collision {bound : Nat} (enough : 32 ≤ bound)
    (raw : QueryLog (byteSpec bound)) (hash : Hash256)
    {forgedBytes releasedBytes : Bytes} {forgedIndex releasedIndex : Nat} {forgedCoins releasedCoins : UtxoSet}
    (forged : Prepared forgedBytes forgedIndex forgedCoins)
    (released : Prepared releasedBytes releasedIndex releasedCoins)
    (consistent : Consistent hash (ObservedCompletion.history enough raw))
    (forgedCovered : CoversAll (ObservedCompletion.history enough raw) forged.context)
    (releasedCovered : CoversAll (ObservedCompletion.history enough raw) released.context)
    (unique : UniqueInputs.rawCheck forgedBytes = true) (different : forged.context ≠ released.context) :
    ofContext hash forged.context ≠ ofContext hash released.context ∨ ObservedCompletion.RawCollision raw :=
  raw_fields_or_collision enough raw hash forged.context released.context consistent forgedCovered releasedCovered
    (forged.tx.toSighash_serializable forged.wellFormed)
    (released.tx.toSighash_serializable released.wellFormed)
    (UniqueInputs.prepared_check forged unique) different

end PQSBImprove.Security.ReleasedBlockSeparation
