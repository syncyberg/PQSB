/- An executable distinct-outpoint check removes selected-index ambiguity.
This is a separate transaction-wide precondition, not a consequence of Script
acceptance. Its connection to native consensus validation remains explicit. -/
import PQSBImprove.Transaction.OracleSoundness
import PQSBImprove.Sighash.AlternativeContexts

namespace PQSBImprove.Transaction.UniqueInputs
open Selection Sighash

def check (tx : Sighash.Transaction) : Bool :=
  decide ((tx.inputs.map (fun input => input.previous.bytes)).Nodup)

theorem check_iff (tx : Sighash.Transaction) :
    check tx = true ↔ ¬ ContextBinding.DuplicateInputs tx := by
  classical
  rw [check, decide_eq_true_eq]
  constructor
  · intro unique duplicate
    obtain ⟨left, right, different, same⟩ := duplicate
    have equal : (tx.inputs.map (fun input => input.previous.bytes))[left.val]'(by simp) =
        (tx.inputs.map (fun input => input.previous.bytes))[right.val]'(by simp) := by
      simpa only [List.getElem_map, Fin.getElem_fin] using congrArg Outpoint.bytes same
    exact different (Fin.ext (unique.getElem_inj_iff.mp equal))
  · intro unique
    rw [List.nodup_iff_injective_getElem]
    intro left right same
    apply Fin.ext
    by_contra different
    have boundLeft : left.val < tx.inputs.length := by simpa using left.isLt
    have boundRight : right.val < tx.inputs.length := by simpa using right.isLt
    have previous : tx.inputs[left.val].previous = tx.inputs[right.val].previous :=
      outpoint_bytes_injective (by simpa only [List.getElem_map] using same)
    exact unique ⟨⟨left.val, boundLeft⟩, ⟨right.val, boundRight⟩,
      (fun equal => different (congrArg (fun index : Fin tx.inputs.length => index.val) equal)),
      by simpa only [Fin.getElem_fin] using previous⟩

theorem no_selected_duplicate (context : Context) (checked : check context.tx = true) :
    ¬ AlternativeContexts.SelectedDuplicate context :=
  fun duplicate => (check_iff context.tx).mp checked duplicate.duplicateInputs

/-- Use the same decoded transaction and Prepared context as the local
spending checker; no independently supplied transaction is checked here. -/
def rawCheck (raw : Bytes) : Bool :=
  match decode raw with
  | none => false
  | some tx => check tx.toSighash

theorem prepared_check {raw : Bytes} {index : Nat} {coins : UtxoSet}
    (prepared : Prepared raw index coins) (checked : rawCheck raw = true) :
    check prepared.context.tx = true := by
  simpa only [rawCheck, prepared.decoded, Prepared.context, Resolved.context] using checked

theorem prepared_no_duplicate {raw : Bytes} {index : Nat} {coins : UtxoSet}
    (prepared : Prepared raw index coins) (checked : rawCheck raw = true) :
    ¬ AlternativeContexts.SelectedDuplicate prepared.context :=
  no_selected_duplicate _ (prepared_check prepared checked)

/-- This wrapper adds only distinct input outpoints. It is not called a
full consensus validator, and preserves the original local checker. -/
def verify (algorithms : OracleSoundness.Algorithms) (pool : Bytecode.CommitmentPool)
    (first : Nat) (pub raw : Bytes) (index : Nat) (coins : UtxoSet) : Bool :=
  rawCheck raw && OracleSoundness.verifyGenerated algorithms pool first pub raw index coins

theorem verify_iff (algorithms : OracleSoundness.Algorithms) (pool : Bytecode.CommitmentPool)
    (first : Nat) (pub raw : Bytes) (index : Nat) (coins : UtxoSet) :
    verify algorithms pool first pub raw index coins = true ↔
      rawCheck raw = true ∧
        OracleSoundness.verifyGenerated algorithms pool first pub raw index coins = true := by
  simp only [verify, Bool.and_eq_true]

end PQSBImprove.Transaction.UniqueInputs
