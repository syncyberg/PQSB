/- First-success simulation for a fixed fresh table of actual signing attempts.
The returned signed assignment and all nine original words are retained.
The result does not treat predictable prequeries, adaptive setup or the complete
rejected-query transcript as fresh independent draws. -/
import PQSBImprove.Generator.SigningSimulation

namespace PQSBImprove.Generator.SigningFirstSuccess
open KeyMaterial SigningWordFibers SigningSimulation
open OracleComp OracleSpec VCVio.Algorithms.FirstSuccess
open Security.FirstSuccess
open scoped ENNReal

abbrev Release := List UniqueSigning.Candidate × WordBlock

/-- Retain the actual accepted block along with the source's output vector. -/
def attempt (cells : Equiv.Perm Cell) (noise : Cell → Offset) (lengths : Fin 8 → Nat)
    (words : WordBlock) : Option Release :=
  (NonceSearch.checkedAttempt cells noise lengths words).map fun output => (output, words)

theorem attempt_picked (cells : Equiv.Perm Cell) (noise : Cell → Offset) (lengths : Fin 8 → Nat)
    (event : List UniqueSigning.Candidate → WordBlock → Prop) (words : WordBlock) :
    Picked (fun result => event result.1 result.2) (attempt cells noise lengths words) ↔
      Released cells noise lengths event words := by
  unfold attempt Released
  cases accepted : NonceSearch.checkedAttempt cells noise lengths words <;> simp [Picked]

@[simp] theorem attempt_success (cells : Equiv.Perm Cell) (noise : Cell → Offset)
    (lengths : Fin 8 → Nat) (words : WordBlock) :
    (attempt cells noise lengths words).isSome =
      (NonceSearch.checkedAttempt cells noise lengths words).isSome := by
  simp [attempt]

/-- The exact first-success event ratio for a fresh uniformly sampled table.
Exhaustion is not removed from the original experiment. -/
theorem table_conditional {Draw Result : Type} [Fintype Draw] [SampleableType Draw]
    (accept : Draw → Option Result) (event : Result → Prop)
    {count : Nat} (positive : 0 < count) :
    Pr{let table ← $ᵗ (Fin count → Draw)}[
        Picked event (indexed (m := Id) accept count table).output] /
      Pr{let table ← $ᵗ (Fin count → Draw)}[
        (indexed (m := Id) accept count table).output.isSome] =
      Pr{let draw ← $ᵗ Draw}[Picked event (accept draw)] /
        Pr{let draw ← $ᵗ Draw}[(accept draw).isSome] := by
  have pickedSome : Picked (fun _ : Result => True) = (fun result => result.isSome = true) := by
    funext result
    apply propext
    cases result <;> simp [Picked]
  have denominator := uniform_table_event accept count (fun _ => True)
  simp only [pickedSome] at denominator
  rw [uniform_table_event, denominator]
  have finiteWeight : weight (failure ($ᵗ Draw) accept) count ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp) (weight_le_count _ (prEvent_le_one _) count)
  exact ENNReal.mul_div_mul_left _ _ (ne_of_gt (weight_pos _ positive)) finiteWeight

/-- Every event of the full released source output after a bounded fixed-order
search is dominated by the assignment-first simulator with the proved factor. -/
theorem table_source_le (cells : Equiv.Perm Cell) (noise : Cell → Offset) (lengths : Fin 8 → Nat)
    (present : SigningSupport.choices.Nonempty)
    (valid : ∀ index, 30 ≤ lengths index) (bounded : ∀ index, lengths index ≤ 59)
    {count : Nat} (positive : 0 < count)
    (event : List UniqueSigning.Candidate → WordBlock → Prop) :
    Pr{let table ← $ᵗ (Fin count → WordBlock)}[
        Picked (fun result => event result.1 result.2)
          (indexed (m := Id) (attempt cells noise lengths) count table).output] /
      Pr{let table ← $ᵗ (Fin count → WordBlock)}[
        (indexed (m := Id) (attempt cells noise lengths) count table).output.isSome] ≤
      factor * Pr{let result ← simulate cells noise lengths present valid bounded}[
        event (List.ofFn result.1.val) result.2.val] := by
  rw [table_conditional _ _ positive]
  simp only [attempt_picked, attempt_success]
  exact conditional_source_le cells noise lengths present valid bounded _ event

/-- Specialization to actual fixed BIP143 nonce-family byte cells. This
is still the fresh top-level digest-table experiment; raw SHA prequeries and
hash-dependent family construction require a separate game reduction. -/
theorem nonce_source_le (cells : Equiv.Perm Cell) (noise : Cell → Offset) (lengths : Fin 8 → Nat)
    (present : SigningSupport.choices.Nonempty)
    (valid : ∀ index, 30 ≤ lengths index) (bounded : ∀ index, lengths index ≤ 59)
    (hash : Sighash.Hash256) (base : Sighash.Context) (pool : Bytecode.CommitmentPool)
    (first : Nat) (pub : Selection.Bytes) {count : Nat} (positive : 0 < count)
    (budget : count ≤ Sighash.NonceSchedule.count)
    (event : List UniqueSigning.Candidate → WordBlock → Prop) :
    Pr{let table ← $ᵗ (Security.TransactionBlocks.FullInput
        (Security.TransactionBlocks.nonceFamily hash base pool first pub) → Curve.DigestSampling.Word)}[
        Picked (fun result => event result.1 result.2)
          (indexed (m := Id) (attempt cells noise lengths) count
            (fun index coordinate => table
              (Security.OrderedTable.nonceInput hash base pool first pub budget (index, coordinate)))).output] /
      Pr{let table ← $ᵗ (Security.TransactionBlocks.FullInput
        (Security.TransactionBlocks.nonceFamily hash base pool first pub) → Curve.DigestSampling.Word)}[
        (indexed (m := Id) (attempt cells noise lengths) count
          (fun index coordinate => table
            (Security.OrderedTable.nonceInput hash base pool first pub budget (index, coordinate)))).output.isSome] ≤
      factor * Pr{let result ← simulate cells noise lengths present valid bounded}[
        event (List.ofFn result.1.val) result.2.val] := by
  have injective := Security.OrderedTable.nonceInput_injective hash base pool first pub budget
  have numerator := Security.OrderedTable.block_restriction_law
    (Value := Curve.DigestSampling.Word) _ injective
    (fun blocks : Fin count → WordBlock => Picked (fun result => event result.1 result.2)
      (indexed (m := Id) (attempt cells noise lengths) count blocks).output)
  have denominator := Security.OrderedTable.block_restriction_law
    (Value := Curve.DigestSampling.Word) _ injective
    (fun blocks : Fin count → WordBlock =>
      (indexed (m := Id) (attempt cells noise lengths) count blocks).output.isSome = true)
  rw [numerator, denominator]
  exact table_source_le cells noise lengths present valid bounded positive event

end PQSBImprove.Generator.SigningFirstSuccess
