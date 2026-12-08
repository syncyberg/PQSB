/- Compose generated reference-key sampling with the faithful heterogeneous
honest-chain experiment. These are ideal-table setup/collision bounds, not
concrete hash resistance or the complete adversarial unforgeability game. -/
import PQSBImprove.Security.KeySampling
import PQSBImprove.Security.HeterogeneousBounds

namespace PQSBImprove.Security.GeneratedChain
open Selection Generator OracleComp Introspection.Malleable
open TypedHashChain KeySampling HeterogeneousBounds
open scoped ENNReal

noncomputable def collisionBound : ℝ≥0∞ :=
  (Nat.choose 113 2 : ℝ≥0∞) * ((2 ^ 256 : ℝ≥0∞)⁻¹ + (2 ^ 160 : ℝ≥0∞)⁻¹)

theorem reference_items_injective (cells : Equiv.Perm KeyMaterial.Cell)
    (offsets : KeyMaterial.Cell → KeyMaterial.Offset) :
    Function.Injective (fun index => referenceItem (ReferenceKeys.references cells offsets index)) := by
  intro left right same
  exact ReferenceKeys.references_bytes_injective cells offsets (congrArg bytes same)

/-- Generated secrets are always distinct, so their ideal honest-chain bound
has only the two output-width collision terms and no secret birthday term. -/
theorem generated_chain_collision (permutations : ProbComp (Equiv.Perm KeyMaterial.Cell)) :
    Pr{let secrets ← idealSecrets permutations; let tables ← idealTables}[
      ¬ HashChain.ChainDistinct (liftTable tables) secrets] ≤ collisionBound := by
  have bound := sampled_chain_collision (idealSecrets permutations)
  rw [idealSecrets_duplicate_zero, zero_add] at bound
  have included := prEvent_mono
    (do let secrets ← idealSecrets permutations; let tables ← idealTables; pure (secrets, tables))
    (fun pair => ¬ HashChain.ChainDistinct (liftTable pair.2) pair.1)
    (fun pair => ¬ Function.Injective pair.1 ∨
      ¬ HashChain.ChainDistinct (liftTable pair.2) pair.1)
    (fun _ failed => Or.inr failed)
  calc _ ≤ Pr{let secrets ← idealSecrets permutations; let tables ← idealTables}[
      ¬ Function.Injective secrets ∨ ¬ HashChain.ChainDistinct (liftTable tables) secrets] := by
        simpa only [prEvent_norm] using included
    _ ≤ collisionBound := bound

theorem commit_injective_of_chainDistinct (tables : Tables) (secrets : Fin 113 → Item)
    (distinct : HashChain.ChainDistinct (liftTable tables) secrets) :
    Function.Injective (HashChain.commit (liftTable tables) secrets) := by
  intro left right same
  exact ((chainDistinct_iff tables secrets).mp distinct).2 (embedTerminal_injective same)

/-- A duplicate commitment makes source setup abort. Its ideal experiment
probability is bounded without conditioning away unsuccessful setup. -/
theorem generated_commitment_collision (permutations : ProbComp (Equiv.Perm KeyMaterial.Cell)) :
    Pr{let secrets ← idealSecrets permutations; let tables ← idealTables}[
      ¬ Function.Injective (HashChain.commit (liftTable tables) secrets)] ≤ collisionBound := by
  have included := prEvent_mono
    (do let secrets ← idealSecrets permutations; let tables ← idealTables; pure (secrets, tables))
    (fun pair => ¬ Function.Injective (HashChain.commit (liftTable pair.2) pair.1))
    (fun pair => ¬ HashChain.ChainDistinct (liftTable pair.2) pair.1)
    (fun pair failed distinct => failed (commit_injective_of_chainDistinct pair.2 pair.1 distinct))
  calc _ ≤ Pr{let secrets ← idealSecrets permutations; let tables ← idealTables}[
      ¬ HashChain.ChainDistinct (liftTable tables) secrets] := by
        simpa only [prEvent_norm] using included
    _ ≤ collisionBound := generated_chain_collision permutations

end PQSBImprove.Security.GeneratedChain
