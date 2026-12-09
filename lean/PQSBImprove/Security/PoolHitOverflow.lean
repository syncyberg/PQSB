/- Finite report-buffer overflow in an independent uniform-word table.
Batch labels are fixed and injective before sampling. Whole nine-word
blocks, not adjacent gates, are independent. A union over fixed batches
does not require those batches to be disjoint. Adaptive/prequeried labels,
native worker/filter refinement and default batch-size heuristics are not
identified with this experiment. -/
import PQSBImprove.Generator.PoolHitRate
import PQSBImprove.Generator.SolverReportSchedule
import PQSBImprove.Security.OrderedTable

noncomputable section
namespace PQSBImprove.Security.PoolHitOverflow
open OracleComp OracleSpec Finset
open Generator SigningWordFibers
open scoped ENNReal

section Generic
variable {Domain Value : Type} [Fintype Domain] [Fintype Value] [SampleableType Value]

def hitMass (hits : Finset Value) : ℝ≥0∞ := (hits.card : ℝ≥0∞) / Fintype.card Value

theorem uniform_mass (hits : Finset Value) :
    Pr{let value ← $ᵗ Value}[value ∈ hits] = hitMass hits := by
  classical
  have filtered : univ.filter (fun value => value ∈ hits) = hits := by ext; simp
  rw [SampleableType.prEvent_uniformSample, filtered]
  rfl

/-- Every coordinate belongs to the same fixed hit set. The probability
product follows from the actual finite uniform function-table count. -/
theorem uniform_all {Index : Type} [Fintype Index] (hits : Finset Value) :
    Pr{let table ← $ᵗ (Index → Value)}[∀ index, table index ∈ hits] = hitMass hits ^ Fintype.card Index := by
  classical
  have filtered : univ.filter (fun table : Index → Value => ∀ index, table index ∈ hits) =
      Fintype.piFinset (fun _ : Index => hits) := by
    ext table
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
  rw [SampleableType.prEvent_uniformSample, filtered, Fintype.card_piFinset, Fintype.card_fun]
  simp only [prod_const, card_univ, hitMass, Nat.cast_pow]
  simp only [div_eq_mul_inv, ENNReal.inv_pow, mul_pow]

theorem fixed_subset (hits : Finset Value) (indices : Finset Domain) :
    Pr{let table ← $ᵗ (Domain → Value)}[∀ index ∈ indices, table index ∈ hits] = hitMass hits ^ indices.card := by
  classical
  have restricted := OrderedTable.restriction_law (Value := Value)
    (fun index : indices => index.val) Subtype.val_injective
    (fun table => ∀ index, table index ∈ hits)
  have same : (fun table : Domain → Value => ∀ index ∈ indices, table index ∈ hits) =
      (fun table => ∀ index : indices, table index.val ∈ hits) := by
    funext table
    exact propext ⟨fun all index => all index.val index.property,
      fun all index member => all ⟨index, member⟩⟩
  rw [same, restricted, uniform_all]
  simp only [Fintype.card_coe]

def countHits {count : Nat} (hits : Finset Value) (labels : Fin count → Domain)
    (table : Domain → Value) : Nat :=
  letI := Classical.propDecidable
  (univ.filter (fun index => table (labels index) ∈ hits)).card

/-- Overflow entails an all-hit subset of exactly threshold distinct
coordinates. Union over these subsets gives the binomial coefficient. -/
theorem uniform_count_le (hits : Finset Value) (count threshold : Nat) :
    Pr{let table ← @uniformSample (Fin count → Value) instSampleableTypePiFintype}[
      threshold ≤ countHits hits id table] ≤
      (count.choose threshold : ℝ≥0∞) * hitMass hits ^ threshold := by
  classical
  let subsets := (univ : Finset (Fin count)).powersetCard threshold
  have number : subsets.card = count.choose threshold := by simp [subsets]
  rw [← number]
  refine (prEvent_mono _ _ (fun table => ∃ selected ∈ subsets, ∀ index ∈ selected, table index ∈ hits) ?_).trans
    (prEvent_exists_finset_le_card_mul subsets _ _ ?_)
  · intro table many
    have many' : threshold ≤ (univ.filter (fun index : Fin count => table index ∈ hits)).card := by
      simpa only [countHits, id_eq] using many
    obtain ⟨selected, included, size⟩ := exists_subset_card_eq many'
    refine ⟨selected, mem_powersetCard.mpr ⟨subset_univ _, size⟩, ?_⟩
    intro index member
    exact (mem_filter.mp (included member)).2
  · intro selected member
    rw [fixed_subset hits selected, (mem_powersetCard.mp member).2]

/-- The actual uniform table is restricted along the fixed injective
labels. Distinctness is never inferred from a report's claimed count. -/
theorem batch_le (hits : Finset Value) {count : Nat} (labels : Fin count → Domain)
    (distinct : Function.Injective labels) (threshold : Nat) :
    Pr{let table ← $ᵗ (Domain → Value)}[threshold ≤ countHits hits labels table] ≤
      (count.choose threshold : ℝ≥0∞) * hitMass hits ^ threshold := by
  have restricted := OrderedTable.restriction_law labels distinct
    (fun table => threshold ≤ countHits hits id table)
  change Pr{let table ← $ᵗ (Domain → Value)}[threshold ≤ countHits hits labels table] = _ at restricted
  rw [restricted]
  exact uniform_count_le hits count threshold

theorem batch_le_of_mass (hits : Finset Value) {count : Nat} (labels : Fin count → Domain)
    (distinct : Function.Injective labels) (threshold : Nat) (rate : ℝ≥0∞) (bounded : hitMass hits ≤ rate) :
    Pr{let table ← $ᵗ (Domain → Value)}[threshold ≤ countHits hits labels table] ≤
      (count.choose threshold : ℝ≥0∞) * rate ^ threshold :=
  (batch_le hits labels distinct threshold).trans (mul_le_mul_right (pow_le_pow_left' bounded threshold) _)

/-- A fixed finite family of batches may overlap. Only the labels within
each batch must be distinct; the final step is a union bound. -/
theorem batches_le {Batch : Type} (batches : Finset Batch) (size : Batch → Nat)
    (labels : (batch : Batch) → Fin (size batch) → Domain)
    (distinct : ∀ batch ∈ batches, Function.Injective (labels batch))
    (hits : Finset Value) (threshold : Nat) (rate : ℝ≥0∞) (bounded : hitMass hits ≤ rate) :
    Pr{let table ← $ᵗ (Domain → Value)}[
      ∃ batch ∈ batches, threshold ≤ countHits hits (labels batch) table] ≤
      ∑ batch ∈ batches, (Nat.choose (size batch) threshold : ℝ≥0∞) * rate ^ threshold := by
  apply (prEvent_exists_finset_le batches _ _).trans
  exact sum_le_sum fun batch member =>
    batch_le_of_mass hits (labels batch) (distinct batch member) threshold rate bounded

end Generic

section Pool
open KeyMaterial
variable {Domain : Type} [Fintype Domain]

def Overflow (cells : Equiv.Perm Cell) (noise : Cell → Offset) (lengths : Fin 8 → Nat)
    {count : Nat} (labels : Fin count → Domain) (table : Domain → WordBlock) : Prop :=
  SolverReportSchedule.capacity < countHits (PoolHitRate.hitWords cells noise lengths) labels table

/-- One more hit than the source report capacity, using the complete
word distribution and the mathematical pool predicate. -/
theorem pool_batch_le (cells : Equiv.Perm Cell) (noise : Cell → Offset) (lengths : Fin 8 → Nat)
    {count : Nat} (labels : Fin count → Domain) (distinct : Function.Injective labels) :
    Pr{let table ← $ᵗ (Domain → WordBlock)}[Overflow cells noise lengths labels table] ≤
      (count.choose 257 : ℝ≥0∞) *
        Pr{let words ← $ᵗ WordBlock}[PoolHitRate.Hit cells noise lengths words] ^ 257 := by
  have same := PoolHitRate.mass cells noise lengths (inferInstance : SampleableType WordBlock)
  rw [same]
  change Pr{let table ← $ᵗ (Domain → WordBlock)}[
      256 < countHits (PoolHitRate.hitWords cells noise lengths) labels table] ≤ _
  simp only [Nat.lt_iff_add_one_le, show 256 + 1 = 257 from rfl]
  exact batch_le (PoolHitRate.hitWords cells noise lengths) labels distinct 257

theorem level_batch_le (cells : Equiv.Perm Cell) (noise : Cell → Offset)
    (level : SourceSimulation.Level) {count : Nat} (labels : Fin count → Domain)
    (distinct : Function.Injective labels) :
    Pr{let table ← $ᵗ (Domain → WordBlock)}[Overflow cells noise (SourceSimulation.lengths level) labels table] ≤
      (count.choose 257 : ℝ≥0∞) * (1 / (2 : ℝ≥0∞) ^ GeneratedChargeCertificate.rateBits level) ^ 257 :=
  (pool_batch_le cells noise (SourceSimulation.lengths level) labels distinct).trans
    (mul_le_mul_right (pow_le_pow_left'
      (PoolHitRate.level_probability_le cells noise level inferInstance) 257) _)

theorem level_batches_le {Batch : Type} (batches : Finset Batch) (size : Batch → Nat)
    (labels : (batch : Batch) → Fin (size batch) → Domain)
    (distinct : ∀ batch ∈ batches, Function.Injective (labels batch))
    (cells : Equiv.Perm Cell) (noise : Cell → Offset) (level : SourceSimulation.Level) :
    Pr{let table ← $ᵗ (Domain → WordBlock)}[
      ∃ batch ∈ batches, Overflow cells noise (SourceSimulation.lengths level) (labels batch) table] ≤
      ∑ batch ∈ batches, (Nat.choose (size batch) 257 : ℝ≥0∞) *
        (1 / (2 : ℝ≥0∞) ^ GeneratedChargeCertificate.rateBits level) ^ 257 := by
  apply (prEvent_exists_finset_le batches _ _).trans
  exact sum_le_sum fun batch member =>
    level_batch_le cells noise level (labels batch) (distinct batch member)

end Pool
end PQSBImprove.Security.PoolHitOverflow
