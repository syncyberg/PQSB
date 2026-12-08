/- Conditional guessing bounds for ideal separated-cell reference-key sampling.
The cell permutation may have any distribution. The coordinate offsets are
fresh independent uniform elements of the source's exact finite spread. This
does not identify Python SystemRandom/randbelow with that ideal sampler and
does not condition the output on the setup commitment-collision check. -/
import PQSBImprove.Generator.ReferenceKeys
import PQSBImprove.Security.TypedHashChain
import Introspection.Malleable.CommitRevealExample

namespace PQSBImprove.Security.KeySampling
open Selection Encoding Generator OracleComp OracleSpec
open Introspection.Malleable.CommitReveal
open scoped ENNReal

/-- The literal upstream conditional guessing property is closed under any
finite mixture whose components have the same bound. This controls complete
assignments relative to their off-coordinate marginal, not merely point mass. -/
theorem guessBound_mix {Choice X : Type} [Fintype Choice] {count : Nat}
    (choices : ProbComp Choice) (secrets : Choice → ProbComp (Fin count → X))
    (epsilon : ℝ≥0∞) (bounded : ∀ choice, GuessBound (secrets choice) epsilon) :
    GuessBound (choices >>= secrets) epsilon := by
  intro index assignment
  rw [prEvent_bind_eq_sum_fintype, prEvent_bind_eq_sum_fintype, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro choice _
  calc _ ≤ Pr{let sampled ← choices}[sampled = choice] *
        (epsilon * Pr{let sampled ← secrets choice}[
          ∀ other, other ≠ index → sampled other = assignment other]) :=
      by gcongr; exact bounded choice index assignment
    _ = _ := by ac_rfl

/-- Injectively relabeling each exact secret preserves the conditional bound.
In particular, finite typed items and their exact byte strings carry the same
coordinate information. -/
theorem guessBound_map {X Y : Type} {count : Nat} (secrets : ProbComp (Fin count → X))
    (epsilon : ℝ≥0∞) (bounded : GuessBound secrets epsilon)
    (encode : X → Y) (injective : Function.Injective encode) :
    GuessBound ((fun sampled index => encode (sampled index)) <$> secrets) epsilon := by
  intro index assignment
  simp only [prEvent_map]
  by_cases realizable : ∃ original : Fin count → X, assignment = fun index => encode (original index)
  · obtain ⟨original, rfl⟩ := realizable
    have full : ∀ sampled : Fin count → X,
        (fun index => encode (sampled index)) = (fun index => encode (original index)) ↔
          sampled = original :=
      fun sampled => ⟨fun same => funext fun index => injective (congrFun same index),
        fun same => by rw [same]⟩
    have offCoordinate : ∀ sampled : Fin count → X,
        (∀ other, other ≠ index → encode (sampled other) = encode (original other)) ↔
          (∀ other, other ≠ index → sampled other = original other) :=
      fun sampled => ⟨fun same other different => injective (same other different),
        fun same other different => by rw [same other different]⟩
    simp only [full, offCoordinate]
    exact bounded index original
  · refine (le_of_eq ?_).trans zero_le
    exact prEvent_eq_zero_of_forall_not secrets _
      (fun sampled same => realizable ⟨sampled, same.symm⟩)

private instance offsetNonempty : Nonempty KeyMaterial.Offset :=
  ⟨⟨0, KeyMaterial.spread_pos⟩⟩

noncomputable local instance offsetSampler : SampleableType KeyMaterial.Offset :=
  SampleableType.ofFintype KeyMaterial.Offset

/-- Encoding at a fixed source cell retains every distinct offset. -/
theorem opening_offset_injective (cell : KeyMaterial.Cell) :
    Function.Injective (fun offset => (ReferenceKeys.opening cell offset).bytes) := by
  intro left right equal
  have parsed := (ReferenceKeys.opening cell left).parsed
  change (ReferenceKeys.opening cell left).bytes =
    (ReferenceKeys.opening cell right).bytes at equal
  rw [equal, (ReferenceKeys.opening cell right).parsed] at parsed
  have scalars := congrArg Signature.s (Option.some.inj parsed)
  change (ReferenceKeys.signature cell right).s = (ReferenceKeys.signature cell left).s at scalars
  rw [ReferenceKeys.signature_s, ReferenceKeys.signature_s] at scalars
  exact KeyMaterial.scalar_offset_injective cell scalars.symm

/-- A finite typed witness item carries the exact generated DER bytes. -/
def embedding (cells : Equiv.Perm KeyMaterial.Cell) (index : KeyMaterial.Cell)
    (offset : KeyMaterial.Offset) : TypedHashChain.Item :=
  TypedHashChain.referenceItem (ReferenceKeys.opening (cells index) offset)

theorem embedding_bytes (cells : Equiv.Perm KeyMaterial.Cell) (index : KeyMaterial.Cell)
    (offset : KeyMaterial.Offset) :
    TypedHashChain.bytes (embedding cells index offset) =
      (ReferenceKeys.opening (cells index) offset).bytes := rfl

theorem embedding_injective (cells : Equiv.Perm KeyMaterial.Cell) (index : KeyMaterial.Cell) :
    Function.Injective (embedding cells index) := by
  intro left right equal
  exact opening_offset_injective (cells index) (congrArg TypedHashChain.bytes equal)

/-- One independently uniform offset per position, for a fixed permutation. -/
noncomputable def fixedSecrets (cells : Equiv.Perm KeyMaterial.Cell) :
    ProbComp (Fin 113 → TypedHashChain.Item) := uniformSecrets (embedding cells)

theorem fixedSecrets_guessBound (cells : Equiv.Perm KeyMaterial.Cell) :
    GuessBound (fixedSecrets cells) (KeyMaterial.spread : ℝ≥0∞)⁻¹ := by
  simpa only [fixedSecrets, Fintype.card_fin] using
    uniformSecrets_guessBound (embedding cells) (embedding_injective cells)

/-- The permutation is drawn before an independent uniform offset vector.
It need not itself be uniform; mixing can correlate the final scalar keys. -/
noncomputable def idealSecrets (permutations : ProbComp (Equiv.Perm KeyMaterial.Cell)) :
    ProbComp (Fin 113 → TypedHashChain.Item) := permutations >>= fixedSecrets

/-- Even after all other original secret bytes are known, the hidden
coordinate has guessing bound 1/spread under this ideal sampler. -/
theorem idealSecrets_guessBound (permutations : ProbComp (Equiv.Perm KeyMaterial.Cell)) :
    GuessBound (idealSecrets permutations) (KeyMaterial.spread : ℝ≥0∞)⁻¹ :=
  guessBound_mix permutations fixedSecrets _ fixedSecrets_guessBound

/-- The precise byte-valued ideal experiment used by the source-level keys. -/
noncomputable def idealBytes (permutations : ProbComp (Equiv.Perm KeyMaterial.Cell)) :
    ProbComp (Fin 113 → Bytes) :=
  (fun sampled index => TypedHashChain.bytes (sampled index)) <$> idealSecrets permutations

theorem idealBytes_guessBound (permutations : ProbComp (Equiv.Perm KeyMaterial.Cell)) :
    GuessBound (idealBytes permutations) (KeyMaterial.spread : ℝ≥0∞)⁻¹ :=
  guessBound_map (idealSecrets permutations) _ (idealSecrets_guessBound permutations)
    TypedHashChain.bytes (TypedHashChain.bytes_injective 520)

/-- Every supported vector is the exact generated reference vector for some
permutation and some offsets, regardless of the mixture's permutation law. -/
theorem idealSecrets_generated (permutations : ProbComp (Equiv.Perm KeyMaterial.Cell))
    (sampled : Fin 113 → TypedHashChain.Item) (present : sampled ∈ support (idealSecrets permutations)) :
    ∃ cells : Equiv.Perm KeyMaterial.Cell, ∃ offsets : KeyMaterial.Cell → KeyMaterial.Offset,
      ∀ index, TypedHashChain.bytes (sampled index) = (ReferenceKeys.references cells offsets index).bytes := by
  obtain ⟨cells, _, fixed⟩ := mem_support_bind_peel permutations fixedSecrets present
  simp only [fixedSecrets, uniformSecrets, support_map, Set.mem_image] at fixed
  obtain ⟨offsets, _, rfl⟩ := fixed
  exact ⟨cells, offsets, fun _ => rfl⟩

theorem idealSecrets_injective (permutations : ProbComp (Equiv.Perm KeyMaterial.Cell))
    (sampled : Fin 113 → TypedHashChain.Item) (present : sampled ∈ support (idealSecrets permutations)) :
    Function.Injective sampled := by
  obtain ⟨cells, offsets, generated⟩ := idealSecrets_generated permutations sampled present
  intro left right same
  apply ReferenceKeys.references_bytes_injective cells offsets
  change (ReferenceKeys.references cells offsets left).bytes =
    (ReferenceKeys.references cells offsets right).bytes
  rw [← generated left, ← generated right, same]

/-- Duplicate reference secrets have probability zero deterministically;
no birthday or guessing approximation is needed for these source cells. -/
theorem idealSecrets_duplicate_zero (permutations : ProbComp (Equiv.Perm KeyMaterial.Cell)) :
    Pr{let sampled ← idealSecrets permutations}[¬ Function.Injective sampled] = 0 := by
  exact prEvent_eq_zero_of_forall_mem_support (idealSecrets permutations)
    (fun sampled => ¬ Function.Injective sampled)
    (fun sampled present failed => failed (idealSecrets_injective permutations sampled present))

end PQSBImprove.Security.KeySampling
