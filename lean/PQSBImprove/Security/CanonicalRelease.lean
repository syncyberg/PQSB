/- One released nine-word block as an actual flat-coordinate pure cache.
This is exactly the canonical Answer-table update used by signing and
counting, including its unchanged noncanonical cells. Injective source
nonce labels derive absence of every rejected coordinate from this cache. -/
import PQSBImprove.Security.CanonicalBackground
import PQSBImprove.Security.SourceComponentLocality

namespace PQSBImprove.Security.CanonicalRelease
open Selection Sighash Sighash.CanonicalFields TypedHashChain ByteDoubleHash

noncomputable local instance : DecidableEq Fields := Classical.decEq Fields

variable (bound : Nat) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound)

noncomputable def cache (selected : Fields) (words : Generator.SigningWordFibers.WordBlock) :
    Outside32 bound → Option Middle :=
  fun input => Sum.elim
    (fun coordinate => if coordinate.1 = selected then some (CanonicalBlocks.responseEquiv.symm (words coordinate.2)) else none)
    (fun _ => none) ((CanonicalBlocks.labels bound pool first pub fits).symm input)

theorem cache_canonical (selected fields : Fields) (words : Generator.SigningWordFibers.WordBlock) (gate : Fin 9) :
    cache bound pool first pub fits selected words (CanonicalBlocks.input bound pool first pub fits (fields, gate)) =
      if fields = selected then some (CanonicalBlocks.responseEquiv.symm (words gate)) else none := by
  change Sum.elim _ _ ((CanonicalBlocks.labels bound pool first pub fits).symm
    ((CanonicalBlocks.labels bound pool first pub fits) (.inl (fields, gate)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem cache_other (selected : Fields) (words : Generator.SigningWordFibers.WordBlock)
    (input : CanonicalBlocks.Other bound pool first pub fits) :
    cache bound pool first pub fits selected words input.val = none := by
  change Sum.elim _ _ ((CanonicalBlocks.labels bound pool first pub fits).symm
    ((CanonicalBlocks.labels bound pool first pub fits) (.inr input))) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- This pure cache programs exactly one whole block. Its labels may be
selected by an earlier adaptive return; this pointwise equality does not
assert that such a selected label is independent of the sampled table. -/
theorem patched_eq (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
    (answers : AdaptiveBlocks.Answers Fields) (selected : Fields) (words : Generator.SigningWordFibers.WordBlock) :
    CoordinateWindowGame.patched (cache bound pool first pub fits selected words)
      (PrefixCounting.flat bound pool first pub fits outside answers) =
      PrefixCounting.flat bound pool first pub fits outside (Function.update answers selected words) := by
  funext input
  obtain ⟨index, rfl⟩ := (CanonicalBlocks.labels bound pool first pub fits).surjective input
  cases index with
  | inl coordinate =>
    rcases coordinate with ⟨fields, gate⟩
    change CoordinateWindowGame.patched (cache bound pool first pub fits selected words)
      (PrefixCounting.flat bound pool first pub fits outside answers)
      (CanonicalBlocks.input bound pool first pub fits (fields, gate)) =
      PrefixCounting.flat bound pool first pub fits outside (Function.update answers selected words)
        (CanonicalBlocks.input bound pool first pub fits (fields, gate))
    rw [CoordinateWindowGame.patched, cache_canonical, PrefixCounting.flat_at, PrefixCounting.flat_at]
    by_cases same : fields = selected
    · simp only [same, ite_true, Option.getD_some, Function.update_self]
    · simp only [same, ite_false, Option.getD_none, Function.update_of_ne same]
  | inr other =>
    change CoordinateWindowGame.patched (cache bound pool first pub fits selected words)
      (PrefixCounting.flat bound pool first pub fits outside answers) other.val = _
    rw [CoordinateWindowGame.patched, cache_other, Option.getD_none]
    change CanonicalBlocks.responseEquiv.symm (Sum.elim _ outside
      ((CanonicalBlocks.labels bound pool first pub fits).symm ((CanonicalBlocks.labels bound pool first pub fits) (.inr other)))) =
      CanonicalBlocks.responseEquiv.symm (Sum.elim _ outside
      ((CanonicalBlocks.labels bound pool first pub fits).symm ((CanonicalBlocks.labels bound pool first pub fits) (.inr other))))
    rw [Equiv.symm_apply_apply]
    rfl

theorem rejected {Index : Type} (enough : 520 ≤ bound)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
    (context : Context) (values : Middle × Middle) (nonces : Index → SourceByteBounds.Nonce)
    (injective : Function.Injective nonces) (selected index : Index) (different : index ≠ selected)
    (words : Generator.SigningWordFibers.WordBlock) (gate : Fin 9) :
    cache bound pool first pub fits
      (SourceComponentLocality.label bound enough pool first pub fits outside context values (nonces selected)) words
      (CanonicalBlocks.input bound pool first pub fits
        (SourceComponentLocality.label bound enough pool first pub fits outside context values (nonces index), gate)) = none := by
  rw [cache_canonical]
  apply ite_eq_right
  intro same
  exact different (injective (SourceComponentLocality.label_injective bound enough pool first pub fits outside context values same))

end PQSBImprove.Security.CanonicalRelease
