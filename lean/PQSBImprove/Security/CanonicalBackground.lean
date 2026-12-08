/- Fix every noncanonical flat-byte value while leaving each canonical
coordinate as an actual uncached query. These deterministic identities are
separate from transporting the uniform table sampler through the partition. -/
import PQSBImprove.Security.CoordinateBackground
import PQSBImprove.Security.PrefixCounting

namespace PQSBImprove.Security.CanonicalBackground
open Selection Sighash Sighash.CanonicalFields TypedHashChain ByteDoubleHash

variable (bound : Nat) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound)

noncomputable def cache (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word) :
    Outside32 bound → Option Middle :=
  fun input => Sum.elim (fun _ => none) (fun other => some (CanonicalBlocks.responseEquiv.symm (outside other)))
    ((CanonicalBlocks.labels bound pool first pub fits).symm input)

noncomputable def answers (table : Outside32 bound → Middle) : AdaptiveBlocks.Answers Fields :=
  fun fields gate => CanonicalBlocks.responseEquiv (table (CanonicalBlocks.input bound pool first pub fits (fields, gate)))

theorem cache_canonical (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
    (fields : Fields) (gate : Fin 9) :
    cache bound pool first pub fits outside (CanonicalBlocks.input bound pool first pub fits (fields, gate)) = none := by
  change Sum.elim (fun _ => none) _ ((CanonicalBlocks.labels bound pool first pub fits).symm
    ((CanonicalBlocks.labels bound pool first pub fits) (.inl (fields, gate)))) = none
  rw [Equiv.symm_apply_apply]
  rfl

theorem cache_other (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
    (input : CanonicalBlocks.Other bound pool first pub fits) :
    cache bound pool first pub fits outside input.val = some (CanonicalBlocks.responseEquiv.symm (outside input)) := by
  change Sum.elim _ (fun other => some (CanonicalBlocks.responseEquiv.symm (outside other)))
    ((CanonicalBlocks.labels bound pool first pub fits).symm
      ((CanonicalBlocks.labels bound pool first pub fits) (.inr input))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem answers_flat (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
    (values : AdaptiveBlocks.Answers Fields) :
    answers bound pool first pub fits (PrefixCounting.flat bound pool first pub fits outside values) = values := by
  funext fields gate
  simp only [answers, PrefixCounting.flat_at, Equiv.apply_symm_apply]

/-- Overwriting the outside part of an arbitrary table keeps exactly its
canonical coordinates. No sampling or address independence is used. -/
theorem patched_eq (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
    (table : Outside32 bound → Middle) :
    CoordinateWindowGame.patched (cache bound pool first pub fits outside) table =
      PrefixCounting.flat bound pool first pub fits outside (answers bound pool first pub fits table) := by
  funext input
  obtain ⟨index, rfl⟩ := (CanonicalBlocks.labels bound pool first pub fits).surjective input
  cases index with
  | inl coordinate =>
    rcases coordinate with ⟨fields, gate⟩
    change CoordinateWindowGame.patched (cache bound pool first pub fits outside) table
      (CanonicalBlocks.input bound pool first pub fits (fields, gate)) =
      PrefixCounting.flat bound pool first pub fits outside (answers bound pool first pub fits table)
        (CanonicalBlocks.input bound pool first pub fits (fields, gate))
    rw [CoordinateWindowGame.patched, cache_canonical, Option.getD_none, PrefixCounting.flat_at]
    exact (CanonicalBlocks.responseEquiv.symm_apply_apply _).symm
  | inr other =>
    change CoordinateWindowGame.patched (cache bound pool first pub fits outside) table other.val = _
    rw [CoordinateWindowGame.patched, cache_other, Option.getD_some]
    change CanonicalBlocks.responseEquiv.symm (outside other) =
      CanonicalBlocks.responseEquiv.symm (Sum.elim _ outside
        ((CanonicalBlocks.labels bound pool first pub fits).symm
          ((CanonicalBlocks.labels bound pool first pub fits) (.inr other))))
    rw [Equiv.symm_apply_apply]
    rfl

theorem overwrite_outside (outside oldOutside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
    (values : AdaptiveBlocks.Answers Fields) :
    CoordinateWindowGame.patched (cache bound pool first pub fits outside)
      (PrefixCounting.flat bound pool first pub fits oldOutside values) =
      PrefixCounting.flat bound pool first pub fits outside values := by
  rw [patched_eq, answers_flat]

end PQSBImprove.Security.CanonicalBackground
