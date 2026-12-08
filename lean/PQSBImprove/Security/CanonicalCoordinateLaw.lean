/- Exact coordinate sampling with a fixed noncanonical background. The
unused outside coordinates of a sampled full table can be discarded, and
the remaining canonical coordinates have exactly the nine-word block law.
No adaptive pre-return is conditioned on and no outside value is resampled. -/
import PQSBImprove.Security.CanonicalBackground

namespace PQSBImprove.Security.CanonicalCoordinateLaw
open OracleComp OracleSpec TypedHashChain ByteDoubleHash Selection Sighash.CanonicalFields
open Curve.DigestSampling

variable (bound : Nat) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound)

/-- The canonical projection of a full uniform Middle table is the
literal uniform block table used by the counting and signing experiments. -/
theorem answers_law :
    CanonicalBackground.answers bound pool first pub fits <$> ($ᵗ (Outside32 bound → Middle)) =ᵈ
      ($ᵗ (AdaptiveBlocks.Answers Fields)) := by
  classical
  have wordLaw := (CanonicalBlocks.word_table_law bound).map
    (fun table => (CanonicalBlocks.splitTable bound pool first pub fits table).2)
  have splitLaw := (CanonicalBlocks.full_table_law (Value := Word) bound pool first pub fits).map Prod.snd
  simp only [Functor.map_map] at splitLaw
  have combined := wordLaw.trans splitLaw
  have identify : (fun table => (CanonicalBlocks.splitTable bound pool first pub fits
      (CanonicalBlocks.wordTable bound table)).2) = CanonicalBackground.answers bound pool first pub fits := rfl
  rw [Functor.map_map, identify] at combined
  simp only [map_bind, map_pure, bind_pure] at combined
  have discarded := EvalDistEq.bind_const ($ᵗ (CanonicalBlocks.Other bound pool first pub fits → Word))
    ($ᵗ (Fields → Fin 9 → Word))
  have projected := combined.trans discarded
  let : MeasurableSpace (AdaptiveBlocks.Answers Fields) := ⊤
  exact projected.trans (EvalDistEq.of_evalDist_eq (SampleableType.evalDist_uniformSample_inst_irrel _ _))

/-- Overwriting the outside part before running any client is exactly the
fixed-outside canonical-table sampler, including the entire resulting table. -/
theorem fixed_outside_law (outside : CanonicalBlocks.Other bound pool first pub fits → Word) :
    CoordinateWindowGame.patched (CanonicalBackground.cache bound pool first pub fits outside) <$>
      ($ᵗ (Outside32 bound → Middle)) =ᵈ
      PrefixCounting.flat bound pool first pub fits outside <$> ($ᵗ (AdaptiveBlocks.Answers Fields)) := by
  have law := (answers_law bound pool first pub fits).map (PrefixCounting.flat bound pool first pub fits outside)
  have pointwise : CoordinateWindowGame.patched (CanonicalBackground.cache bound pool first pub fits outside) =
      fun table => PrefixCounting.flat bound pool first pub fits outside (CanonicalBackground.answers bound pool first pub fits table) :=
    funext (CanonicalBackground.patched_eq bound pool first pub fits outside)
  rw [pointwise]
  simpa only [Functor.map_map, Function.comp_def] using law

theorem fixed_outside_event (outside : CanonicalBlocks.Other bound pool first pub fits → Word)
    (event : (Outside32 bound → Middle) → Prop) :
    Pr{let table ← $ᵗ (Outside32 bound → Middle)}[
      event (CoordinateWindowGame.patched (CanonicalBackground.cache bound pool first pub fits outside) table)] =
      Pr{let answers ← $ᵗ (AdaptiveBlocks.Answers Fields)}[
        event (PrefixCounting.flat bound pool first pub fits outside answers)] := by
  simpa only [prEvent_map] using (fixed_outside_law bound pool first pub fits outside).prEvent_eq event

/-- Private subsequent computation and every explicit observation are
retained by binding the same continuation to the exact table law. -/
theorem fixed_outside_bind {Result : Type}
    (outside : CanonicalBlocks.Other bound pool first pub fits → Word)
    (continuation : (Outside32 bound → Middle) → ProbComp Result) :
    (do let table ← $ᵗ (Outside32 bound → Middle)
        continuation (CoordinateWindowGame.patched (CanonicalBackground.cache bound pool first pub fits outside) table)) =ᵈ
      (do let answers ← $ᵗ (AdaptiveBlocks.Answers Fields)
          continuation (PrefixCounting.flat bound pool first pub fits outside answers)) := by
  simpa only [bind_map_left, Function.comp_def] using
    (fixed_outside_law bound pool first pub fits outside).bind_left continuation

end PQSBImprove.Security.CanonicalCoordinateLaw
