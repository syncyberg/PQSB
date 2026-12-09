/- The ideal generated setup draws an arbitrary permutation and independent
uniform offsets. Its exact original root vector has the same distribution
as the established base-game sampler. Continuations may share these roots
with all later oracle work; no independent replacement key is introduced.
This is an ideal sampling law, not a refinement of a production RNG. -/
import PQSBImprove.Security.GeneratedSetupCharge

namespace PQSBImprove.Security.GeneratedIdealSetup
open OracleComp OracleSpec Generator TypedHashChain
open Introspection.Malleable.CommitReveal

private instance : Nonempty KeyMaterial.Offset := ⟨⟨0, KeyMaterial.spread_pos⟩⟩
noncomputable local instance : SampleableType KeyMaterial.Offset := SampleableType.ofFintype KeyMaterial.Offset

noncomputable def sample (permutations : ProbComp (Equiv.Perm KeyMaterial.Cell)) : ProbComp GuardedSigning.Setup := do
  let cells ← permutations
  let noise ← $ᵗ (KeyMaterial.Cell → KeyMaterial.Offset)
  pure ⟨cells, noise⟩

def roots (setup : GuardedSigning.Setup) : Fin 113 → Item := HonestOracleLocality.roots setup.cells setup.noise

theorem roots_at (cells : Equiv.Perm KeyMaterial.Cell) (noise : KeyMaterial.Cell → KeyMaterial.Offset) :
    roots ⟨cells, noise⟩ = fun index => KeySampling.embedding cells index (noise index) := rfl

private theorem uniform_map {A B : Type} [Fintype A] (left right : SampleableType A) (encode : A → B) :
    encode <$> @uniformSample A left =ᵈ encode <$> @uniformSample A right := by
  let : MeasurableSpace A := ⊤
  exact (EvalDistEq.of_evalDist_eq (SampleableType.evalDist_uniformSample_inst_irrel left right)).map encode

/-- The full ordered vector, rather than only its marginal coordinates,
has the established base-game distribution. -/
theorem roots_law (permutations : ProbComp (Equiv.Perm KeyMaterial.Cell)) :
    roots <$> sample permutations =ᵈ KeySampling.idealSecrets permutations := by
  simp only [sample, map_bind, map_pure, KeySampling.idealSecrets]
  apply EvalDistEq.bind_right
  intro cells
  simp only [roots_at, KeySampling.fixedSecrets, uniformSecrets]
  simpa only [map_eq_bind_pure_comp, Function.comp_def] using
    uniform_map _ _ (fun (noise : KeyMaterial.Cell → KeyMaterial.Offset) index =>
      KeySampling.embedding cells index (noise index))

/-- All later stateful oracle work sees the same sampled root vector.
The continuation is not resampled or averaged coordinate by coordinate. -/
theorem continuation_law {Result : Type} (permutations : ProbComp (Equiv.Perm KeyMaterial.Cell))
    (next : (Fin 113 → Item) → ProbComp Result) :
    (sample permutations >>= fun setup => next (roots setup)) =ᵈ
      (KeySampling.idealSecrets permutations >>= next) := by
  have mapped := (roots_law permutations).bind_left next
  simpa only [bind_map_left] using mapped

/-- Independent private tables may be sampled after the setup while their
entire joint result is retained with the same generated roots. -/
theorem joint_law {Tables Result : Type} (permutations : ProbComp (Equiv.Perm KeyMaterial.Cell))
    (tables : ProbComp Tables) (next : (Fin 113 → Item) → Tables → ProbComp Result) :
    (do let setup ← sample permutations; let table ← tables; next (roots setup) table) =ᵈ
      (do let rootVector ← KeySampling.idealSecrets permutations; let table ← tables; next rootVector table) :=
  continuation_law permutations (fun rootVector => tables >>= next rootVector)

end PQSBImprove.Security.GeneratedIdealSetup
