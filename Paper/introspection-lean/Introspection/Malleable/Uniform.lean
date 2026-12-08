import VCVio.OracleComp.QueryTracking.RandomOracle.FreshQuery
import VCVio.OracleComp.Constructions.SampleableType.Measure
import VCVio.EvalDist.ProbabilityBounds

/-! Probability lemmas for a uniform random function `H : X → V`, used by the
    proof of Proposition 1.

    * `prEvent_resample`: one cell of a uniform table may be redrawn.
    * `prEvent_mix`: a uniform table is a uniform table on a set of points
      glued to an independent uniform table elsewhere. -/
namespace Introspection.Malleable.CommitReveal
open OracleComp OracleSpec
open scoped ENNReal

section raw
variable {α : Type}

/-- A bound that holds after every first draw holds for the whole event. -/
theorem prEvent_bind_le (mx : ProbComp α) (f : α → ProbComp Prop) {ε : ℝ≥0∞}
    (h : ∀ a ∈ support mx, prEvent (f a) ≤ ε) : prEvent (mx >>= f) ≤ ε := by
  have := prEvent_bind_le_of_forall_le_of_support mx f id (ε := ε)
    (fun a ha => by simpa only [id_map] using h a ha)
  simpa only [id_map] using this

/-- Monotonicity of an event in the continuation of a first draw. -/
theorem prEvent_bind_mono (mx : ProbComp α) (f g : α → ProbComp Prop)
    (h : ∀ a ∈ support mx, prEvent (f a) ≤ prEvent (g a)) :
    prEvent (mx >>= f) ≤ prEvent (mx >>= g) := by
  have := prEvent_bind_mono_of_forall_le_of_support mx f g id id
    (fun a ha => by simpa only [id_map] using h a ha)
  simpa only [id_map] using this

theorem prEvent_bind_congr' (mx : ProbComp α) (f g : α → ProbComp Prop)
    (h : ∀ a, prEvent (f a) = prEvent (g a)) :
    prEvent (mx >>= f) = prEvent (mx >>= g) := by
  have := prEvent_bind_congr mx f g id id (fun a => by simpa only [id_map] using h a)
  simpa only [id_map] using this

end raw

section table
variable {X V : Type} [Fintype X] [DecidableEq X] [SampleableType V]

/-- Redrawing the cell `t` of a uniform table leaves the table uniform. The
    continuation `f` may be any computation. -/
theorem prEvent_resample (t : X) (f : (X → V) → ProbComp Prop) :
    prEvent ($ᵗ (X → V) >>= f) =
      prEvent ($ᵗ V >>= fun u => $ᵗ (X → V) >>= fun g => f (Function.update g t u)) := by
  let : MeasurableSpace V := ⊤
  rw [prEvent_def, prEvent_def]
  exact congrArg (fun μ : MeasureTheory.Measure Prop => μ {True})
    (evalDist_bind_bind_update_dependent (R := fun _ : X => V) t ($ᵗ V) ($ᵗ (X → V))
      SampleableType.evalDist_uniformSample SampleableType.evalDist_uniformSample f).symm

/-- The table that answers with `w` on the points of `L` and with `g` elsewhere. -/
def mix (L : List X) (w g : X → V) : X → V := fun y => if y ∈ L then w y else g y

omit [Fintype X] [SampleableType V] in
theorem mix_cons (t : X) (L : List X) (w g : X → V) :
    mix (t :: L) w g = Function.update (mix L w g) t (w t) := by
  funext y
  by_cases h : y = t
  · subst h; simp [mix]
  · simp [mix, h]

omit [Fintype X] [SampleableType V] in
theorem update_mix_update (t : X) (L : List X) (w g : X → V) (u : V) :
    Function.update (mix L (Function.update w t u) g) t u = Function.update (mix L w g) t u := by
  funext y
  by_cases h : y = t
  · subst h; simp
  · simp [mix, h]

/-- A uniform table has the law of a uniform table on `L` glued to an
    independent uniform table off `L`. -/
theorem prEvent_mix (L : List X) (f : (X → V) → ProbComp Prop) :
    prEvent ($ᵗ (X → V) >>= f) =
      prEvent ($ᵗ (X → V) >>= fun w => $ᵗ (X → V) >>= fun g => f (mix L w g)) := by
  induction L generalizing f with
  | nil =>
    have h : ∀ w g : X → V, mix [] w g = g := fun w g => by funext y; simp [mix]
    simp only [h]
    exact (OracleComp.prEvent_bind_const _ _).symm
  | cons t L ih =>
    simp only [mix_cons]
    rw [prEvent_resample t (fun w => $ᵗ (X → V) >>= fun g =>
      f (Function.update (mix L w g) t (w t)))]
    simp only [Function.update_self, update_mix_update]
    rw [prEvent_resample t f]
    exact prEvent_bind_congr' _ _ _ (fun u => ih (fun T => f (Function.update T t u)))

end table
end Introspection.Malleable.CommitReveal
