import VCVio.OracleComp.QueryTracking.RandomOracle.FreshAnswer
import VCVio.OracleComp.Constructions.SampleableType.Measure
import Mathlib.Data.Fintype.Pi

/-! Adaptive row search in the actual lazy random oracle of VCVio. A client may
    read the entire row, revisit labels, use private coins, and output a new label. -/
namespace Introspection.Rows
open OracleComp OracleSpec
open scoped ENNReal

abbrev Row (k D : ℕ) := Fin k → Fin D
abbrev Spec (M : Type) (k D : ℕ) := M →ₒ Row k D

section
variable {M : Type} [DecidableEq M] {k D : ℕ} [NeZero D]
abbrev Client (M : Type) (k D : ℕ) := OracleComp (unifSpec + Spec M k D) M

/-- The verifier performs exactly one additional row read at the candidate label. -/
def checkOutput (a : Client M k D) : Client M k D := a >>= fun m => do
  let _ ← (unifSpec + Spec M k D).query (.inr m)
  return m

omit [DecidableEq M] [NeZero D] in
theorem finalRead_bound (a : Client M k D) (q : ℕ)
    (h : a.IsQueryBoundP (fun t => t.isRight = true) q) :
    (checkOutput a).IsQueryBoundP (fun t => t.isRight = true) (q+1) := by
  apply isQueryBoundP_bind h
  intro m _
  simp

def good (c : (Spec M k D).QueryCache) : Prop :=
  ∃ m, c m = some (fun _ => (0 : Fin D))

theorem fresh_hazard (m : M) (c : (Spec M k D).QueryCache)
    (h : ¬ good c) :
    Pr{let u ← ($ᵗ Row k D : ProbComp (Row k D))}[good (c.cacheQuery m u)] ≤ ((D : ℝ≥0∞)^k)⁻¹ := by
  classical
  calc
    _ ≤ Pr{let u ← ($ᵗ Row k D : ProbComp (Row k D))}[u = (fun _ => 0)] := by
      apply prEvent_mono
      intro u hu
      obtain ⟨m', hm⟩ := hu
      by_cases h' : m' = m
      · subst m'
        simpa using hm
      · rw [QueryCache.cacheQuery_of_ne _ _ h'] at hm
        exact (h ⟨m', hm⟩).elim
    _ = _ := by
      rw [SampleableType.prEvent_uniformSample_eq_singleton]
      simp [Row]

/-- The final candidate's row is the unique all-passing row with probability at
    most (q+1)/D^k. The statement includes adaptive output and private randomness. -/
theorem adaptive_row_search (a : Client M k D) (q : ℕ)
    (h : a.IsQueryBoundP (fun t => t.isRight = true) q) :
    Pr{let z ← (simulateQ (unifFwdImpl (Spec M k D) + (Spec M k D).randomOracle)
      (checkOutput a)).run ∅}[z.2 z.1 = some (fun _ => (0 : Fin D))] ≤
      (q+1 : ℝ≥0∞) / (D : ℝ≥0∞)^k := by
  classical
  have hε : ((D : ℝ≥0∞)^k)⁻¹ ≠ ⊤ := by simp [NeZero.ne D]
  have hbad := prEvent_run_le_of_fresh_bound_of_isQueryBoundP
    (spec := Spec M k D) good (by simp [good]) _ hε
    (fun m c hgood _ => fresh_hazard m c hgood) (checkOutput a) (finalRead_bound a q h)
  calc
    _ ≤ Pr{let z ← (simulateQ (unifFwdImpl (Spec M k D) + (Spec M k D).randomOracle)
          (checkOutput a)).run ∅}[good z.2] := by
      apply prEvent_mono
      intro z hz
      exact ⟨z.1, hz⟩
    _ ≤ _ := by simpa [div_eq_mul_inv] using hbad

end
end Introspection.Rows
