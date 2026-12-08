/- Average conditional continuation bounds over exactly the feasible release
fibers. The entire release value is retained, including a possible exhaustion
outcome. No sampler for an impossible fiber and no lower bound on a release
probability is required. The additive error is paid once, not per release. -/
import PQSBImprove.Security.FirstSuccessResidual

namespace PQSBImprove.Security.ConditionalAveraging
open OracleComp OracleSpec
open scoped ENNReal

variable {Source Release : Type}

/-- Partition by the actual returned release. The release type need not be
finite or countable: a terminating uniform computation has finite support. -/
theorem partition (sample : ProbComp Source) (release : Source → Release)
    (event : Source → Prop) :
    Pr{let source ← sample}[event source] =
      ∑' value, Pr{let source ← sample}[release source = value ∧ event source] := by
  classical
  rw [prEvent_eq_tsum_ite]
  have fibers (value : Release) :
      Pr{let source ← sample}[release source = value ∧ event source] =
        ∑' source, if release source = value ∧ event source then
          Pr{let other ← sample}[other = source] else 0 :=
    prEvent_eq_tsum_ite sample _
  simp_rw [fibers]
  rw [tsum_comm]
  apply tsum_congr
  intro source
  symm
  rw [tsum_eq_single (release source)]
  · simp
  · intro value different
    simp [Ne.symm different]

def mixture (sample : ProbComp Source) (release : Source → Release)
    (fresh : Release → ProbComp Prop) : ProbComp Prop :=
  (release <$> sample) >>= fresh

theorem mixture_sum (sample : ProbComp Source) (release : Source → Release)
    (fresh : Release → ProbComp Prop) :
    prEvent (mixture sample release fresh) =
      ∑' value, Pr{let source ← sample}[release source = value] * prEvent (fresh value) := by
  unfold mixture
  rw [prEvent_bind_eq_tsum_prEvent]
  simp only [prEvent_map]

theorem total_mass (sample : ProbComp Source) (release : Source → Release) :
    (∑' value, Pr{let source ← sample}[release source = value]) = 1 := by
  simpa only [prEvent_map] using tsum_prEvent_eq_one (release <$> sample)

/-- Only an actually supported release requires a conditional estimate.
The comparison continuation may observe the full release and its own entire
return/log; it is not restricted to one selected output coordinate. -/
theorem actual_le_fresh (sample : ProbComp Source) (release : Source → Release)
    (event : Source → Prop) (fresh : Release → ProbComp Prop) (error : ℝ≥0∞)
    (conditional : ∀ value ∈ support (release <$> sample),
      Pr{let source ← sample}[release source = value ∧ event source] /
        Pr{let source ← sample}[release source = value] ≤ prEvent (fresh value) + error) :
    Pr{let source ← sample}[event source] ≤ prEvent (mixture sample release fresh) + error := by
  classical
  rw [partition sample release event, mixture_sum]
  have cell (value : Release) :
      Pr{let source ← sample}[release source = value ∧ event source] ≤
        Pr{let source ← sample}[release source = value] * prEvent (fresh value) +
        Pr{let source ← sample}[release source = value] * error := by
    by_cases supported : value ∈ support (release <$> sample)
    · have positive := (mem_support_iff_prEvent_ne_zero (release <$> sample) value).mp supported
      simp only [prEvent_map] at positive
      have bound := (ENNReal.div_le_iff positive (prEvent_ne_top _)).mp (conditional value supported)
      simpa only [add_mul, mul_add, mul_comm] using bound
    · have zero : Pr{let source ← sample}[release source = value] = 0 := by
        have absent := (mem_support_iff_prEvent_ne_zero (release <$> sample) value).not.mp supported
        simpa only [prEvent_map, not_not] using absent
      have cover := prEvent_mono sample (fun source => release source = value ∧ event source)
        (fun source => release source = value) (fun _ occurs => occurs.1)
      simpa only [zero, zero_mul, zero_add] using cover
  refine (tsum_le_tsum cell).trans_eq ?_
  rw [tsum_add, ENNReal.tsum_mul_right, total_mass, one_mul]

/-- The reverse direction uses the same feasible fibers and the same
single additive error. Zero-mass releases contribute exactly zero. -/
theorem fresh_le_actual (sample : ProbComp Source) (release : Source → Release)
    (event : Source → Prop) (fresh : Release → ProbComp Prop) (error : ℝ≥0∞)
    (conditional : ∀ value ∈ support (release <$> sample),
      prEvent (fresh value) ≤
        Pr{let source ← sample}[release source = value ∧ event source] /
          Pr{let source ← sample}[release source = value] + error) :
    prEvent (mixture sample release fresh) ≤ Pr{let source ← sample}[event source] + error := by
  classical
  rw [mixture_sum, partition sample release event]
  have cell (value : Release) :
      Pr{let source ← sample}[release source = value] * prEvent (fresh value) ≤
        Pr{let source ← sample}[release source = value ∧ event source] +
        Pr{let source ← sample}[release source = value] * error := by
    by_cases supported : value ∈ support (release <$> sample)
    · have positive := (mem_support_iff_prEvent_ne_zero (release <$> sample) value).mp supported
      simp only [prEvent_map] at positive
      have bound := mul_le_mul_of_nonneg_left (conditional value supported)
        (show 0 ≤ Pr{let source ← sample}[release source = value] from zero_le)
      rwa [mul_add, ENNReal.mul_div_cancel positive (prEvent_ne_top _)] at bound
    · have zero : Pr{let source ← sample}[release source = value] = 0 := by
        have absent := (mem_support_iff_prEvent_ne_zero (release <$> sample) value).not.mp supported
        simpa only [prEvent_map, not_not] using absent
      simp only [zero, zero_mul, add_zero, zero_le]
  refine (tsum_le_tsum cell).trans_eq ?_
  rw [tsum_add, ENNReal.tsum_mul_right, total_mass, one_mul]

/-- Supported release values come with a literal source witness. This is
what supplies the feasible success or exhaustion branch to the local laws. -/
theorem supported_witness (sample : ProbComp Source) (release : Source → Release)
    (value : Release) (supported : value ∈ support (release <$> sample)) :
    ∃ source ∈ support sample, release source = value := by
  simpa only [support_map, Set.mem_image] using supported

end PQSBImprove.Security.ConditionalAveraging
