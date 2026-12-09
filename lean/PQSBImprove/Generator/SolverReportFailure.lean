/- Deterministic failure events for the finite solver-report scheduler.
With the stated worker coverage and inactive process caps, a difference
from the original first host success entails a real launch-buffer overflow.
These are pointwise implications, not probabilities or native-worker
refinement theorems. The original selected rank and complete host result,
including finite exhaustion, remain in the compared event.

In particular a probability bound must establish its own law for native
hits on the actual nonce cells; neither host-success probability nor
conditioning on an adaptive pre-return supplies that law. -/
module
public import PQSBImprove.Generator.SolverReportSchedule

@[expose] public section
namespace PQSBImprove.Generator.SolverReportFailure
open SolverReportSchedule

variable {Result : Type}

def Overflow (plan : List Launch) : Prop :=
  ∃ launch ∈ plan, capacity < launch.arrivals.length

def Capped (maximum : Nat) (plan : List Launch) : Prop :=
  maximum < (uncapped plan).length

theorem noOverflow_iff (plan : List Launch) :
    ¬ Overflow plan ↔ ∀ launch ∈ plan, launch.arrivals.length ≤ capacity := by
  simp only [Overflow, not_exists, not_and, Nat.not_lt]

/-- Arrival count equals native-hit count only through the explicit
complete arrival permutation. No runtime filtering fact is inferred. -/
theorem overflow_iff_native (nativeHit : Nat → Bool) (plan : List Launch)
    (faithful : ∀ launch ∈ plan, Faithful nativeHit launch) :
    Overflow plan ↔ ∃ launch ∈ plan, capacity < (launch.candidates.filter nativeHit).length := by
  constructor
  · rintro ⟨launch, member, overflow⟩
    exact ⟨launch, member, by simpa only [(faithful launch member).length_eq] using overflow⟩
  · rintro ⟨launch, member, overflow⟩
    exact ⟨launch, member, by simpa only [(faithful launch member).length_eq] using overflow⟩

theorem mismatch_overflow (accept : Nat → Option Result) (nativeHit : Nat → Bool)
    {maximum count : Nat} {plan : List Launch} (ordered : Ordered count plan)
    (valid : ∀ launch ∈ plan, Valid launch)
    (coverage : ∀ launch ∈ plan, Covers nativeHit launch)
    (hostImpliesHit : ∀ rank ∈ List.range count, (accept rank).isSome = true → nativeHit rank = true)
    (inactive : (uncapped plan).length ≤ maximum)
    (different : firstSuccess accept (reports maximum plan) ≠ firstSuccess accept (List.range count)) :
    Overflow plan := by
  by_contra noOverflow
  exact different (first_success_eq_of_noOverflow accept nativeHit ordered valid coverage hostImpliesHit
    ((noOverflow_iff plan).mp noOverflow) inactive)

theorem faithful_mismatch_overflow (accept : Nat → Option Result) (nativeHit : Nat → Bool)
    {maximum count : Nat} {plan : List Launch} (ordered : Ordered count plan)
    (faithful : ∀ launch ∈ plan, Faithful nativeHit launch)
    (hostImpliesHit : ∀ rank ∈ List.range count, (accept rank).isSome = true → nativeHit rank = true)
    (inactive : (uncapped plan).length ≤ maximum)
    (different : firstSuccess accept (reports maximum plan) ≠ firstSuccess accept (List.range count)) :
    Overflow plan :=
  mismatch_overflow accept nativeHit ordered
    (fun launch member => faithful_valid nativeHit launch (launch_nodup ordered member) (faithful launch member))
    (fun launch member => faithful_covers nativeHit launch (faithful launch member)) hostImpliesHit inactive different

/-- If cap inactivity is not available, its separate exception survives. -/
theorem mismatch_failure (accept : Nat → Option Result) (nativeHit : Nat → Bool)
    {maximum count : Nat} {plan : List Launch} (ordered : Ordered count plan)
    (valid : ∀ launch ∈ plan, Valid launch)
    (coverage : ∀ launch ∈ plan, Covers nativeHit launch)
    (hostImpliesHit : ∀ rank ∈ List.range count, (accept rank).isSome = true → nativeHit rank = true)
    (different : firstSuccess accept (reports maximum plan) ≠ firstSuccess accept (List.range count)) :
    Overflow plan ∨ Capped maximum plan := by
  by_cases inactive : (uncapped plan).length ≤ maximum
  · exact Or.inl (mismatch_overflow accept nativeHit ordered valid coverage hostImpliesHit inactive different)
  · exact Or.inr (Nat.lt_of_not_ge inactive)

/-- This all-event inclusion can be averaged under any independently
justified experiment. It does not itself supply that experiment's law. -/
theorem event_transfer (accept : Nat → Option Result) (nativeHit : Nat → Bool)
    {maximum count : Nat} {plan : List Launch} (ordered : Ordered count plan)
    (valid : ∀ launch ∈ plan, Valid launch)
    (coverage : ∀ launch ∈ plan, Covers nativeHit launch)
    (hostImpliesHit : ∀ rank ∈ List.range count, (accept rank).isSome = true → nativeHit rank = true)
    (inactive : (uncapped plan).length ≤ maximum) (event : Option (Nat × Result) → Prop)
    (occurs : event (firstSuccess accept (reports maximum plan))) :
    event (firstSuccess accept (List.range count)) ∨ Overflow plan := by
  by_cases equal : firstSuccess accept (reports maximum plan) = firstSuccess accept (List.range count)
  · exact Or.inl (equal ▸ occurs)
  · exact Or.inr (mismatch_overflow accept nativeHit ordered valid coverage hostImpliesHit inactive equal)

/-- Each new process restarts its cap. Overflow is still a property of a
particular original launch in the same flattened candidate partition. -/
theorem process_mismatch_overflow (accept : Nat → Option Result) (nativeHit : Nat → Bool)
    {maximum count : Nat} {processes : List (List Launch)}
    (ordered : Ordered count processes.flatten)
    (valid : ∀ launch ∈ processes.flatten, Valid launch)
    (coverage : ∀ launch ∈ processes.flatten, Covers nativeHit launch)
    (hostImpliesHit : ∀ rank ∈ List.range count, (accept rank).isSome = true → nativeHit rank = true)
    (inactive : ∀ plan ∈ processes, (uncapped plan).length ≤ maximum)
    (different : firstSuccess accept (processReports maximum processes) ≠ firstSuccess accept (List.range count)) :
    Overflow processes.flatten := by
  by_contra noOverflow
  exact different (process_first_success_eq_of_noOverflow accept nativeHit ordered valid coverage hostImpliesHit
    ((noOverflow_iff processes.flatten).mp noOverflow) inactive)

theorem process_event_transfer (accept : Nat → Option Result) (nativeHit : Nat → Bool)
    {maximum count : Nat} {processes : List (List Launch)}
    (ordered : Ordered count processes.flatten)
    (valid : ∀ launch ∈ processes.flatten, Valid launch)
    (coverage : ∀ launch ∈ processes.flatten, Covers nativeHit launch)
    (hostImpliesHit : ∀ rank ∈ List.range count, (accept rank).isSome = true → nativeHit rank = true)
    (inactive : ∀ plan ∈ processes, (uncapped plan).length ≤ maximum) (event : Option (Nat × Result) → Prop)
    (occurs : event (firstSuccess accept (processReports maximum processes))) :
    event (firstSuccess accept (List.range count)) ∨ Overflow processes.flatten := by
  by_cases equal : firstSuccess accept (processReports maximum processes) = firstSuccess accept (List.range count)
  · exact Or.inl (equal ▸ occurs)
  · exact Or.inr (process_mismatch_overflow accept nativeHit ordered valid coverage hostImpliesHit inactive equal)

end PQSBImprove.Generator.SolverReportFailure
