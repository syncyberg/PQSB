/- Finite report scheduling for implementation-app/qsb2/solver.py and
solver/search.cu at the pinned upstream revision. A launch retains the
first 256 native hits in arrival order, then sorts those retained indices.
Jobs and launches are ordered, while arrivals within each launch are not.

This mathematical scheduler covers a finite, in-range production prefix.
It preserves the selected original candidate and complete host result.
It does not identify the unbounded source loop with finite exhaustion,
prove native worker/hash/filter correctness, bound overflow probability,
or identify C++/CUDA/Metal/CPython executions with these definitions.
The sufficient no-overflow and worker-coverage hypotheses are explicit.
Batch-rounded reported work is separate from consumed candidate count;
neither is asserted to count all concurrent native work before termination. -/
module
public import PQSBImprove.Sighash.NonceSeparation
public import Mathlib.Data.List.Sort
public import Mathlib.Data.List.Flatten

@[expose] public section
namespace PQSBImprove.Generator.SolverReportSchedule

variable {Result : Type}

/-- Original ranks are ordered first by sequence job, then by locktime. -/
structure Launch where
  candidates : List Nat
  arrivals : List Nat
  deriving DecidableEq, Repr

/-- No rank is omitted, duplicated, or reordered by the finite job/batch
partition itself. The native hit filter is applied separately. -/
def Ordered (count : Nat) (plan : List Launch) : Prop :=
  plan.flatMap Launch.candidates = List.range count

/-- Only actual candidates arrive, at most once each. This says nothing
about their temporal arrival order or their host acceptance. -/
def Valid (launch : Launch) : Prop :=
  launch.arrivals.Nodup ∧ launch.arrivals ⊆ launch.candidates

/-- Native hits are all visited and delivered to the atomic collector.
This is a worker interface, not a theorem about the compiled worker. -/
def Covers (nativeHit : Nat → Bool) (launch : Launch) : Prop :=
  ∀ rank ∈ launch.candidates, nativeHit rank = true → rank ∈ launch.arrivals

/-- A complete native-hit arrival order, with arbitrary parallel order. -/
def Faithful (nativeHit : Nat → Bool) (launch : Launch) : Prop :=
  launch.arrivals.Perm (launch.candidates.filter nativeHit)

def capacity : Nat := 256

/-- The explicit --max-hits argument used by solver.search. -/
def processMaximum : Nat := 2 ^ 30

/-- Sorting occurs after truncation, exactly as in the native host loop. -/
def retained (launch : Launch) : List Nat :=
  (launch.arrivals.take capacity).mergeSort (fun left right => left ≤ right)

def uncapped (plan : List Launch) : List Nat := plan.flatMap retained

/-- The process-wide output cap is separate from the per-launch buffer. -/
def reports (maximum : Nat) (plan : List Launch) : List Nat :=
  (uncapped plan).take maximum

def choose (accept : Nat → Option Result) (rank : Nat) : Option (Nat × Result) :=
  (accept rank).map fun result => (rank, result)

def firstSuccess (accept : Nat → Option Result) (ranks : List Nat) : Option (Nat × Result) :=
  ranks.findSome? (choose accept)

/-- The exact sufficient retention condition concerns host successes,
including tag planning, cap and item checks inside the host callback. -/
def Retains (accept : Nat → Option Result) (maximum count : Nat) (plan : List Launch) : Prop :=
  ∀ rank ∈ List.range count, (accept rank).isSome = true → rank ∈ reports maximum plan

theorem launch_sublist {count : Nat} {plan : List Launch} (ordered : Ordered count plan)
    {launch : Launch} (member : launch ∈ plan) : launch.candidates.Sublist (List.range count) := by
  rw [← ordered]
  simpa using (List.singleton_sublist.mpr member).flatMap Launch.candidates

theorem launch_sorted {count : Nat} {plan : List Launch} (ordered : Ordered count plan)
    {launch : Launch} (member : launch ∈ plan) : launch.candidates.Pairwise (· ≤ ·) :=
  List.pairwise_le_range.sublist (launch_sublist ordered member)

theorem launch_nodup {count : Nat} {plan : List Launch} (ordered : Ordered count plan)
    {launch : Launch} (member : launch ∈ plan) : launch.candidates.Nodup :=
  List.nodup_range.sublist (launch_sublist ordered member)

theorem retained_mem (launch : Launch) (rank : Nat) :
    rank ∈ retained launch ↔ rank ∈ launch.arrivals.take capacity := by
  exact (List.mergeSort_perm _ _).mem_iff

theorem retained_length (launch : Launch) :
    (retained launch).length = min capacity launch.arrivals.length := by
  simp [retained]

theorem retained_sublist (launch : Launch) (valid : Valid launch)
    (ordered : launch.candidates.Pairwise (· ≤ ·)) :
    (retained launch).Sublist launch.candidates := by
  have distinct : (retained launch).Nodup :=
    (List.mergeSort_perm _ _).nodup_iff.mpr valid.1.take
  have subset : retained launch ⊆ launch.candidates := by
    intro rank member
    exact valid.2 (List.mem_of_mem_take ((retained_mem launch rank).mp member))
  exact List.sublist_of_subperm_of_pairwise (List.subperm_of_subset distinct subset)
    (List.pairwise_mergeSort' (· ≤ ·) _) ordered

theorem reports_sublist {count : Nat} {plan : List Launch} (ordered : Ordered count plan)
    (valid : ∀ launch ∈ plan, Valid launch) (maximum : Nat) :
    (reports maximum plan).Sublist (List.range count) := by
  have contained : (uncapped plan).Sublist (List.range count) := by
    rw [← ordered]
    exact List.Sublist.flatMap_right plan fun launch member =>
      retained_sublist launch (valid launch member) (launch_sorted ordered member)
  exact (List.take_sublist maximum _).trans contained

/-- Deleting only rejected candidates preserves the selected original
rank and its entire result. No equality of visited lists is asserted. -/
theorem firstSuccess_sublist (accept : Nat → Option Result) {kept full : List Nat}
    (sublist : kept.Sublist full)
    (distinct : full.Nodup)
    (coverage : ∀ rank ∈ full, (accept rank).isSome = true → rank ∈ kept) :
    firstSuccess accept kept = firstSuccess accept full := by
  induction sublist with
  | slnil => rfl
  | @cons kept full rank sublist ih =>
      have rejected : accept rank = none := by
        cases found : accept rank with
        | none => rfl
        | some result =>
            have member := coverage rank (by simp) (by simp [found])
            have earlier := sublist.subset member
            exact False.elim ((List.nodup_cons.mp distinct).1 earlier)
      simp only [firstSuccess, List.findSome?_cons, choose, rejected, Option.map_none]
      exact ih (List.nodup_cons.mp distinct).2 (fun rank member => coverage rank (by simp [member]))
  | @cons_cons kept full rank sublist ih =>
      cases found : accept rank with
      | none =>
          simp only [firstSuccess, List.findSome?_cons, choose, found, Option.map_none]
          apply ih (List.nodup_cons.mp distinct).2
          intro candidate member success
          have present := coverage candidate (by simp [member]) success
          rcases List.mem_cons.mp present with same | present
          · subst candidate; simp [found] at success
          · exact present
      | some result => simp [firstSuccess, choose, found]

theorem first_success_eq (accept : Nat → Option Result) {maximum count : Nat} {plan : List Launch}
    (ordered : Ordered count plan) (valid : ∀ launch ∈ plan, Valid launch)
    (retention : Retains accept maximum count plan) :
    firstSuccess accept (reports maximum plan) = firstSuccess accept (List.range count) :=
  firstSuccess_sublist accept (reports_sublist ordered valid maximum) List.nodup_range retention

theorem faithful_valid (nativeHit : Nat → Bool) (launch : Launch)
    (distinct : launch.candidates.Nodup) (faithful : Faithful nativeHit launch) : Valid launch := by
  refine ⟨faithful.nodup_iff.mpr (distinct.filter nativeHit), ?_⟩
  intro rank member
  exact (List.mem_filter.mp (faithful.mem_iff.mp member)).1

theorem faithful_covers (nativeHit : Nat → Bool) (launch : Launch)
    (faithful : Faithful nativeHit launch) : Covers nativeHit launch := by
  intro rank member hit
  exact faithful.mem_iff.mpr (List.mem_filter.mpr ⟨member, hit⟩)

/-- Without overflow, sorting the arbitrary complete arrival permutation
recovers the original ordered native-hit filter exactly. -/
theorem retained_eq_filter (nativeHit : Nat → Bool) (launch : Launch)
    (ordered : launch.candidates.Pairwise (· ≤ ·))
    (faithful : Faithful nativeHit launch) (noOverflow : launch.arrivals.length ≤ capacity) :
    retained launch = launch.candidates.filter nativeHit := by
  unfold retained
  rw [List.take_of_length_le noOverflow]
  exact List.Perm.eq_of_pairwise' (List.pairwise_mergeSort' (· ≤ ·) _)
    (ordered.filter nativeHit) ((List.mergeSort_perm _ _).trans faithful)

theorem reports_eq_uncapped {maximum : Nat} {plan : List Launch}
    (inactive : (uncapped plan).length ≤ maximum) : reports maximum plan = uncapped plan :=
  List.take_of_length_le inactive

/-- Native-worker completeness and no overflow are distinct obligations.
False-positive native reports may be rejected by the host without loss. -/
theorem retains_of_noOverflow (accept : Nat → Option Result) (nativeHit : Nat → Bool)
    {maximum count : Nat} {plan : List Launch} (ordered : Ordered count plan)
    (workerCoverage : ∀ launch ∈ plan, Covers nativeHit launch)
    (hostImpliesHit : ∀ rank ∈ List.range count, (accept rank).isSome = true → nativeHit rank = true)
    (noOverflow : ∀ launch ∈ plan, launch.arrivals.length ≤ capacity)
    (inactive : (uncapped plan).length ≤ maximum) : Retains accept maximum count plan := by
  intro rank member accepted
  have hit := hostImpliesHit rank member accepted
  rw [← ordered] at member
  obtain ⟨launch, present, member⟩ := List.mem_flatMap.mp member
  have arrives := workerCoverage launch present rank member hit
  rw [reports_eq_uncapped inactive]
  apply List.mem_flatMap.mpr
  refine ⟨launch, present, (retained_mem launch rank).mpr ?_⟩
  simpa only [List.take_of_length_le (noOverflow launch present)] using arrives

theorem first_success_eq_of_noOverflow (accept : Nat → Option Result) (nativeHit : Nat → Bool)
    {maximum count : Nat} {plan : List Launch} (ordered : Ordered count plan)
    (valid : ∀ launch ∈ plan, Valid launch)
    (workerCoverage : ∀ launch ∈ plan, Covers nativeHit launch)
    (hostImpliesHit : ∀ rank ∈ List.range count, (accept rank).isSome = true → nativeHit rank = true)
    (noOverflow : ∀ launch ∈ plan, launch.arrivals.length ≤ capacity)
    (inactive : (uncapped plan).length ≤ maximum) :
    firstSuccess accept (reports maximum plan) = firstSuccess accept (List.range count) :=
  first_success_eq accept ordered valid
    (retains_of_noOverflow accept nativeHit ordered workerCoverage hostImpliesHit noOverflow inactive)

/-- The complete native arrival specification is sufficient; its
permutation is not required to follow nonce order. -/
theorem first_success_eq_of_faithful (accept : Nat → Option Result) (nativeHit : Nat → Bool)
    {maximum count : Nat} {plan : List Launch} (ordered : Ordered count plan)
    (faithful : ∀ launch ∈ plan, Faithful nativeHit launch)
    (hostImpliesHit : ∀ rank ∈ List.range count, (accept rank).isSome = true → nativeHit rank = true)
    (noOverflow : ∀ launch ∈ plan, launch.arrivals.length ≤ capacity)
    (inactive : (uncapped plan).length ≤ maximum) :
    firstSuccess accept (reports maximum plan) = firstSuccess accept (List.range count) :=
  first_success_eq_of_noOverflow accept nativeHit ordered
    (fun launch member => faithful_valid nativeHit launch (launch_nodup ordered member) (faithful launch member))
    (fun launch member => faithful_covers nativeHit launch (faithful launch member))
    hostImpliesHit noOverflow inactive

/-- A new native process resets its output cap. This finite sequence of
processes does not assert termination of source search's outer while loop. -/
def processReports (maximum : Nat) (processes : List (List Launch)) : List Nat :=
  processes.flatMap (reports maximum)

theorem processReports_sublist {count maximum : Nat} {processes : List (List Launch)}
    (ordered : Ordered count processes.flatten)
    (valid : ∀ launch ∈ processes.flatten, Valid launch) :
    (processReports maximum processes).Sublist (List.range count) := by
  rw [← ordered]
  change (processes.flatMap (reports maximum)).Sublist _
  rw [← List.flatMap_id, List.flatMap_assoc]
  apply List.Sublist.flatMap_right
  intro plan present
  apply (List.take_sublist maximum (uncapped plan)).trans
  apply List.Sublist.flatMap_right
  intro launch member
  have included : launch ∈ processes.flatten := List.mem_flatten.mpr ⟨plan, present, member⟩
  exact retained_sublist launch (valid launch included) (launch_sorted ordered included)

theorem process_first_success_eq (accept : Nat → Option Result)
    {count maximum : Nat} {processes : List (List Launch)}
    (ordered : Ordered count processes.flatten)
    (valid : ∀ launch ∈ processes.flatten, Valid launch)
    (retention : ∀ rank ∈ List.range count, (accept rank).isSome = true →
      rank ∈ processReports maximum processes) :
    firstSuccess accept (processReports maximum processes) = firstSuccess accept (List.range count) :=
  firstSuccess_sublist accept (processReports_sublist ordered valid) List.nodup_range retention

/-- Complete ordered processes compose with their separate output caps.
Native misses and buffer overflow are not silently removed. -/
theorem process_first_success_eq_of_noOverflow (accept : Nat → Option Result) (nativeHit : Nat → Bool)
    {count maximum : Nat} {processes : List (List Launch)}
    (ordered : Ordered count processes.flatten)
    (valid : ∀ launch ∈ processes.flatten, Valid launch)
    (workerCoverage : ∀ launch ∈ processes.flatten, Covers nativeHit launch)
    (hostImpliesHit : ∀ rank ∈ List.range count, (accept rank).isSome = true → nativeHit rank = true)
    (noOverflow : ∀ launch ∈ processes.flatten, launch.arrivals.length ≤ capacity)
    (inactive : ∀ plan ∈ processes, (uncapped plan).length ≤ maximum) :
    firstSuccess accept (processReports maximum processes) = firstSuccess accept (List.range count) := by
  apply process_first_success_eq accept ordered valid
  intro rank member accepted
  have hit := hostImpliesHit rank member accepted
  rw [← ordered] at member
  obtain ⟨launch, included, member⟩ := List.mem_flatMap.mp member
  obtain ⟨plan, present, launchMem⟩ := List.mem_flatten.mp included
  have arrives := workerCoverage launch (List.mem_flatten.mpr ⟨plan, present, launchMem⟩) rank member hit
  apply List.mem_flatMap.mpr
  refine ⟨plan, present, ?_⟩
  rw [reports_eq_uncapped (inactive plan present)]
  apply List.mem_flatMap.mpr
  refine ⟨launch, launchMem, (retained_mem launch rank).mpr ?_⟩
  simpa only [List.take_of_length_le (noOverflow launch
    (List.mem_flatten.mpr ⟨plan, present, launchMem⟩))] using arrives

theorem uncapped_length_le (plan : List Launch) : (uncapped plan).length ≤ plan.length * capacity := by
  induction plan with
  | nil => simp [uncapped]
  | cons launch rest ih =>
      have bounded : (retained launch).length ≤ capacity := by
        rw [retained_length]
        exact Nat.min_le_left _ _
      simp only [uncapped, List.flatMap_cons, List.length_append] at *
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

/-- A sufficient cap check that does not need any success probability. -/
theorem cap_inactive_of_launch_count {maximum : Nat} {plan : List Launch}
    (enough : plan.length * capacity ≤ maximum) : (uncapped plan).length ≤ maximum :=
  (uncapped_length_le plan).trans enough

theorem reported_in_range {count : Nat} {plan : List Launch} (ordered : Ordered count plan)
    (valid : ∀ launch ∈ plan, Valid launch) {maximum rank : Nat}
    (member : rank ∈ reports maximum plan) : rank < count :=
  List.mem_range.mp ((reports_sublist ordered valid maximum).subset member)

/-- The rank coordinate of a finite prefix, before any native report
filtering. The actual production domain excludes counters at least 2^31. -/
def productionAttempt {count : Nat} (bounded : count ≤ Sighash.NonceSchedule.count)
    (rank : Fin count) : Sighash.NonceSchedule.Attempt := ⟨rank.val, rank.isLt.trans_le bounded⟩

theorem production_fields {count : Nat} (bounded : count ≤ Sighash.NonceSchedule.count)
    (rank : Fin count) :
    (Sighash.NonceSchedule.sequence (productionAttempt bounded rank)).toNat =
        2 ^ 31 + (1 + rank.val / Sighash.NonceSchedule.locktimeCount) ∧
      (Sighash.NonceSchedule.locktime (productionAttempt bounded rank)).toNat =
        Sighash.NonceSchedule.locktimeStart + rank.val % Sighash.NonceSchedule.locktimeCount := by
  exact ⟨Sighash.NonceSchedule.sequence_value _, Sighash.NonceSchedule.locktime_value _⟩

/-- Sorting ranks is exactly lexicographic job/locktime sorting. -/
theorem rank_lt_iff_lex (left right : Nat) : left < right ↔
    left / Sighash.NonceSchedule.locktimeCount < right / Sighash.NonceSchedule.locktimeCount ∨
      (left / Sighash.NonceSchedule.locktimeCount = right / Sighash.NonceSchedule.locktimeCount ∧
        left % Sighash.NonceSchedule.locktimeCount < right % Sighash.NonceSchedule.locktimeCount) := by
  simp only [Sighash.NonceSchedule.locktimeCount]
  omega

/-- Reported work rounds up to the end of the selected launch inside its
job. This is not the number of host callbacks or consumed candidates. -/
def roundedWithin (jobSize batchSize position : Nat) : Nat :=
  min jobSize ((position / batchSize + 1) * batchSize)

theorem roundedWithin_bounds {jobSize batchSize position : Nat}
    (positive : 0 < batchSize) (inRange : position < jobSize) :
    position + 1 ≤ roundedWithin jobSize batchSize position ∧
      roundedWithin jobSize batchSize position ≤ jobSize ∧
      roundedWithin jobSize batchSize position ≤ position + batchSize := by
  have division := Nat.mod_add_div position batchSize
  have remainder := Nat.mod_lt position positive
  rw [Nat.mul_comm batchSize] at division
  have upper : (position / batchSize + 1) * batchSize ≤ position + batchSize := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have lower : position + 1 ≤ (position / batchSize + 1) * batchSize := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  exact ⟨Nat.le_min.mpr ⟨by omega, lower⟩, Nat.min_le_left _ _, (Nat.min_le_right _ _).trans upper⟩

def reportedWork (jobSize batchSize job position : Nat) : Nat :=
  job * jobSize + roundedWithin jobSize batchSize position

theorem reportedWork_bounds {jobSize batchSize job position : Nat}
    (positive : 0 < batchSize) (inRange : position < jobSize) :
    job * jobSize + position + 1 ≤ reportedWork jobSize batchSize job position ∧
      reportedWork jobSize batchSize job position ≤ (job + 1) * jobSize ∧
      reportedWork jobSize batchSize job position ≤ job * jobSize + position + batchSize := by
  have bounds := roundedWithin_bounds positive inRange
  simp only [reportedWork, Nat.add_mul, Nat.one_mul]
  omega

end PQSBImprove.Generator.SolverReportSchedule
