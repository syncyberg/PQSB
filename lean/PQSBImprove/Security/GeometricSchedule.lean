/- Finite first-success simulation on a fixed public nonce list.
The simulator uses a public success coin and an independent reply sampler.
If the source rejects no more often than that coin, and its one-draw full
reply law is dominated at the coin's success mass, every released event is
dominated with the same factor. Nonce positions and full replies are kept;
the all-failed outcome is retained as a separate explicit branch. -/
import PQSBImprove.Security.FirstSuccess

namespace PQSBImprove.Security.GeometricSchedule
open OracleComp OracleSpec
open scoped ENNReal

variable {Draw Reply Nonce : Type}

def search (sample : ProbComp Draw) (accept : Draw → Option Reply) : List Nonce → ProbComp (Option (Nonce × Reply))
  | [] => pure none
  | nonce :: rest => do
    let draw ← sample
    match accept draw with
    | some reply => pure (some (nonce, reply))
    | none => search sample accept rest

def simulate (coin : ProbComp Bool) (replies : ProbComp Reply) : List Nonce → ProbComp (Option (Nonce × Reply))
  | [] => pure none
  | nonce :: rest => do
    let succeeds ← coin
    if succeeds then
      let reply ← replies
      pure (some (nonce, reply))
    else simulate coin replies rest

def tableSearch (accept : Draw → Option Reply) {count : Nat} (schedule : Fin count → Nonce)
    (table : Fin count → Draw) : Option (Nonce × Reply) :=
  (List.ofFn fun index => (schedule index, table index)).findSome?
    (fun pair => (accept pair.2).map (fun reply => (pair.1, reply)))

/-- A fixed-order scan of a complete uniform table has the independent
draw law with exactly the same nonce labels and full returned result. -/
theorem table_law [SampleableType Draw] (accept : Draw → Option Reply)
    (count : Nat) (schedule : Fin count → Nonce) (event : Option (Nonce × Reply) → Prop) :
    Pr{let table ← $ᵗ (Fin count → Draw)}[event (tableSearch accept schedule table)] =
      Pr{let result ← search ($ᵗ Draw) accept (List.ofFn schedule)}[event result] := by
  induction count generalizing event with
  | zero =>
    simpa only [tableSearch, List.ofFn_zero, List.findSome?_nil, search,
      map_eq_bind_pure_comp, Function.comp_def, pure_bind] using
      (OracleComp.prEvent_bind_const ($ᵗ (Fin 0 → Draw)) (pure (event none)))
  | succ count induction =>
    rw [← SampleableType.prEvent_uniformSample_pair_of_bijective (FirstSuccess.cons_bijective count)
      (fun table : Fin (count + 1) → Draw => event (tableSearch accept schedule table))]
    simp only [tableSearch, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.findSome?_cons]
    rw [search]
    simp only [prEvent_norm]
    apply OracleComp.prEvent_bind_congr_of_support
    intro draw _
    cases found : accept draw with
    | some reply =>
      simpa only [found, Option.map_some, pure_bind, map_eq_bind_pure_comp, Function.comp_def] using
        (OracleComp.prEvent_bind_const ($ᵗ (Fin count → Draw)) (pure (event (some (schedule 0, reply)))))
    | none =>
      simpa only [found, Option.map_none, Option.orElse_none, tableSearch, prEvent_norm] using
        induction (fun index => schedule index.succ) event

theorem simulate_step (coin : ProbComp Bool) (replies : ProbComp Reply)
    (nonce : Nonce) (rest : List Nonce) (event : Nonce × Reply → Prop) :
    Pr{let result ← simulate coin replies (nonce :: rest)}[FirstSuccess.Picked event result] =
      Pr{let succeeds ← coin}[succeeds = true] * Pr{let reply ← replies}[event (nonce, reply)] +
      Pr{let succeeds ← coin}[succeeds = false] *
        Pr{let result ← simulate coin replies rest}[FirstSuccess.Picked event result] := by
  rw [simulate, prEvent_bind_eq_sum_fintype]
  simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, prEvent_norm, FirstSuccess.Picked]

section Finite
variable [Fintype Draw]

theorem search_step (sample : ProbComp Draw) (accept : Draw → Option Reply)
    (nonce : Nonce) (rest : List Nonce) (event : Nonce × Reply → Prop) :
    Pr{let result ← search sample accept (nonce :: rest)}[FirstSuccess.Picked event result] =
      Pr{let draw ← sample}[FirstSuccess.Picked (fun reply => event (nonce, reply)) (accept draw)] +
      FirstSuccess.failure sample accept *
        Pr{let result ← search sample accept rest}[FirstSuccess.Picked event result] := by
  classical
  rw [search, prEvent_bind_eq_sum_fintype]
  rw [prEvent_eq_tsum_ite sample (fun draw => FirstSuccess.Picked (fun reply => event (nonce, reply)) (accept draw)), tsum_fintype]
  rw [FirstSuccess.failure, prEvent_eq_tsum_ite sample (fun draw => accept draw = none), tsum_fintype]
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro draw _
  cases accepted : accept draw with
  | none => simp [FirstSuccess.Picked]
  | some reply =>
    simp only [Option.some_ne_none, ↓reduceIte, zero_mul, add_zero, FirstSuccess.Picked]
    rw [prEvent_pure]
    by_cases occurs : event (nonce, reply) <;> simp [FirstSuccess.Picked, occurs]

/-- The fixed nonce list incurs no length loss. Only its actual rejected
prefix controls the geometric weight, and it is dominated by the public
coin's rejection mass one step at a time. -/
theorem released_event_le (sample : ProbComp Draw) (accept : Draw → Option Reply)
    (coin : ProbComp Bool) (replies : ProbComp Reply) (factor : ℝ≥0∞)
    (rejection : FirstSuccess.failure sample accept ≤ Pr{let succeeds ← coin}[succeeds = false])
    (oneDraw : ∀ event : Reply → Prop,
      Pr{let draw ← sample}[FirstSuccess.Picked event (accept draw)] ≤
        factor * Pr{let succeeds ← coin}[succeeds = true] * Pr{let reply ← replies}[event reply])
    (schedule : List Nonce) (event : Nonce × Reply → Prop) :
    Pr{let result ← search sample accept schedule}[FirstSuccess.Picked event result] ≤
      factor * Pr{let result ← simulate coin replies schedule}[FirstSuccess.Picked event result] := by
  induction schedule with
  | nil => simp [search, simulate, FirstSuccess.Picked]
  | cons nonce rest induction =>
    rw [search_step, simulate_step]
    calc
      _ ≤ factor * Pr{let succeeds ← coin}[succeeds = true] * Pr{let reply ← replies}[event (nonce, reply)] +
          Pr{let succeeds ← coin}[succeeds = false] *
            (factor * Pr{let result ← simulate coin replies rest}[FirstSuccess.Picked event result]) :=
        add_le_add (oneDraw (fun reply => event (nonce, reply)))
          (mul_le_mul rejection induction zero_le zero_le)
      _ = _ := by ring

/-- Every full-output event is covered by its released portion and the
explicit all-failed branch; exhaustion is never conditioned away. -/
theorem all_event_le (sample : ProbComp Draw) (accept : Draw → Option Reply)
    (coin : ProbComp Bool) (replies : ProbComp Reply) (factor : ℝ≥0∞)
    (rejection : FirstSuccess.failure sample accept ≤ Pr{let succeeds ← coin}[succeeds = false])
    (oneDraw : ∀ event : Reply → Prop,
      Pr{let draw ← sample}[FirstSuccess.Picked event (accept draw)] ≤
        factor * Pr{let succeeds ← coin}[succeeds = true] * Pr{let reply ← replies}[event reply])
    (schedule : List Nonce) (event : Option (Nonce × Reply) → Prop) :
    Pr{let result ← search sample accept schedule}[event result] ≤
      factor * Pr{let result ← simulate coin replies schedule}[
        FirstSuccess.Picked (fun reply => event (some reply)) result] +
      Pr{let result ← search sample accept schedule}[result = none ∧ event none] := by
  have covered := (prEvent_mono (search sample accept schedule) event
    (fun result => FirstSuccess.Picked (fun reply => event (some reply)) result ∨ result = none ∧ event none)
    (fun result occurs => by cases result <;> simp_all [FirstSuccess.Picked])).trans (prEvent_or_le _ _ _)
  exact covered.trans (add_le_add (released_event_le sample accept coin replies factor rejection oneDraw schedule _) le_rfl)

end Finite
end PQSBImprove.Security.GeometricSchedule
