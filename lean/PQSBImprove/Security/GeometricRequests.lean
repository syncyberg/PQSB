/- Geometric selection of a public request tree, followed by its actual
possibly partial execution. The selected nonce and all returned data remain
in the event. The sampler itself receives only public inputs; the execution
map may use the fixed base oracle/key when the experiment is evaluated. -/
import PQSBImprove.Security.GeometricSchedule

namespace PQSBImprove.Security.GeometricRequests
open OracleComp OracleSpec FirstSuccess
open scoped ENNReal

variable {Draw Tree Reply Nonce : Type}

def simulatePartial (coin : ProbComp Bool) (replies : ProbComp (Option Reply)) :
    List Nonce → ProbComp (Option (Nonce × Reply))
  | [] => pure none
  | nonce :: rest => do
    let succeeds ← coin
    if succeeds then
      let reply ← replies
      pure (reply.map (fun value => (nonce, value)))
    else simulatePartial coin replies rest

def execute (observe : Tree → Option Reply) (offered : Option (Nonce × Tree)) : Option (Nonce × Reply) :=
  offered.bind fun pair => (observe pair.2).map (fun reply => (pair.1, reply))

theorem partial_step (coin : ProbComp Bool) (replies : ProbComp (Option Reply))
    (nonce : Nonce) (rest : List Nonce) (event : Nonce × Reply → Prop) :
    Pr{let result ← simulatePartial coin replies (nonce :: rest)}[Picked event result] =
      Pr{let succeeds ← coin}[succeeds = true] *
        Pr{let reply ← replies}[Picked (fun value => event (nonce, value)) reply] +
      Pr{let succeeds ← coin}[succeeds = false] *
        Pr{let result ← simulatePartial coin replies rest}[Picked event result] := by
  have mapped : ∀ reply : Option Reply,
      Picked event (reply.map fun value => (nonce, value)) ↔ Picked (fun value => event (nonce, value)) reply := by
    intro reply
    cases reply <;> rfl
  rw [simulatePartial, prEvent_bind_eq_sum_fintype]
  simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, prEvent_norm, mapped]

/-- Sampling a public request tree and then executing it has exactly the
partial-reply geometric law; no secret data enters the tree distribution. -/
theorem execution_law (coin : ProbComp Bool) (trees : ProbComp Tree) (observe : Tree → Option Reply)
    (schedule : List Nonce) :
    (execute observe <$> GeometricSchedule.simulate coin trees schedule) =
      simulatePartial coin (observe <$> trees) schedule := by
  induction schedule with
  | nil => simp [GeometricSchedule.simulate, simulatePartial, execute]
  | cons nonce rest induction =>
    simp only [GeometricSchedule.simulate, simulatePartial, map_bind]
    apply bind_congr
    intro succeeds
    cases succeeds with
    | false => simpa only [Bool.false_eq_true, ↓reduceIte] using induction
    | true => simp only [↓reduceIte, map_bind, map_pure, bind_map_left, execute, Option.bind_some]

/-- Every offered tree is drawn from the original public tree sampler;
geometric stopping adds no requests or base-oracle queries. -/
theorem offered_tree_support (coin : ProbComp Bool) (trees : ProbComp Tree) (schedule : List Nonce)
    (nonce : Nonce) (tree : Tree)
    (member : some (nonce, tree) ∈ support (GeometricSchedule.simulate coin trees schedule)) :
    tree ∈ support trees := by
  induction schedule with
  | nil => simp [GeometricSchedule.simulate] at member
  | cons first rest induction =>
    obtain ⟨succeeds, _, selected⟩ := mem_support_bind_peel coin _ member
    cases succeeds with
    | false => exact induction selected
    | true =>
      obtain ⟨original, supported, returned⟩ := mem_support_bind_peel trees _ selected
      simp only [mem_support_pure_iff, Option.some.injEq, Prod.mk.injEq] at returned
      rcases returned with ⟨rfl, rfl⟩
      exact supported

section Finite
variable [Fintype Draw]

theorem released_event_le (sample : ProbComp Draw) (accept : Draw → Option Reply)
    (coin : ProbComp Bool) (replies : ProbComp (Option Reply)) (factor : ℝ≥0∞)
    (rejection : FirstSuccess.failure sample accept ≤ Pr{let succeeds ← coin}[succeeds = false])
    (oneDraw : ∀ event : Reply → Prop,
      Pr{let draw ← sample}[Picked event (accept draw)] ≤
        factor * Pr{let succeeds ← coin}[succeeds = true] * Pr{let reply ← replies}[Picked event reply])
    (schedule : List Nonce) (event : Nonce × Reply → Prop) :
    Pr{let result ← GeometricSchedule.search sample accept schedule}[Picked event result] ≤
      factor * Pr{let result ← simulatePartial coin replies schedule}[Picked event result] := by
  induction schedule with
  | nil => simp [GeometricSchedule.search, simulatePartial, Picked]
  | cons nonce rest induction =>
    rw [GeometricSchedule.search_step, partial_step]
    calc
      _ ≤ factor * Pr{let succeeds ← coin}[succeeds = true] *
          Pr{let reply ← replies}[Picked (fun value => event (nonce, value)) reply] +
          Pr{let succeeds ← coin}[succeeds = false] *
            (factor * Pr{let result ← simulatePartial coin replies rest}[Picked event result]) :=
        add_le_add (oneDraw (fun reply => event (nonce, reply)))
          (mul_le_mul rejection induction zero_le zero_le)
      _ = _ := by ring

/-- Full released-event domination by publicly sampled trees executed with
their literal response map, retaining their chosen deterministic nonce. -/
theorem tree_event_le (sample : ProbComp Draw) (accept : Draw → Option Reply)
    (coin : ProbComp Bool) (trees : ProbComp Tree) (observe : Tree → Option Reply) (factor : ℝ≥0∞)
    (rejection : FirstSuccess.failure sample accept ≤ Pr{let succeeds ← coin}[succeeds = false])
    (oneDraw : ∀ event : Reply → Prop,
      Pr{let draw ← sample}[Picked event (accept draw)] ≤
        factor * Pr{let succeeds ← coin}[succeeds = true] * Pr{let tree ← trees}[Picked event (observe tree)])
    (schedule : List Nonce) (event : Nonce × Reply → Prop) :
    Pr{let result ← GeometricSchedule.search sample accept schedule}[Picked event result] ≤
      factor * Pr{let offered ← GeometricSchedule.simulate coin trees schedule}[Picked event (execute observe offered)] := by
  have law := congrArg
    (fun sample : ProbComp (Option (Nonce × Reply)) => Pr{let result ← sample}[Picked event result])
    (execution_law coin trees observe schedule)
  simp only [prEvent_map] at law
  rw [law]
  apply released_event_le sample accept coin (observe <$> trees) factor rejection
  intro event
  simpa only [prEvent_map] using oneDraw event

end Finite
end PQSBImprove.Security.GeometricRequests
