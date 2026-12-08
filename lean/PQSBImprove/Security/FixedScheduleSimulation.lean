/- A public request-tree simulator for the literal source construction on
a fixed nonce schedule. Public geometric stopping uses the proved source
success lower rate. The chosen tree is the legal response-only simulator;
its execution retains all eleven replies and the complete word challenge.

The theorem is for a fresh finite uniform word table at a fixed base oracle
and key. Cache exposures and shared physical base/challenge SHA dependence
remain separate composition obligations. -/
import PQSBImprove.Security.SourceRate
import PQSBImprove.Security.GeometricRequests
import Introspection.Script.Step2

namespace PQSBImprove.Security.FixedScheduleSimulation
open OracleComp OracleSpec Introspection.Script TypedHashChain Generator
open SigningWordFibers ConstructionRequests FirstSuccess
open scoped ENNReal

abbrev RequestTree := SimTree UpstreamInput Item Entry Value 11 (GeneralPayload.Payload × WordBlock)

noncomputable def simulator {Nonce : Type} (level : SourceSimulation.Level)
    (schedule : List Nonce) (publicKey : Fin 113 → Item) : ProbComp (Option (Nonce × RequestTree)) :=
  GeometricSchedule.simulate (SigningCoin.coin (SourceSimulation.lengths level))
    (SourceSimulation.simulator level publicKey) schedule

noncomputable def attempt (secrets : ProbComp (Fin 113 → Item)) (level : SourceSimulation.Level)
    (checker : (Fin 113 → Item) → WordBlock → GeneralPayload.Payload → Bool)
    (oracle : UpstreamTable) (key : Key) (words : WordBlock) : Option (GeneralPayload.Payload × WordBlock) :=
  ((SourceSimulation.construction secrets level checker).search oracle key words).map (fun payload => (payload, words))

private theorem picked_option {Reply : Type} (event : Reply → Prop) (value : Option Reply) :
    Picked event value ↔ ∃ output ∈ value, event output := by
  cases value <;> simp [Picked]

theorem attempt_event (secrets : ProbComp (Fin 113 → Item)) (level : SourceSimulation.Level)
    (checker : (Fin 113 → Item) → WordBlock → GeneralPayload.Payload → Bool)
    (oracle : UpstreamTable) (key : Key) (words : WordBlock)
    (event : GeneralPayload.Payload × WordBlock → Prop) :
    Picked event (attempt secrets level checker oracle key words) ↔
      ∃ payload, (SourceSimulation.construction secrets level checker).search oracle key words = some payload ∧ event (payload, words) := by
  unfold attempt
  cases (SourceSimulation.construction secrets level checker).search oracle key words <;> simp [Picked]

theorem one_draw (secrets : ProbComp (Fin 113 → Item)) (level : SourceSimulation.Level)
    (checker : (Fin 113 → Item) → WordBlock → GeneralPayload.Payload → Bool)
    (oracle : UpstreamTable) (key : Key) (event : GeneralPayload.Payload × WordBlock → Prop) :
    Pr{let words ← $ᵗ WordBlock}[Picked event (attempt secrets level checker oracle key words)] ≤
      SigningSimulation.factor * Pr{let succeeds ← SigningCoin.coin (SourceSimulation.lengths level)}[succeeds = true] *
        Pr{let tree ← SourceSimulation.simulator level key.2}[
          Picked event ((SourceSimulation.construction secrets level checker).simOut oracle key tree)] := by
  rw [prEvent_congr _ _ _ (fun words => attempt_event secrets level checker oracle key words event)]
  simp only [picked_option]
  rw [SigningCoin.coin_true _ (SourceSimulation.lengths_valid level) (SourceSimulation.lengths_bounded level)]
  exact SourceRate.source_rate secrets level checker oracle key {result | event result}

private theorem no_release {Draw Reply Nonce : Type} [Fintype Draw]
    (sample : ProbComp Draw) (accept : Draw → Option Reply) (absent : ∀ draw, accept draw = none)
    (schedule : List Nonce) (event : Nonce × Reply → Prop) :
    Pr{let result ← GeometricSchedule.search sample accept schedule}[Picked event result] = 0 := by
  induction schedule with
  | nil => simp [GeometricSchedule.search, Picked]
  | cons nonce rest induction =>
    rw [GeometricSchedule.search_step, induction, mul_zero, add_zero]
    exact prEvent_eq_zero_of_forall_not _ _ (by intro draw; simp [absent draw, Picked])

/-- The public tree sampler receives only the nonce list, level and public
key. Its actual execution, not a hidden-key sampler, dominates every full
released source result. Off-guard release is exactly zero. -/
theorem released_event_le {Nonce : Type}
    (secrets : ProbComp (Fin 113 → Item)) (level : SourceSimulation.Level)
    (checker : (Fin 113 → Item) → WordBlock → GeneralPayload.Payload → Bool)
    (oracle : UpstreamTable) (key : Key) (schedule : List Nonce)
    (event : Nonce × (GeneralPayload.Payload × WordBlock) → Prop) :
    Pr{let result ← GeometricSchedule.search ($ᵗ WordBlock) (attempt secrets level checker oracle key) schedule}[
      Picked event result] ≤
      SigningSimulation.factor * Pr{let offered ← simulator level schedule key.2}[
        Picked event (GeometricRequests.execute ((SourceSimulation.construction secrets level checker).simOut oracle key) offered)] := by
  classical
  by_cases guarded : GuardedSigning.Guard oracle key
  · apply GeometricRequests.tree_event_le ($ᵗ WordBlock) (attempt secrets level checker oracle key)
      (SigningCoin.coin (SourceSimulation.lengths level)) (SourceSimulation.simulator level key.2)
      ((SourceSimulation.construction secrets level checker).simOut oracle key) SigningSimulation.factor
    · simpa only [FirstSuccess.failure, attempt, Option.map_eq_none_iff] using
        SourceRate.source_failure_le secrets level checker oracle key guarded
    · exact one_draw secrets level checker oracle key
  · have absent (words : WordBlock) : attempt secrets level checker oracle key words = none := by
      change ((GuardedSigning.search secrets (SourceSimulation.lengths level) oracle key words).map
        GeneralPayload.embed).map (fun payload => (payload, words)) = none
      rw [GuardedSigning.search_off_guard secrets (SourceSimulation.lengths level) oracle key guarded words]
      rfl
    rw [no_release ($ᵗ WordBlock) (attempt secrets level checker oracle key) absent schedule event]
    exact zero_le

/-- The pure first-success source scan is the literal Construction.rounds
operation with the same nonce, payload and challenge tuple. -/
theorem rounds_eq_tableSearch {Nonce : Type}
    (secrets : ProbComp (Fin 113 → Item)) (level : SourceSimulation.Level)
    (checker : (Fin 113 → Item) → WordBlock → GeneralPayload.Payload → Bool)
    (oracle : UpstreamTable) (key : Key) {count : Nat} (schedule : Fin count → Nonce)
    (table : Fin count → WordBlock) :
    (SourceSimulation.construction secrets level checker).rounds oracle key
      (List.ofFn fun index => (schedule index, table index)) =
      GeometricSchedule.tableSearch (attempt secrets level checker oracle key) schedule table := by
  have scan (pairs : List (Nonce × WordBlock)) :
      (SourceSimulation.construction secrets level checker).rounds oracle key pairs =
        pairs.findSome? (fun pair => (attempt secrets level checker oracle key pair.2).map (fun reply => (pair.1, reply))) := by
    induction pairs with
    | nil => rfl
    | cons pair rest induction =>
      cases found : (SourceSimulation.construction secrets level checker).search oracle key pair.2 <;>
        simp [Construction.rounds, attempt, found, induction]
  exact scan _

/-- Literal fixed-order rounds over a uniform word table, with no random
nonce assumption and no scan-length simulation loss. -/
theorem table_released_event_le {Nonce : Type}
    (secrets : ProbComp (Fin 113 → Item)) (level : SourceSimulation.Level)
    (checker : (Fin 113 → Item) → WordBlock → GeneralPayload.Payload → Bool)
    (oracle : UpstreamTable) (key : Key) (count : Nat) (schedule : Fin count → Nonce)
    (event : Nonce × (GeneralPayload.Payload × WordBlock) → Prop) :
    Pr{let table ← $ᵗ (Fin count → WordBlock)}[
      Picked event ((SourceSimulation.construction secrets level checker).rounds oracle key
        (List.ofFn fun index => (schedule index, table index)))] ≤
      SigningSimulation.factor * Pr{let offered ← simulator level (List.ofFn schedule) key.2}[
        Picked event (GeometricRequests.execute ((SourceSimulation.construction secrets level checker).simOut oracle key) offered)] := by
  simp only [rounds_eq_tableSearch]
  rw [GeometricSchedule.table_law]
  exact released_event_le secrets level checker oracle key _ event

theorem simulator_within {Nonce : Type} (level : SourceSimulation.Level) (schedule : List Nonce)
    (publicKey : Fin 113 → Item) (nonce : Nonce) (tree : RequestTree)
    (member : some (nonce, tree) ∈ support (simulator level schedule publicKey)) : tree.Within 0 :=
  SourceSimulation.simulator_within level publicKey tree
    (GeometricRequests.offered_tree_support _ _ schedule nonce tree member)

theorem simulator_requests {Nonce : Type}
    (secrets : ProbComp (Fin 113 → Item)) (level : SourceSimulation.Level)
    (checker : (Fin 113 → Item) → WordBlock → GeneralPayload.Payload → Bool)
    (oracle : UpstreamTable) (key : Key) (schedule : List Nonce) (nonce : Nonce) (tree : RequestTree)
    (member : some (nonce, tree) ∈ support (simulator level schedule key.2)) :
    ∃ payload words, tree.run (SourceSimulation.construction secrets level checker).base oracle key
      Introspection.Malleable.Requests.empty =
        some ((payload, words), (SourceSimulation.construction secrets level checker).full payload) :=
  (SourceSimulation.simulatable secrets level checker).requests oracle key tree
    (GeometricRequests.offered_tree_support _ _ schedule nonce tree member)

def BaseWin {M R : Type} [DecidableEq M] [DecidableEq R]
    (secrets : ProbComp (Fin 113 → Item)) (level : SourceSimulation.Level)
    (checker : (Fin 113 → Item) → WordBlock → GeneralPayload.Payload → Bool)
    (oracle : UpstreamTable) (key : Key) (table : M × R → WordBlock)
    (adversary : Tree UpstreamInput Item M R WordBlock GeneralPayload.Payload)
    (offered : Option (R × RequestTree)) : Prop :=
  match offered with
  | none => False
  | some (nonce, tree) => Introspection.Malleable.wins (SourceSimulation.construction secrets level checker).base
      oracle key ((SourceSimulation.construction secrets level checker).simTree table nonce tree adversary)

/-- The successful branch of the fixed-schedule simulation is the literal
base-game reduction, using the same public offered nonce and request tree. -/
theorem released_base_bound {M R : Type} [DecidableEq M] [DecidableEq R]
    (secrets : ProbComp (Fin 113 → Item)) (level : SourceSimulation.Level)
    (checker : (Fin 113 → Item) → WordBlock → GeneralPayload.Payload → Bool)
    (oracle : UpstreamTable) (key : Key) (table : M × R → WordBlock)
    (adversary : Tree UpstreamInput Item M R WordBlock GeneralPayload.Payload)
    (count : Nat) (schedule : Fin count → R) :
    Pr{let draws ← $ᵗ (Fin count → WordBlock)}[
      Picked (fun reply => (SourceSimulation.construction secrets level checker).badH oracle table key adversary (some reply))
        ((SourceSimulation.construction secrets level checker).rounds oracle key
          (List.ofFn fun index => (schedule index, draws index)))] ≤
      SigningSimulation.factor * Pr{let offered ← simulator level (List.ofFn schedule) key.2}[
        BaseWin secrets level checker oracle key table adversary offered] := by
  refine (table_released_event_le secrets level checker oracle key count schedule _).trans ?_
  apply mul_le_mul_of_nonneg_left _ zero_le
  apply prEvent_mono_of_support
  intro offered supported wins
  cases offered with
  | none => simp [GeometricRequests.execute, Picked] at wins
  | some pair =>
    obtain ⟨nonce, tree⟩ := pair
    obtain ⟨payload, words, executed⟩ := simulator_requests secrets level checker oracle key
      (List.ofFn schedule) nonce tree supported
    have output : (SourceSimulation.construction secrets level checker).simOut oracle key tree = some (payload, words) := by
      simp only [Construction.simOut, executed, Option.map_some]
    simp only [GeometricRequests.execute, Option.bind_some, output, Option.map_some, Picked] at wins
    exact (SourceSimulation.construction secrets level checker).wins_simTree oracle key table nonce tree adversary
      payload words executed wins

/-- A fixed deterministic schedule has the Step 2 base reduction with the
public geometric tree sampler, no uniform nonce term and no factor T. The
all-failed execution remains the same literal botTree branch. -/
theorem step2 {M R : Type} [DecidableEq M] [DecidableEq R]
    (secrets : ProbComp (Fin 113 → Item)) (level : SourceSimulation.Level)
    (checker : (Fin 113 → Item) → WordBlock → GeneralPayload.Payload → Bool)
    (oracle : UpstreamTable) (key : Key) (table : M × R → WordBlock)
    (adversary : Tree UpstreamInput Item M R WordBlock GeneralPayload.Payload)
    (count : Nat) (schedule : Fin count → R) :
    Pr{let draws ← $ᵗ (Fin count → WordBlock)}[
      (SourceSimulation.construction secrets level checker).badH oracle table key adversary
        ((SourceSimulation.construction secrets level checker).rounds oracle key
          (List.ofFn fun index => (schedule index, draws index)))] ≤
      SigningSimulation.factor * Pr{let offered ← simulator level (List.ofFn schedule) key.2}[
        BaseWin secrets level checker oracle key table adversary offered] +
      prEvent (pure (Introspection.Malleable.wins (SourceSimulation.construction secrets level checker).base oracle key
        ((SourceSimulation.construction secrets level checker).botTree table adversary)) : ProbComp Prop) := by
  let outcome (draws : Fin count → WordBlock) := (SourceSimulation.construction secrets level checker).rounds oracle key
    (List.ofFn fun index => (schedule index, draws index))
  let bad reply := (SourceSimulation.construction secrets level checker).badH oracle table key adversary reply
  have cover (draws : Fin count → WordBlock) : bad (outcome draws) →
      Picked (fun reply => bad (some reply)) (outcome draws) ∨ bad none := by
    cases outcome draws with
    | none => exact fun occurs => Or.inr occurs
    | some reply => exact fun occurs => Or.inl occurs
  have covered := (prEvent_mono ($ᵗ (Fin count → WordBlock)) (fun draws => bad (outcome draws))
    (fun draws => Picked (fun reply => bad (some reply)) (outcome draws) ∨ bad none) cover).trans (prEvent_or_le _ _ _)
  refine covered.trans (add_le_add (released_base_bound secrets level checker oracle key table adversary count schedule) ?_)
  by_cases absent : bad none
  · have wins := (SourceSimulation.construction secrets level checker).wins_botTree oracle key table adversary absent
    have indicator : prEvent (pure (Introspection.Malleable.wins (SourceSimulation.construction secrets level checker).base oracle key
        ((SourceSimulation.construction secrets level checker).botTree table adversary)) : ProbComp Prop) = 1 := by simp [wins]
    rw [indicator]
    exact prEvent_le_one _
  · exact (le_of_eq (prEvent_eq_zero_of_forall_not _ _ (fun _ => absent))).trans zero_le

end PQSBImprove.Security.FixedScheduleSimulation
