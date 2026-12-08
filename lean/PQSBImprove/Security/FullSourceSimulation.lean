/- Lift the actual guarded source construction and its public request tree
to the full finite byte-oracle interface. Only honest query labels are
embedded; arbitrary adversary byte queries remain available. The search,
payload, full challenge, actual replies, and simulation factor are unchanged.
This is a deterministic interface refinement, with no independence claim
between base SHA queries and transaction challenge programs. -/
import PQSBImprove.Security.FixedScheduleSimulation
import PQSBImprove.Security.SharedChallengeReduction

namespace PQSBImprove.Security.FullSourceSimulation
open OracleComp OracleSpec Introspection.Script TypedHashChain ByteOracleDomains
open Generator SigningWordFibers ConstructionRequests
open scoped ENNReal

def query {bound : Nat} (enough : 520 ≤ bound) : UpstreamInput → FullInput bound
  | .inl item => .inl (widen enough item)
  | .inr (depth, item) => .inr (depth, widen enough item)

def restrict {bound : Nat} (enough : 520 ≤ bound) (oracle : FullInput bound → Item) : UpstreamTable :=
  fun input => oracle (query enough input)

theorem restricted {bound : Nat} (enough : 520 ≤ bound) (oracle : FullInput bound → Item) :
    (fun input => oracle ((ByteOracleDomains.queryEquiv bound enough).symm (.inl input))) =
      restrict enough oracle := by
  funext input
  cases input <;> rfl

variable {K P N S W G A : Type} {count : Nat}

theorem full_sign {bound : Nat} (enough : 520 ≤ bound)
    (scheme : Introspection.Malleable.Scheme UpstreamInput Item K P N S count)
    (oracle : FullInput bound → Item) :
    (fullScheme bound enough scheme).sign oracle = scheme.sign (restrict enough oracle) := by
  change scheme.sign (fun input => oracle ((ByteOracleDomains.queryEquiv bound enough).symm (.inl input))) = _
  rw [restricted]

theorem full_allowed {bound : Nat} (enough : 520 ≤ bound)
    (scheme : Introspection.Malleable.Scheme UpstreamInput Item K P N S count) :
    (fullScheme bound enough scheme).allowed = scheme.allowed := rfl

theorem full_pk {bound : Nat} (enough : 520 ≤ bound)
    (scheme : Introspection.Malleable.Scheme UpstreamInput Item K P N S count) :
    (fullScheme bound enough scheme).pk = scheme.pk := rfl

def liftConstruction {bound : Nat} (enough : 520 ≤ bound)
    (source : Construction UpstreamInput Item K P N S count W G) :
    Construction (FullInput bound) Item K P N S count W G where
  base := fullScheme bound enough source.base
  search oracle := source.search (restrict enough oracle)
  baseOf := source.baseOf
  check := source.check
  search_sign oracle key word payload found := by
    simpa only [fullScheme, OracleDomains.relabelScheme, OracleDomains.extend, restricted] using
      source.search_sign (restrict enough oracle) key word payload found

def liftTree {bound : Nat} (enough : 520 ≤ bound) :
    SimTree UpstreamInput Item N S count A → SimTree (FullInput bound) Item N S count A
  | .done output => .done output
  | .query input next => .query (query enough input) (fun value => liftTree enough (next value))
  | .request index selection next => .request index selection (fun value => liftTree enough (next value))

theorem liftTree_within {bound : Nat} (enough : 520 ≤ bound)
    (tree : SimTree UpstreamInput Item N S count A) (queries : Nat) (bounded : tree.Within queries) :
    (liftTree enough tree).Within queries := by
  induction bounded with
  | done output queries => exact .done _ _
  | query input next queries children ih => exact .query _ _ _ ih
  | request index selection next queries children ih => exact .request _ _ _ _ ih

theorem run_liftTree {bound : Nat} (enough : 520 ≤ bound)
    (scheme : Introspection.Malleable.Scheme UpstreamInput Item K P N S count)
    (oracle : FullInput bound → Item) (key : K) (tree : SimTree UpstreamInput Item N S count A)
    (requests : Introspection.Malleable.Requests N S count) :
    (liftTree enough tree).run (fullScheme bound enough scheme) oracle key requests =
      tree.run scheme (restrict enough oracle) key requests := by
  induction tree generalizing requests with
  | done output => rfl
  | query input next ih => exact ih _ _
  | request index selection next ih =>
    simp only [liftTree, SimTree.run, full_sign, full_allowed]
    split <;> first | exact ih _ _ | rfl

theorem simOut_liftTree {bound : Nat} (enough : 520 ≤ bound)
    (source : Construction UpstreamInput Item K P N S count W G) (oracle : FullInput bound → Item)
    (key : K) (tree : SimTree UpstreamInput Item N S count (G × W)) :
    (liftConstruction enough source).simOut oracle key (liftTree enough tree) =
      source.simOut (restrict enough oracle) key tree := by
  simp only [Construction.simOut, liftConstruction, run_liftTree]

theorem rounds_lift {bound : Nat} {Nonce : Type} (enough : 520 ≤ bound)
    (source : Construction UpstreamInput Item K P N S count W G) (oracle : FullInput bound → Item)
    (key : K) (rounds : List (Nonce × W)) :
    (liftConstruction enough source).rounds oracle key rounds =
      source.rounds (restrict enough oracle) key rounds := by
  induction rounds with
  | nil => rfl
  | cons round rest ih =>
    simp only [Construction.rounds, liftConstruction]
    split <;> first | exact ih | rfl

def liftSimulator {bound : Nat} (enough : 520 ≤ bound)
    (simulator : Simulator UpstreamInput Item P N S count G W) :
    Simulator (FullInput bound) Item P N S count G W :=
  fun publicKey => liftTree enough <$> simulator publicKey

theorem lift_simulatable {bound : Nat} [SampleableType W] (enough : 520 ≤ bound)
    (source : Construction UpstreamInput Item K P N S count W G)
    (simulator : Simulator UpstreamInput Item P N S count G W) (factor : ℝ≥0∞)
    (valid : source.Simulatable simulator factor) :
    (liftConstruction enough source).Simulatable (liftSimulator enough simulator) factor := by
  constructor
  · intro oracle key tree present
    simp only [liftSimulator, support_map] at present
    obtain ⟨original, supported, rfl⟩ := (Set.mem_image _ _ _).mp present
    obtain ⟨payload, word, ran⟩ := valid.requests (restrict enough oracle) key original supported
    exact ⟨payload, word, (run_liftTree enough source.base oracle key original _).trans ran⟩
  · intro oracle key event
    simp only [liftSimulator, prEvent_map]
    simp only [simOut_liftTree]
    exact valid.dominates (restrict enough oracle) key event

noncomputable def construction {bound : Nat} (enough : 520 ≤ bound)
    (secrets : ProbComp (Fin 113 → Item)) (level : SourceSimulation.Level)
    (checker : (Fin 113 → Item) → WordBlock → GeneralPayload.Payload → Bool) :=
  liftConstruction enough (SourceSimulation.construction secrets level checker)

noncomputable def simulator {bound : Nat} (enough : 520 ≤ bound) (level : SourceSimulation.Level) :=
  liftSimulator enough (SourceSimulation.simulator level)

theorem base_eq {bound : Nat} (enough : 520 ≤ bound) (secrets : ProbComp (Fin 113 → Item))
    (level : SourceSimulation.Level)
    (checker : (Fin 113 → Item) → WordBlock → GeneralPayload.Payload → Bool) :
    (construction enough secrets level checker).base = fullScheme bound enough (ConstructionRequests.base secrets) := rfl

theorem honest_base_eq {bound : Nat} (enough : 520 ≤ bound)
    (permutations : ProbComp (Equiv.Perm KeyMaterial.Cell)) (level : SourceSimulation.Level)
    (checker : (Fin 113 → Item) → WordBlock → GeneralPayload.Payload → Bool) :
    (construction enough (KeySampling.idealSecrets permutations) level checker).base =
      fullScheme bound enough (ByteChainSecurity.honestScheme ChainAdapter.allowed permutations
        ChainAdapter.admissible (by decide : 0 < 11)) := rfl

theorem simulatable {bound : Nat} (enough : 520 ≤ bound) (secrets : ProbComp (Fin 113 → Item))
    (level : SourceSimulation.Level)
    (checker : (Fin 113 → Item) → WordBlock → GeneralPayload.Payload → Bool) :
    (construction enough secrets level checker).Simulatable (simulator enough level) SigningSimulation.factor :=
  lift_simulatable enough _ _ _ (SourceSimulation.simulatable secrets level checker)

theorem simulator_within {bound : Nat} (enough : 520 ≤ bound) (level : SourceSimulation.Level)
    (publicKey : Fin 113 → Item) (tree : SimTree (FullInput bound) Item Entry Value 11
      (GeneralPayload.Payload × WordBlock)) (present : tree ∈ support (simulator enough level publicKey)) :
    tree.Within 0 := by
  simp only [simulator, liftSimulator, support_map] at present
  obtain ⟨original, supported, rfl⟩ := (Set.mem_image _ _ _).mp present
  exact liftTree_within enough original 0 (SourceSimulation.simulator_within level publicKey original supported)

noncomputable def offered {bound : Nat} {Nonce : Type} (enough : 520 ≤ bound)
    (level : SourceSimulation.Level) (schedule : List Nonce) (publicKey : Fin 113 → Item) :
    ProbComp (Option (Nonce × SimTree (FullInput bound) Item Entry Value 11
      (GeneralPayload.Payload × WordBlock))) :=
  (fun choice => choice.map (fun pair => (pair.1, liftTree enough pair.2))) <$>
    FixedScheduleSimulation.simulator level schedule publicKey

theorem offered_within {bound : Nat} {Nonce : Type} (enough : 520 ≤ bound)
    (level : SourceSimulation.Level) (schedule : List Nonce) (publicKey : Fin 113 → Item)
    (nonce : Nonce) (tree : SimTree (FullInput bound) Item Entry Value 11 (GeneralPayload.Payload × WordBlock))
    (present : some (nonce, tree) ∈ support (offered enough level schedule publicKey)) : tree.Within 0 := by
  simp only [offered, support_map] at present
  obtain ⟨original, supported, equal⟩ := (Set.mem_image _ _ _).mp present
  cases original with
  | none => cases equal
  | some pair =>
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at equal
    rcases equal with ⟨rfl, rfl⟩
    exact liftTree_within enough pair.2 0 (FixedScheduleSimulation.simulator_within level schedule publicKey pair.1 pair.2 supported)

theorem offered_requests {bound : Nat} {Nonce : Type} (enough : 520 ≤ bound)
    (secrets : ProbComp (Fin 113 → Item)) (level : SourceSimulation.Level)
    (checker : (Fin 113 → Item) → WordBlock → GeneralPayload.Payload → Bool)
    (oracle : FullInput bound → Item) (key : Key) (schedule : List Nonce)
    (nonce : Nonce) (tree : SimTree (FullInput bound) Item Entry Value 11 (GeneralPayload.Payload × WordBlock))
    (present : some (nonce, tree) ∈ support (offered enough level schedule key.2)) :
    ∃ payload word, tree.run (construction enough secrets level checker).base oracle key
        Introspection.Malleable.Requests.empty =
      some ((payload, word), (construction enough secrets level checker).full payload) := by
  simp only [offered, support_map] at present
  obtain ⟨original, supported, equal⟩ := (Set.mem_image _ _ _).mp present
  cases original with
  | none => cases equal
  | some pair =>
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at equal
    rcases equal with ⟨rfl, rfl⟩
    obtain ⟨payload, word, ran⟩ := FixedScheduleSimulation.simulator_requests secrets level checker
      (restrict enough oracle) key schedule pair.1 pair.2 supported
    exact ⟨payload, word, (run_liftTree enough _ oracle key pair.2 _).trans ran⟩

theorem table_released_event_le {bound : Nat} {Nonce : Type} (enough : 520 ≤ bound)
    (secrets : ProbComp (Fin 113 → Item)) (level : SourceSimulation.Level)
    (checker : (Fin 113 → Item) → WordBlock → GeneralPayload.Payload → Bool)
    (oracle : FullInput bound → Item) (key : Key) (rounds : Nat) (schedule : Fin rounds → Nonce)
    (event : Nonce × (GeneralPayload.Payload × WordBlock) → Prop) :
    Pr{let words ← $ᵗ (Fin rounds → WordBlock)}[
      FirstSuccess.Picked event ((construction enough secrets level checker).rounds oracle key
        (List.ofFn fun index => (schedule index, words index)))] ≤
      SigningSimulation.factor * Pr{let choice ← offered enough level (List.ofFn schedule) key.2}[
        FirstSuccess.Picked event (GeometricRequests.execute
          ((construction enough secrets level checker).simOut oracle key) choice)] := by
  have execution (choice : Option (Nonce × FixedScheduleSimulation.RequestTree)) :
      GeometricRequests.execute ((construction enough secrets level checker).simOut oracle key)
        (choice.map fun pair => (pair.1, liftTree enough pair.2)) =
      GeometricRequests.execute ((SourceSimulation.construction secrets level checker).simOut
        (restrict enough oracle) key) choice := by
    cases choice with
    | none => rfl
    | some pair => simp only [Option.map_some, GeometricRequests.execute, Option.bind_some,
        construction, simOut_liftTree]
  simp only [offered, prEvent_map]
  simp_rw [execution]
  simp only [construction, rounds_lift]
  exact FixedScheduleSimulation.table_released_event_le secrets level checker (restrict enough oracle) key rounds schedule event

end PQSBImprove.Security.FullSourceSimulation
