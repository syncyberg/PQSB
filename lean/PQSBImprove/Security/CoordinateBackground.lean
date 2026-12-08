/- A fixed noncanonical background is read through a pure cache. Fresh
canonical coordinates retain the adaptive raw-window bound; unused random
values at background addresses are never read. This permits the canonical
table/outside-table partition without treating the outside-dependent scan
inputs as independent of a freshly sampled whole flat table. -/
import PQSBImprove.Security.CoordinateWindowGame

namespace PQSBImprove.Security.CoordinateBackground
open OracleComp OracleSpec LazyDoubleHash PostRouting RoutingCoordinatePrefix TypedHashChain Selection
open CoordinateWindowGame
open scoped ENNReal

variable {Outer Before After Value : Type} [DecidableEq Outer]

theorem patched_update (background : Outer → Option Value) (table : Outer → Value)
    (target : Outer) (value : Value) (fresh : background target = none) :
    patched background (Function.update table target value) = Function.update (patched background table) target value := by
  funext query
  by_cases same : query = target
  · simp only [same, patched, fresh, Option.getD_none, Function.update_self]
  · simp only [patched, Function.update_of_ne same]

variable (alpha : Outer → Middle) (beta : Middle → Middle)
    (pre : OracleComp (spec Outer Middle) Before) (initial : State Outer Middle)
    (scanLabels : Before → List (Outer ⊕ Middle)) (scanInputs : Before → List Bytes)
    (release : Before → Outer → Option Middle) (post : Before → OracleComp (spec Outer Middle) After)
    (background : Outer → Option Middle)

def windows (inputBytes : Outer ⊕ Middle → Bytes) (target : Outer) (table : Outer → Middle) : List Bytes :=
  if (background target).isSome then [] else
    CoordinateWindowGame.windows alpha beta pre initial scanLabels scanInputs release post inputBytes target (patched background table)

theorem windows_update (inputBytes : Outer ⊕ Middle → Bytes) (target : Outer)
    (table : Outer → Middle) (value : Middle) :
    windows alpha beta pre initial scanLabels scanInputs release post background inputBytes target (Function.update table target value) =
      windows alpha beta pre initial scanLabels scanInputs release post background inputBytes target table := by
  unfold windows
  cases known : background target with
  | some reply => simp only [Option.isSome_some, ite_true]
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ite_false]
    rw [patched_update background table target value known,
      CoordinateWindowGame.windows_update]

def program := patchProgram background (CoordinateWindowGame.program alpha beta pre initial scanLabels release post)

theorem program_eval (table : Outer → Middle) :
    evalWithAnswerFn (QueryImpl.ofFn table) (program alpha beta pre initial scanLabels release post background) =
      evalWithAnswerFn (QueryImpl.ofFn (patched background table))
        (CoordinateWindowGame.program alpha beta pre initial scanLabels release post) :=
  patch_eval background _ table

theorem program_bound (preQueries postQueries : Nat) (preBound : IsTotalQueryBound pre preQueries)
    (postBound : ∀ before, IsTotalQueryBound (post before) postQueries) :
    IsTotalQueryBound (program alpha beta pre initial scanLabels release post background) (preQueries + postQueries) :=
  patch_bound background _ _ (CoordinateWindowGame.program_bound alpha beta pre initial scanLabels release post
    preQueries postQueries preBound postBound)

def Event (inputBytes : Outer ⊕ Middle → Bytes) (table : Outer → Middle) : Prop :=
  let actual := patched background table
  let before := RoutingPrefix.observe alpha beta actual pre initial
  let start := replay alpha before.2 (scanLabels before.1.1)
  let after := RoutingPrefix.observe alpha beta (patched (release before.1.1) actual) (post before.1.1) start
  ∃ target, background target = none ∧ accessed target alpha initial before.1.2 = false ∧
    release before.1.1 target = none ∧ accessed target alpha start after.1.2 = true ∧
    ∃ input ∈ before.1.2.map (fun entry => inputBytes entry.1) ++ scanInputs before.1.1 ++
      (through target alpha start after.1.2).map inputBytes, (List.ofFn (actual target)).IsInfix input

theorem event_queried (inputBytes : Outer ⊕ Middle → Bytes) (table : Outer → Middle)
    (event : Event alpha beta pre initial scanLabels scanInputs release post background inputBytes table) :
    ∃ query ∈ tableQueryLog (program alpha beta pre initial scanLabels release post background) table,
      FreshCoordinateWindows.Hit [] (windows alpha beta pre initial scanLabels scanInputs release post background inputBytes) query.1 table := by
  obtain ⟨target, backgroundFresh, preFresh, releasedFresh, seen, input, member, embedded⟩ := event
  obtain ⟨value, queried⟩ := CoordinateWindowGame.post_queried alpha beta pre initial scanLabels release post
    (patched background table) target releasedFresh seen
  have actualQuery := patch_log_mem background _ table ⟨target, value⟩ queried backgroundFresh
  refine ⟨⟨target, value⟩, actualQuery, input, ?_, ?_⟩
  · simpa only [windows, backgroundFresh, Option.isSome_none, Bool.false_eq_true, ite_false,
      CoordinateWindowGame.windows, preFresh, releasedFresh, Bool.false_or, List.nil_append] using member
  · simpa only [patched, backgroundFresh, Option.getD_none] using embedded

theorem windows_capacity (inputBytes : Outer ⊕ Middle → Bytes) (byteBound scanCapacity preQueries postQueries : Nat)
    (lengths : ∀ query, (inputBytes query).length ≤ byteBound)
    (scanBound : ∀ before, FreshCoordinateWindows.capacity (scanInputs before) ≤ scanCapacity)
    (preBound : IsTotalQueryBound pre preQueries)
    (postBound : ∀ before, IsTotalQueryBound (post before) postQueries) (target : Outer) (table : Outer → Middle) :
    FreshCoordinateWindows.capacity
      (windows alpha beta pre initial scanLabels scanInputs release post background inputBytes target table) ≤
        scanCapacity + (preQueries + postQueries) * (byteBound + 1 - 32) := by
  unfold windows
  split
  · simp only [FreshCoordinateWindows.capacity, List.map_nil, List.sum_nil]; omega
  · exact CoordinateWindowGame.windows_capacity alpha beta pre initial scanLabels scanInputs release post inputBytes
      byteBound scanCapacity preQueries postQueries lengths scanBound preBound postBound target (patched background table)

variable [Fintype Outer]

theorem probability_bound (inputBytes : Outer ⊕ Middle → Bytes) (byteBound scanCapacity preQueries postQueries : Nat)
    (lengths : ∀ query, (inputBytes query).length ≤ byteBound)
    (scanBound : ∀ before, FreshCoordinateWindows.capacity (scanInputs before) ≤ scanCapacity)
    (preBound : IsTotalQueryBound pre preQueries)
    (postBound : ∀ before, IsTotalQueryBound (post before) postQueries) :
    Pr{let table ← $ᵗ (Outer → Middle)}[
      Event alpha beta pre initial scanLabels scanInputs release post background inputBytes table] ≤
      ((preQueries + postQueries : Nat) : ℝ≥0∞) *
        (((scanCapacity + (preQueries + postQueries) * (byteBound + 1 - 32) : Nat) : ℝ≥0∞) / (2 : ℝ≥0∞)^256) := by
  refine (prEvent_mono _ _ _ (event_queried alpha beta pre initial scanLabels scanInputs release post background inputBytes)).trans ?_
  simpa only [FreshCoordinateWindows.capacity, List.map_nil, List.sum_nil, Nat.zero_add] using
    FreshCoordinateWindows.queried_bound []
      (windows alpha beta pre initial scanLabels scanInputs release post background inputBytes)
      (windows_update alpha beta pre initial scanLabels scanInputs release post background inputBytes)
      (scanCapacity + (preQueries + postQueries) * (byteBound + 1 - 32))
      (windows_capacity alpha beta pre initial scanLabels scanInputs release post background inputBytes byteBound scanCapacity preQueries postQueries
        lengths scanBound preBound postBound)
      (program alpha beta pre initial scanLabels release post background) (preQueries + postQueries)
      (program_bound alpha beta pre initial scanLabels release post background preQueries postQueries preBound postBound)

end PQSBImprove.Security.CoordinateBackground
