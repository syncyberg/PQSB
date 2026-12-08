/- The first actual flat-coordinate read in the physical router. Outer H1
calls reveal only the fixed alpha value and do not end this prefix. An owned
H2 call does end it, including ownership inherited from the signing scan.
The prefix contains every preceding raw input and the current input, and is
unchanged when the tested coordinate is resampled. -/
import PQSBImprove.Security.RoutingPrefix

namespace PQSBImprove.Security.RoutingCoordinatePrefix
open OracleComp OracleSpec LazyDoubleHash PostRouting

variable {Outer Middle Result : Type} [DecidableEq Outer] [DecidableEq Middle]

def reads (target : Outer) (routing : State Outer Middle) : Outer ⊕ Middle → Bool
  | .inl _ => false
  | .inr middle => decide (routing.owner middle = some target)

omit [DecidableEq Middle] in
theorem response_same (target : Outer) (alpha : Outer → Middle) (beta : Middle → Middle)
    (left right : Outer → Middle) (agree : ∀ outer, outer ≠ target → left outer = right outer)
    (routing : State Outer Middle) (query : Outer ⊕ Middle) (free : reads target routing query = false) :
    response alpha beta left routing query = response alpha beta right routing query := by
  cases query with
  | inl outer => rfl
  | inr middle =>
    cases owned : routing.owner middle with
    | none => simp only [response, owned]
    | some outer =>
      have different : outer ≠ target := by simpa only [reads, owned, Option.some.injEq, decide_eq_false_iff_not] using free
      simpa only [response, owned] using agree outer different

/-- Retain inputs through the first actual owned read of the coordinate. -/
def through (target : Outer) (alpha : Outer → Middle) :
    State Outer Middle → QueryLog (spec Outer Middle) → List (Outer ⊕ Middle)
  | _, [] => []
  | routing, entry :: rest => entry.1 :: if reads target routing entry.1 then [] else
      through target alpha (advance alpha routing entry.1) rest

def accessed (target : Outer) (alpha : Outer → Middle) :
    State Outer Middle → QueryLog (spec Outer Middle) → Bool
  | _, [] => false
  | routing, entry :: rest => reads target routing entry.1 ||
      accessed target alpha (advance alpha routing entry.1) rest

theorem through_length (target : Outer) (alpha : Outer → Middle)
    (routing : State Outer Middle) (log : QueryLog (spec Outer Middle)) :
    (through target alpha routing log).length ≤ log.length := by
  induction log generalizing routing with
  | nil => rfl
  | cons entry rest ih =>
    simp only [through, List.length_cons]
    split
    · simp
    · exact Nat.succ_le_succ (ih _)

theorem through_same (target : Outer) (alpha : Outer → Middle) (beta : Middle → Middle)
    (left right : Outer → Middle) (agree : ∀ outer, outer ≠ target → left outer = right outer)
    (client : OracleComp (spec Outer Middle) Result) (routing : State Outer Middle) :
    through target alpha routing (RoutingPrefix.observe alpha beta left client routing).1.2 =
      through target alpha routing (RoutingPrefix.observe alpha beta right client routing).1.2 := by
  induction client using OracleComp.inductionOn generalizing routing with
  | pure result => rfl
  | query_bind query next ih =>
    simp only [RoutingPrefix.observe_query, through]
    by_cases selected : reads target routing query = true
    · simp only [selected, ite_true]
    · have free := Bool.eq_false_iff.mpr selected
      simp only [free, Bool.false_eq_true, ite_false]
      rw [response_same target alpha beta left right agree routing query free, ih]

theorem accessed_same (target : Outer) (alpha : Outer → Middle) (beta : Middle → Middle)
    (left right : Outer → Middle) (agree : ∀ outer, outer ≠ target → left outer = right outer)
    (client : OracleComp (spec Outer Middle) Result) (routing : State Outer Middle) :
    accessed target alpha routing (RoutingPrefix.observe alpha beta left client routing).1.2 =
      accessed target alpha routing (RoutingPrefix.observe alpha beta right client routing).1.2 := by
  induction client using OracleComp.inductionOn generalizing routing with
  | pure result => rfl
  | query_bind query next ih =>
    simp only [RoutingPrefix.observe_query, accessed]
    by_cases selected : reads target routing query = true
    · simp only [selected, Bool.true_or]
    · have free := Bool.eq_false_iff.mpr selected
      simp only [free, Bool.false_or]
      rw [response_same target alpha beta left right agree routing query free, ih]

/-- No actual coordinate read fixes the complete pre-observation, including
its return and routing state. The initial state may already own the target. -/
theorem fresh_same (target : Outer) (alpha : Outer → Middle) (beta : Middle → Middle)
    (left right : Outer → Middle) (agree : ∀ outer, outer ≠ target → left outer = right outer)
    (client : OracleComp (spec Outer Middle) Result) (routing : State Outer Middle)
    (fresh : accessed target alpha routing (RoutingPrefix.observe alpha beta left client routing).1.2 = false) :
    RoutingPrefix.observe alpha beta left client routing = RoutingPrefix.observe alpha beta right client routing := by
  induction client using OracleComp.inductionOn generalizing routing with
  | pure result => rfl
  | query_bind query next ih =>
    rw [RoutingPrefix.observe_query] at fresh
    have parts := Bool.or_eq_false_iff.mp fresh
    rw [RoutingPrefix.observe_query, RoutingPrefix.observe_query]
    dsimp only
    have value := response_same target alpha beta left right agree routing query parts.1
    rw [← value]
    exact congrArg (fun tail => ((tail.1.1, ⟨query, response alpha beta left routing query⟩ :: tail.1.2), tail.2))
      (ih _ _ parts.2)

def OwnerCompatible (alpha : Outer → Middle) (routing : State Outer Middle) : Prop :=
  ∀ middle outer, routing.owner middle = some outer → alpha outer = middle

theorem compatible_advance (alpha : Outer → Middle) (routing : State Outer Middle)
    (compatible : OwnerCompatible alpha routing) (query : Outer ⊕ Middle) :
    OwnerCompatible alpha (advance alpha routing query) := by
  cases query with
  | inr middle => exact compatible
  | inl outer =>
    simp only [advance]
    split
    · exact compatible
    · intro middle owner owned
      by_cases same : middle = alpha outer
      · have equal : outer = owner := by simpa only [same, Function.update_self, Option.some.injEq] using owned
        subst owner
        exact same.symm
      · exact compatible middle owner (by simpa only [Function.update_of_ne same] using owned)

omit [DecidableEq Middle] in
theorem reads_label (target : Outer) (alpha : Outer → Middle) (routing : State Outer Middle)
    (compatible : OwnerCompatible alpha routing) (query : Outer ⊕ Middle)
    (selected : reads target routing query = true) : query = .inr (alpha target) := by
  cases query with
  | inl outer => simp only [reads, Bool.false_eq_true] at selected
  | inr middle =>
    have owned : routing.owner middle = some target := of_decide_eq_true selected
    exact congrArg Sum.inr (compatible middle target owned).symm

/-- Absence of the target's raw inner address is enough for fresh access;
owner compatibility is preserved even without any global alpha injection. -/
theorem absent_accessed (target : Outer) (alpha : Outer → Middle) (routing : State Outer Middle)
    (compatible : OwnerCompatible alpha routing) (log : QueryLog (spec Outer Middle))
    (absent : ∀ entry ∈ log, entry.1 ≠ .inr (alpha target)) :
    accessed target alpha routing log = false := by
  induction log generalizing routing with
  | nil => rfl
  | cons entry rest ih =>
    have free : reads target routing entry.1 = false := by
      apply Bool.eq_false_iff.mpr
      intro selected
      exact absent entry List.mem_cons_self (reads_label target alpha routing compatible entry.1 selected)
    simp only [accessed, free, Bool.false_or]
    exact ih _ (compatible_advance alpha routing compatible entry.1)
      (fun item member => absent item (List.mem_cons_of_mem _ member))

theorem through_prefix (target : Outer) (alpha : Outer → Middle) (routing : State Outer Middle)
    (before after : QueryLog (spec Outer Middle)) (query : Outer ⊕ Middle) (value : Middle)
    (free : accessed target alpha routing before = false)
    (selected : reads target (replay alpha routing (before.map Sigma.fst)) query = true) :
    through target alpha routing (before ++ ⟨query, value⟩ :: after) = before.map Sigma.fst ++ [query] := by
  induction before generalizing routing with
  | nil => simp only [through, List.nil_append, List.map_nil, replay, List.foldl_nil] at selected ⊢; rw [selected]; rfl
  | cons entry rest ih =>
    have parts := Bool.or_eq_false_iff.mp free
    simp only [List.cons_append, through, parts.1, Bool.false_eq_true, ite_false, List.map_cons]
    exact congrArg (List.cons entry.1) (ih _ parts.2 selected)

theorem observation_length (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (client : OracleComp (spec Outer Middle) Result) (routing : State Outer Middle)
    (queries : Nat) (bounded : IsTotalQueryBound client queries) :
    (RoutingPrefix.observe alpha beta flat client routing).1.2.length ≤ queries := by
  induction client using OracleComp.inductionOn generalizing routing queries with
  | pure result => simp only [RoutingPrefix.observe_pure, List.length_nil]; omega
  | query_bind query next ih =>
    rw [isTotalQueryBound_query_bind_iff] at bounded
    have tail := ih (response alpha beta flat routing query) (advance alpha routing query) (queries - 1)
      (bounded.2 (response alpha beta flat routing query))
    rw [RoutingPrefix.observe_query]
    dsimp only
    rw [List.length_cons]
    omega

/-- The external coordinate transcript is obtained from the actual raw
transcript by retaining precisely owned inner reads, in their original order. -/
def coordinates (alpha : Outer → Middle) :
    State Outer Middle → QueryLog (spec Outer Middle) → QueryLog (Outer →ₒ Middle)
  | _, [] => []
  | routing, entry :: rest =>
    let tail := coordinates alpha (advance alpha routing entry.1) rest
    match entry.1 with
    | .inl _ => tail
    | .inr middle => match routing.owner middle with
      | none => tail
      | some outer => ⟨outer, entry.2⟩ :: tail

theorem compile_log (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (client : OracleComp (spec Outer Middle) Result) (routing : State Outer Middle) :
    tableQueryLog (compile alpha beta client routing) flat =
      coordinates alpha routing (RoutingPrefix.observe alpha beta flat client routing).1.2 := by
  induction client using OracleComp.inductionOn generalizing routing with
  | pure result => rfl
  | query_bind query next ih =>
    rw [compile_query, tableQueryLog_bind, route_eval, RoutingPrefix.observe_query]
    dsimp only
    rw [ih]
    cases query with
    | inl outer => simp only [route, StateT.run, tableQueryLog_pure, List.nil_append, coordinates]
    | inr middle =>
      cases owner : routing.owner middle with
      | none => simp only [route, StateT.run, owner, tableQueryLog_pure, List.nil_append, coordinates]
      | some outer => simp only [route, StateT.run, owner, map_eq_pure_bind,
          tableQueryLog_query_bind, tableQueryLog_pure, coordinates, response, List.singleton_append]

theorem coordinates_append (alpha : Outer → Middle) (routing : State Outer Middle)
    (before after : QueryLog (spec Outer Middle)) :
    coordinates alpha routing (before ++ after) = coordinates alpha routing before ++
      coordinates alpha (replay alpha routing (before.map Sigma.fst)) after := by
  induction before generalizing routing with
  | nil => rfl
  | cons entry rest ih =>
    simp only [List.cons_append, coordinates, List.map_cons, replay, List.foldl_cons]
    rw [ih]
    cases entry with
    | mk query value =>
      cases query with
      | inl outer => rfl
      | inr middle => cases owned : routing.owner middle <;> simp only [owned, List.cons_append, replay]

theorem accessed_iff (target : Outer) (alpha : Outer → Middle) (routing : State Outer Middle)
    (log : QueryLog (spec Outer Middle)) :
    accessed target alpha routing log = true ↔ ∃ value, (⟨target, value⟩ : Sigma (Outer →ₒ Middle)) ∈ coordinates alpha routing log := by
  induction log generalizing routing with
  | nil => simp only [accessed, coordinates, Bool.false_eq_true, List.not_mem_nil, exists_false]
  | cons entry rest ih =>
    cases entry with
    | mk query value =>
      cases query with
      | inl outer => simpa only [accessed, reads, Bool.false_or, coordinates] using ih (advance alpha routing (.inl outer))
      | inr middle =>
        cases owned : routing.owner middle with
        | none => simpa only [accessed, reads, owned, reduceCtorEq, decide_false,
            Bool.false_or, coordinates, advance] using ih routing
        | some outer =>
          simp only [accessed, reads, owned, Option.some.injEq, Bool.or_eq_true, decide_eq_true_eq,
            coordinates, List.mem_cons, Sigma.mk.inj_iff, heq_eq_eq, advance, ih]
          constructor
          · rintro (equal | ⟨reply, present⟩)
            · exact ⟨value, Or.inl ⟨equal.symm, rfl⟩⟩
            · exact ⟨reply, Or.inr present⟩
          · rintro ⟨reply, equal | present⟩
            · exact Or.inl equal.1.symm
            · exact Or.inr ⟨reply, present⟩

/-- The first raw owned read is a real coordinate query of the same
compiled client. No proactive whole-block probe or virtual scan is needed. -/
theorem queried (target : Outer) (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (client : OracleComp (spec Outer Middle) Result) (routing : State Outer Middle)
    (present : accessed target alpha routing (RoutingPrefix.observe alpha beta flat client routing).1.2 = true) :
    ∃ value, (⟨target, value⟩ : Sigma (Outer →ₒ Middle)) ∈ tableQueryLog (compile alpha beta client routing) flat := by
  rw [compile_log]
  exact (accessed_iff target alpha routing _).mp present

end PQSBImprove.Security.RoutingCoordinatePrefix
