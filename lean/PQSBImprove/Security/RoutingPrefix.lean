/- Prefix locality for the value-rereading post router and a fixed-label
virtual scan. Scan replay recovers the actual routing state without requiring
the discarded scan values. Its virtual responses are specified explicitly;
they are not asserted equal to independently sampled rejected signing words.
The scan is used here only for deterministic history provenance, not charged
as an adversarial query or claimed to have an independent distribution. -/
import PQSBImprove.Security.PostRouting

namespace PQSBImprove.Security.RoutingPrefix
open OracleComp OracleSpec LazyDoubleHash PostRouting
open PrivateBlockPrefix

variable {Outer Middle Result : Type} [DecidableEq Outer] [DecidableEq Middle]

def NoOwners (mask : Outer → Bool) (routing : State Outer Middle) : Prop :=
  ∀ middle outer, routing.owner middle = some outer → mask outer = false

theorem advance_no_owners (mask : Outer → Bool) (alpha : Outer → Middle)
    (routing : State Outer Middle) (query : Outer ⊕ Middle)
    (owners : NoOwners mask routing) (free : protectedQuery mask query = false) :
    NoOwners mask (advance alpha routing query) := by
  cases query with
  | inr inner => exact owners
  | inl outer =>
    simp only [advance]
    split
    · exact owners
    · intro middle selected owned
      by_cases same : middle = alpha outer
      · have equal : outer = selected := by simpa only [same, Function.update_self, Option.some.injEq] using owned
        subst selected
        exact free
      · exact owners middle selected (by simpa only [Function.update_of_ne same] using owned)

omit [DecidableEq Outer] [DecidableEq Middle] in
theorem response_same (mask : Outer → Bool) (alpha : Outer → Middle) (beta : Middle → Middle)
    (left right : Outer → Middle) (agree : AgreeOutside mask left right)
    (routing : State Outer Middle) (owners : NoOwners mask routing) (query : Outer ⊕ Middle) :
    response alpha beta left routing query = response alpha beta right routing query := by
  cases query with
  | inl outer => rfl
  | inr inner =>
    simp only [response]
    cases owned : routing.owner inner with
    | none => rfl
    | some outer => simpa only using agree outer (owners inner outer owned)

def observe (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (client : OracleComp (spec Outer Middle) Result) (routing : State Outer Middle) :
    (Result × QueryLog (spec Outer Middle)) × State Outer Middle :=
  evalWithAnswerFn (QueryImpl.ofFn flat) (compile alpha beta client.withQueryLog routing)

@[simp] theorem observe_pure (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (result : Result) (routing : State Outer Middle) :
    observe alpha beta flat (pure result) routing = ((result, []), routing) := rfl

theorem observe_query (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (query : Outer ⊕ Middle) (next : Middle → OracleComp (spec Outer Middle) Result)
    (routing : State Outer Middle) :
    observe alpha beta flat (liftM ((spec Outer Middle).query query) >>= next) routing =
      let value := response alpha beta flat routing query
      let rest := observe alpha beta flat (next value) (advance alpha routing query)
      ((rest.1.1, ⟨query, value⟩ :: rest.1.2), rest.2) := by
  unfold observe
  rw [FlatAgreement.logged_query, compile_query, evalWithAnswerFn_bind, route_eval]
  simp only [compile, simulateQ_map, StateT.run_map, evalWithAnswerFn_map]

def prior (mask : Outer → Bool) (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (client : OracleComp (spec Outer Middle) Result) (routing : State Outer Middle) :
    QueryLog (spec Outer Middle) :=
  PrefixCounting.before mask (observe alpha beta flat client routing).1.2

/-- Equality is of complete raw receipts before the first protected outer
query, not merely equality of labels or owner maps. -/
theorem prior_same (mask : Outer → Bool) (alpha : Outer → Middle) (beta : Middle → Middle)
    (left right : Outer → Middle) (agree : AgreeOutside mask left right)
    (client : OracleComp (spec Outer Middle) Result) (routing : State Outer Middle)
    (owners : NoOwners mask routing) :
    prior mask alpha beta left client routing = prior mask alpha beta right client routing := by
  induction client using OracleComp.inductionOn generalizing routing with
  | pure result => rfl
  | query_bind query next ih =>
    simp only [prior, observe_query, PrefixCounting.before]
    by_cases selected : protectedQuery mask query = true
    · simp only [selected, Bool.not_true, List.takeWhile_cons_of_neg, Bool.false_eq_true, not_false_eq_true]
    · have free : protectedQuery mask query = false := Bool.eq_false_iff.mpr selected
      simp only [free, Bool.not_false, List.takeWhile_cons_of_pos]
      rw [response_same mask alpha beta left right agree routing owners query]
      exact congrArg (List.cons _) (ih _ _ (advance_no_owners mask alpha routing query owners free))

/-- A target absent from the actual raw prephase has no owner in the
retained routing state. This is derived from the chronological execution. -/
theorem fresh_no_owners (mask : Outer → Bool) (alpha : Outer → Middle) (beta : Middle → Middle)
    (flat : Outer → Middle) (client : OracleComp (spec Outer Middle) Result)
    (routing : State Outer Middle) (owners : NoOwners mask routing)
    (free : ∀ entry ∈ (observe alpha beta flat client routing).1.2, protectedQuery mask entry.1 = false) :
    NoOwners mask (observe alpha beta flat client routing).2 := by
  induction client using OracleComp.inductionOn generalizing routing with
  | pure result => exact owners
  | query_bind query next ih =>
    rw [observe_query] at free ⊢
    dsimp only at free ⊢
    have head : protectedQuery mask query = false := free _ (List.mem_cons_self)
    apply ih _ _ (advance_no_owners mask alpha routing query owners head)
    intro entry member
    exact free entry (List.mem_cons_of_mem _ member)

/-- Freshness fixes the complete raw pre-observation, not only its return or
labels. A later schedule chosen from that observation is therefore fixed. -/
theorem fresh_same (mask : Outer → Bool) (alpha : Outer → Middle) (beta : Middle → Middle)
    (left right : Outer → Middle) (agree : AgreeOutside mask left right)
    (client : OracleComp (spec Outer Middle) Result) (routing : State Outer Middle)
    (owners : NoOwners mask routing)
    (free : ∀ entry ∈ (observe alpha beta left client routing).1.2, protectedQuery mask entry.1 = false) :
    observe alpha beta left client routing = observe alpha beta right client routing := by
  induction client using OracleComp.inductionOn generalizing routing with
  | pure result => rfl
  | query_bind query next ih =>
    rw [observe_query] at free
    dsimp only at free
    have head : protectedQuery mask query = false := free _ (List.mem_cons_self)
    have later := ih (response alpha beta left routing query) (advance alpha routing query)
      (advance_no_owners mask alpha routing query owners head)
      (fun entry member => free entry (List.mem_cons_of_mem _ member))
    rw [observe_query, observe_query]
    dsimp only
    rw [← response_same mask alpha beta left right agree routing owners query, later]

/-- Execute a fixed list of raw labels and discard their replies. -/
def scan : List (Outer ⊕ Middle) → OracleComp (spec Outer Middle) Unit
  | [] => pure ()
  | query :: rest => do let _ ← (spec Outer Middle).query query; scan rest

theorem scan_labels (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (labels : List (Outer ⊕ Middle)) (routing : State Outer Middle) :
    (observe alpha beta flat (scan labels) routing).1.2.map Sigma.fst = labels := by
  induction labels generalizing routing with
  | nil => rfl
  | cons query rest ih =>
    rw [scan, observe_query]
    simpa only [List.map_cons] using congrArg (List.cons query) (ih _)

/-- The final routing state depends on the labels and alpha alone. No scan
response array, rejected word cache, or replayed oracle budget is supplied. -/
theorem scan_state (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (labels : List (Outer ⊕ Middle)) (routing : State Outer Middle) :
    (observe alpha beta flat (scan labels) routing).2 = replay alpha routing labels := by
  induction labels generalizing routing with
  | nil => rfl
  | cons query rest ih =>
    rw [scan, observe_query]
    exact ih _

theorem observe_bind {After : Type} (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (client : OracleComp (spec Outer Middle) Result) (next : Result → OracleComp (spec Outer Middle) After)
    (routing : State Outer Middle) :
    observe alpha beta flat (client >>= next) routing =
      let first := observe alpha beta flat client routing
      let second := observe alpha beta flat (next first.1.1) first.2
      ((second.1.1, first.1.2 ++ second.1.2), second.2) := by
  induction client using OracleComp.inductionOn generalizing routing with
  | pure result => simp only [pure_bind, observe_pure, List.nil_append]
  | query_bind query cont ih =>
    rw [bind_assoc, observe_query, observe_query]
    dsimp only
    rw [ih]
    simp only [List.cons_append]

/-- Adding a virtual label replay changes only the prefixed virtual log.
The post return, post raw receipts and final state are precisely those of
the actual post router initialized from the released label-only state. -/
theorem scan_then (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (labels : List (Outer ⊕ Middle)) (post : OracleComp (spec Outer Middle) Result)
    (routing : State Outer Middle) :
    observe alpha beta flat (scan labels >>= fun _ => post) routing =
      let scanned := observe alpha beta flat (scan labels) routing
      let after := observe alpha beta flat post (replay alpha routing labels)
      ((after.1.1, scanned.1.2 ++ after.1.2), after.2) := by
  rw [observe_bind]
  dsimp only
  rw [scan_state]

/-- The virtual scan is a proof-event prefix. This theorem does not charge
its length: it establishes only the exact outside-selected raw history. -/
theorem scan_prefix_same (mask : Outer → Bool) (alpha : Outer → Middle) (beta : Middle → Middle)
    (left right : Outer → Middle) (agree : AgreeOutside mask left right)
    (labels : List (Outer ⊕ Middle)) (post : OracleComp (spec Outer Middle) Result)
    (routing : State Outer Middle) (owners : NoOwners mask routing) :
    prior mask alpha beta left (scan labels >>= fun _ => post) routing =
      prior mask alpha beta right (scan labels >>= fun _ => post) routing :=
  prior_same mask alpha beta left right agree _ routing owners

end PQSBImprove.Security.RoutingPrefix
