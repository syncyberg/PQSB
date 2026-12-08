/- Stop before the first protected block access, including an inner
query already owned by that block at the initial boundary. The stopped
prefix retains actual raw replies, the exact original pending continuation
and the complete label-derived shadow. No initial absence of owners is
required. The result applies after fixing alpha/beta and a pool/target set;
it supplies no independence claim for how those parameters were selected. -/
import PQSBImprove.Security.RestoredPostCache

namespace PQSBImprove.Security.RoutingFirstAccess
open OracleComp OracleSpec LazyDoubleHash DeferredPrivateTables RoutingSafety

section Generic
variable {Outer Middle Result : Type}

/-- An existing owner can reveal a target cell before any new outer query. -/
def protectedRead (mask : Outer → Bool) (shadow : Shadow Outer Middle) : Outer ⊕ Middle → Bool
  | .inl outer => mask outer
  | .inr middle => match shadow.routing.owner middle with
    | none => false | some outer => mask outer

theorem response_same (mask : Outer → Bool) (alpha : Outer → Middle) (beta : Middle → Middle)
    (left right : Outer → Middle) (agree : PrivateBlockPrefix.AgreeOutside mask left right)
    (shadow : Shadow Outer Middle) (query : Outer ⊕ Middle)
    (free : protectedRead mask shadow query = false) :
    PostRouting.response alpha beta left shadow.routing query =
      PostRouting.response alpha beta right shadow.routing query := by
  cases query with
  | inl outer => rfl
  | inr middle =>
    cases owner : shadow.routing.owner middle with
    | none => simp only [PostRouting.response, owner]
    | some outer =>
      simpa only [PostRouting.response, owner] using
        agree outer (by simpa only [protectedRead, owner] using free)

variable [DecidableEq Outer] [DecidableEq Middle]

def handler (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle) :
    QueryImpl (spec Outer Middle) (StateT (Shadow Outer Middle) Id) :=
  ⟨fun query shadow => (PostRouting.response alpha beta flat shadow.routing query, advance alpha shadow query)⟩

abbrev Observation (Outer Middle Result : Type) :=
  (Result × QueryLog (spec Outer Middle)) × Shadow Outer Middle

def observe (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (client : OracleComp (spec Outer Middle) Result) (shadow : Shadow Outer Middle) : Observation Outer Middle Result :=
  (simulateQ (handler alpha beta flat) client.withQueryLog).run shadow

@[simp] theorem observe_pure (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (result : Result) (shadow : Shadow Outer Middle) :
    observe alpha beta flat (pure result) shadow = ((result, []), shadow) := rfl

theorem observe_query (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (query : Outer ⊕ Middle) (next : Middle → OracleComp (spec Outer Middle) Result) (shadow : Shadow Outer Middle) :
    observe alpha beta flat (liftM ((spec Outer Middle).query query) >>= next) shadow =
      let value := PostRouting.response alpha beta flat shadow.routing query
      let tail := observe alpha beta flat (next value) (advance alpha shadow query)
      ((tail.1.1, ⟨query, value⟩ :: tail.1.2), tail.2) := by
  simp only [observe, FlatAgreement.logged_query, simulateQ_bind, simulateQ_spec_query,
    simulateQ_map, StateT.run_bind, StateT.run_map]
  rfl

/-- The complete raw observation and final shadow are those of the actual
full-cache execution under its actual consistency invariant. -/
theorem observe_actual (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (client : OracleComp (spec Outer Middle) Result) (cache : Cache Outer Middle)
    (valid : Consistent alpha beta flat cache) :
    observe alpha beta flat client (capture cache) =
      let actual := PrefixCounting.observation alpha beta flat client cache
      (actual.1, capture actual.2) := by
  induction client using OracleComp.inductionOn generalizing cache with
  | pure result => rfl
  | query_bind query next ih =>
    rw [observe_query, PrefixCounting.observation_query]
    dsimp only
    have value := answer_value alpha beta flat query cache valid
    change ((answer alpha beta flat query).run cache).1 =
      PostRouting.response alpha beta flat (capture cache).routing query at value
    rw [← value, ← answer_shadow alpha beta flat query cache]
    exact congrArg (fun tail => ((tail.1.1, ⟨query, ((answer alpha beta flat query).run cache).1⟩ :: tail.1.2), tail.2))
      (ih _ _ (answer_consistent alpha beta flat query cache valid))

theorem observe_restored (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (client : OracleComp (spec Outer Middle) Result) (shadow : Shadow Outer Middle) :
    observe alpha beta flat client shadow =
      let actual := PrefixCounting.observation alpha beta flat client (RestoredPostCache.restore alpha beta flat shadow)
      (actual.1, capture actual.2) := by
  simpa only [RestoredPostCache.capture_restore] using observe_actual alpha beta flat client
    (RestoredPostCache.restore alpha beta flat shadow) (RestoredPostCache.consistent alpha beta flat shadow)

inductive Remainder (Outer Middle Result : Type)
  | done (result : Result)
  | pending (query : Outer ⊕ Middle) (next : Middle → OracleComp (spec Outer Middle) Result)

structure Cut (Outer Middle Result : Type) where
  log : QueryLog (spec Outer Middle)
  shadow : Shadow Outer Middle
  remainder : Remainder Outer Middle Result

def prepend (entry : Sigma (spec Outer Middle)) (cut : Cut Outer Middle Result) : Cut Outer Middle Result :=
  { cut with log := entry :: cut.log }

def stop (mask : Outer → Bool) (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (client : OracleComp (spec Outer Middle) Result) : Shadow Outer Middle → Cut Outer Middle Result :=
  OracleComp.construct (C := fun _ => Shadow Outer Middle → Cut Outer Middle Result)
    (fun result shadow => ⟨[], shadow, .done result⟩)
    (fun query next rest shadow => if protectedRead mask shadow query then ⟨[], shadow, .pending query next⟩ else
      let value := PostRouting.response alpha beta flat shadow.routing query
      prepend ⟨query, value⟩ (rest value (advance alpha shadow query))) client

@[simp] theorem stop_pure (mask : Outer → Bool) (alpha : Outer → Middle) (beta : Middle → Middle)
    (flat : Outer → Middle) (result : Result) (shadow : Shadow Outer Middle) :
    stop mask alpha beta flat (pure result) shadow = ⟨[], shadow, .done result⟩ := rfl

@[simp] theorem stop_query (mask : Outer → Bool) (alpha : Outer → Middle) (beta : Middle → Middle)
    (flat : Outer → Middle) (query : Outer ⊕ Middle) (next : Middle → OracleComp (spec Outer Middle) Result)
    (shadow : Shadow Outer Middle) :
    stop mask alpha beta flat (liftM ((spec Outer Middle).query query) >>= next) shadow =
      (if protectedRead mask shadow query then ⟨[], shadow, .pending query next⟩ else
        let value := PostRouting.response alpha beta flat shadow.routing query
        prepend ⟨query, value⟩ (stop mask alpha beta flat (next value) (advance alpha shadow query))) := rfl

/-- Full first-read prefix resampling law. It also covers initially owned
protected inner addresses, and keeps the pending query unanswered. -/
theorem stop_same (mask : Outer → Bool) (alpha : Outer → Middle) (beta : Middle → Middle)
    (left right : Outer → Middle) (agree : PrivateBlockPrefix.AgreeOutside mask left right)
    (client : OracleComp (spec Outer Middle) Result) (shadow : Shadow Outer Middle) :
    stop mask alpha beta left client shadow = stop mask alpha beta right client shadow := by
  induction client using OracleComp.inductionOn generalizing shadow with
  | pure result => rfl
  | query_bind query next ih =>
    rw [stop_query, stop_query]
    by_cases selected : protectedRead mask shadow query = true
    · simp only [selected, ite_true]
    · have free := Bool.eq_false_iff.mpr selected
      simp only [free, Bool.false_eq_true, ite_false]
      rw [response_same mask alpha beta left right agree shadow query free, ih]

def addLog (log : QueryLog (spec Outer Middle)) (result : Observation Outer Middle Result) : Observation Outer Middle Result :=
  ((result.1.1, log ++ result.1.2), result.2)

def resume (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (cut : Cut Outer Middle Result) : Observation Outer Middle Result :=
  match cut.remainder with
  | .done result => ((result, cut.log), cut.shadow)
  | .pending query next => addLog cut.log
      (observe alpha beta flat (liftM ((spec Outer Middle).query query) >>= next) cut.shadow)

theorem resume_prepend (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (entry : Sigma (spec Outer Middle)) (cut : Cut Outer Middle Result) :
    resume alpha beta flat (prepend entry cut) = addLog [entry] (resume alpha beta flat cut) := by
  cases cut with
  | mk log shadow rest => cases rest <;> simp only [resume, prepend, addLog,
      List.cons_append, List.nil_append]

/-- The boundary is an actual decomposition of the same client execution.
Its continuation and complete raw observations are not independently chosen. -/
theorem stop_resume (mask : Outer → Bool) (alpha : Outer → Middle) (beta : Middle → Middle)
    (flat : Outer → Middle) (client : OracleComp (spec Outer Middle) Result) (shadow : Shadow Outer Middle) :
    resume alpha beta flat (stop mask alpha beta flat client shadow) = observe alpha beta flat client shadow := by
  induction client using OracleComp.inductionOn generalizing shadow with
  | pure result => rfl
  | query_bind query next ih =>
    rw [stop_query]
    by_cases selected : protectedRead mask shadow query = true
    · simp only [selected, ite_true, resume, addLog, List.nil_append]
    · have free := Bool.eq_false_iff.mpr selected
      simp only [free, Bool.false_eq_true, ite_false, resume_prepend, ih, addLog,
        List.singleton_append]
      rw [observe_query]

def Free (mask : Outer → Bool) (alpha : Outer → Middle) : Shadow Outer Middle → QueryLog (spec Outer Middle) → Prop
  | _, [] => True
  | shadow, entry :: rest => protectedRead mask shadow entry.1 = false ∧ Free mask alpha (advance alpha shadow entry.1) rest

/-- Every recorded prefix call is unprotected at its actual shadow, and
pending means that the very next call is protected at the returned boundary. -/
theorem stop_facts (mask : Outer → Bool) (alpha : Outer → Middle) (beta : Middle → Middle)
    (flat : Outer → Middle) (client : OracleComp (spec Outer Middle) Result) (shadow : Shadow Outer Middle) :
    let cut := stop mask alpha beta flat client shadow
    Free mask alpha shadow cut.log ∧ cut.shadow = RoutingSafety.replay alpha shadow (cut.log.map Sigma.fst) ∧
      (match cut.remainder with | .done _ => True | .pending query _ => protectedRead mask cut.shadow query = true) := by
  induction client using OracleComp.inductionOn generalizing shadow with
  | pure result => exact ⟨trivial, rfl, trivial⟩
  | query_bind query next ih =>
    rw [stop_query]
    by_cases selected : protectedRead mask shadow query = true
    · simp only [selected, ite_true, Free, RoutingSafety.replay, List.map_nil, List.foldl_nil, and_self]
    · have free := Bool.eq_false_iff.mpr selected
      simp only [free, Bool.false_eq_true, ite_false]
      have tail := ih (PostRouting.response alpha beta flat shadow.routing query) (advance alpha shadow query)
      exact ⟨⟨free, tail.1⟩, tail.2.1, tail.2.2⟩

/-- Restored full-cache execution has this exact first-read decomposition;
only final cache values are projected to their retained shadow. -/
theorem restored_cut (mask : Outer → Bool) (alpha : Outer → Middle) (beta : Middle → Middle)
    (flat : Outer → Middle) (client : OracleComp (spec Outer Middle) Result) (shadow : Shadow Outer Middle) :
    resume alpha beta flat (stop mask alpha beta flat client shadow) =
      let actual := PrefixCounting.observation alpha beta flat client (RestoredPostCache.restore alpha beta flat shadow)
      (actual.1, capture actual.2) :=
  (stop_resume mask alpha beta flat client shadow).trans (observe_restored alpha beta flat client shadow)

/-- A pending boundary identifies the exact next original raw query and
its original continuation. In particular, the prefix is not an arbitrary
shorter list selected after seeing the protected answer. -/
theorem pending_run (mask : Outer → Bool) (alpha : Outer → Middle) (beta : Middle → Middle)
    (flat : Outer → Middle) (client : OracleComp (spec Outer Middle) Result) (shadow : Shadow Outer Middle)
    (cut : Cut Outer Middle Result) (stopped : stop mask alpha beta flat client shadow = cut)
    (query : Outer ⊕ Middle) (next : Middle → OracleComp (spec Outer Middle) Result)
    (pending : cut.remainder = .pending query next) :
    observe alpha beta flat client shadow =
      let value := PostRouting.response alpha beta flat cut.shadow.routing query
      let tail := observe alpha beta flat (next value) (advance alpha cut.shadow query)
      ((tail.1.1, cut.log ++ ⟨query, value⟩ :: tail.1.2), tail.2) := by
  rw [← stop_resume mask alpha beta flat client shadow, stopped]
  simp only [resume, pending, observe_query, addLog]

/-- Resampling uses the very same independently sampled original private
tree. This equality does not assert syntactic equality of unused branches
sampled in different experiments. -/
theorem sampled_stop_same [Fintype Middle]
    (mask : Outer → Bool) (alpha : Outer → Middle) (beta : Middle → Middle)
    (left right : Outer → Middle) (agree : PrivateBlockPrefix.AgreeOutside mask left right)
    (client : OracleComp (unifSpec + spec Outer Middle) Result) (shadow : Shadow Outer Middle) :
    (fun tree => stop mask alpha beta left tree shadow) <$> PrivateQueryBound.trees client =
      (fun tree => stop mask alpha beta right tree shadow) <$> PrivateQueryBound.trees client := by
  apply congrArg (fun transform => transform <$> PrivateQueryBound.trees client)
  funext tree
  exact stop_same mask alpha beta left right agree tree shadow

end Generic
end PQSBImprove.Security.RoutingFirstAccess
