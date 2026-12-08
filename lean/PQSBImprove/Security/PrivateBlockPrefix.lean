/- The actual pre-block execution is invariant when only that block's flat
answers are replaced, after alpha and beta have been fixed. Stopping retains
all observed coin/raw replies, the exact boundary cache and the original
pending continuation. No oracle-dependent pool or protected set is treated
as fixed: such a setup-locality theorem must precede specialization. -/
import PQSBImprove.Security.DeferredPrivateTables

namespace PQSBImprove.Security.PrivateBlockPrefix
open OracleComp OracleSpec LazyDoubleHash DeferredPrivateTables

variable {Outer Middle Result : Type} [DecidableEq Outer] [DecidableEq Middle]

def protectedQuery (targetMask : Outer → Bool) : Outer ⊕ Middle → Bool :=
  Sum.elim targetMask (fun _ => false)

def NoOwners (targetMask : Outer → Bool) (cache : Cache Outer Middle) : Prop :=
  ∀ middle outer, cache.owner middle = some outer → targetMask outer = false

def AgreeOutside (targetMask : Outer → Bool) (left right : Outer → Middle) : Prop :=
  ∀ outer, targetMask outer = false → left outer = right outer

omit [DecidableEq Outer] [DecidableEq Middle] in
theorem empty_no_owners (targetMask : Outer → Bool) : NoOwners targetMask (empty Outer Middle) := by
  intro middle outer impossible
  cases impossible

/-- Even inner queries cannot observe the protected flat cells before any
of their outer addresses acquires an owner. No cache-goodness premise occurs. -/
theorem step_same (targetMask : Outer → Bool) (alpha : Outer → Middle) (beta : Middle → Middle)
    (left right : Outer → Middle) (agree : AgreeOutside targetMask left right)
    (query : Outer ⊕ Middle) (cache : Cache Outer Middle) (owners : NoOwners targetMask cache) :
    (answer alpha beta left query).run cache = (answer alpha beta right query).run cache := by
  cases query with
  | inl outer => rfl
  | inr middle =>
    change (match cache.owner middle with
      | none => match cache.second middle with
        | some value => (value, cache) | none => (beta middle, recordSecond cache middle (beta middle))
      | some outer => match cache.flat outer with
        | some value => (value, cache) | none => (left outer, recordSecond cache middle (left outer))) = _
    cases owner : cache.owner middle with
    | none => simp only [answer, StateT.run, owner]; rfl
    | some outer =>
      have same := agree outer (owners middle outer owner)
      simp only [answer, StateT.run, owner, same]; rfl

/-- A query outside the protected outer set cannot introduce an owner from
that set, irrespective of collisions or an already-set failure flag. -/
theorem step_no_owners (targetMask : Outer → Bool) (alpha : Outer → Middle) (beta : Middle → Middle)
    (flat : Outer → Middle) (query : Outer ⊕ Middle) (cache : Cache Outer Middle)
    (owners : NoOwners targetMask cache) (free : protectedQuery targetMask query = false) :
    NoOwners targetMask ((answer alpha beta flat query).run cache).2 := by
  cases query with
  | inr middle =>
    intro value outer assigned
    rw [answer_second_owner] at assigned
    exact owners value outer assigned
  | inl input =>
    change NoOwners targetMask (match cache.first input with
      | some value => (value, cache) | none => (alpha input, recordFirst cache input (alpha input))).2
    cases cache.first input with
    | some value => exact owners
    | none =>
      intro middle outer assigned
      by_cases same : middle = alpha input
      · subst middle
        have equal : input = outer := by
          simpa only [recordFirst, Function.update_self, Option.some.injEq] using assigned
        subst outer
        exact free
      · exact owners middle outer (by simpa only [recordFirst, Function.update_of_ne same] using assigned)

abbrev clientSpec (Outer Middle : Type) := unifSpec + spec Outer Middle
abbrev Client (Outer Middle Result : Type) := OracleComp (clientSpec Outer Middle) Result

/-- The complete original continuation is retained at the stopping query. -/
inductive Remainder (Outer Middle Result : Type)
  | done (result : Result)
  | pending (query : Outer ⊕ Middle) (next : Middle → Client Outer Middle Result)

structure Cut (Outer Middle Result : Type) where
  log : QueryLog (clientSpec Outer Middle)
  cache : Cache Outer Middle
  remainder : Remainder Outer Middle Result

def prepend (entry : Sigma (clientSpec Outer Middle)) (cut : Cut Outer Middle Result) :
    Cut Outer Middle Result := { cut with log := entry :: cut.log }

/-- Original private draws are executed in place; only the protected raw
query itself and its future continuation are deferred. -/
def stop (targetMask : Outer → Bool) (alpha : Outer → Middle) (beta : Middle → Middle)
    (flat : Outer → Middle) (client : Client Outer Middle Result) :
    Cache Outer Middle → ProbComp (Cut Outer Middle Result) :=
  OracleComp.construct (C := fun _ => Cache Outer Middle → ProbComp (Cut Outer Middle Result))
    (fun result cache => pure ⟨[], cache, .done result⟩)
    (fun query next rest cache => match query with
      | .inl coin => do
          let value ← unifSpec.query coin
          prepend ⟨.inl coin, value⟩ <$> rest value cache
      | .inr input =>
          if protectedQuery targetMask input then pure ⟨[], cache, .pending input next⟩
          else
            let result := (answer alpha beta flat input).run cache
            prepend ⟨.inr input, result.1⟩ <$> rest result.1 result.2) client

@[simp] theorem stop_pure (targetMask : Outer → Bool) (alpha : Outer → Middle) (beta : Middle → Middle)
    (flat : Outer → Middle) (result : Result) (cache : Cache Outer Middle) :
    stop targetMask alpha beta flat (pure result) cache = pure ⟨[], cache, .done result⟩ := rfl

@[simp] theorem stop_coin (targetMask : Outer → Bool) (alpha : Outer → Middle) (beta : Middle → Middle)
    (flat : Outer → Middle) (coin : unifSpec.Domain)
    (next : unifSpec coin → Client Outer Middle Result) (cache : Cache Outer Middle) :
    stop targetMask alpha beta flat (liftM ((clientSpec Outer Middle).query (.inl coin)) >>= next) cache =
      (do let value ← unifSpec.query coin
          prepend ⟨.inl coin, value⟩ <$> stop targetMask alpha beta flat (next value) cache) := rfl

@[simp] theorem stop_raw (targetMask : Outer → Bool) (alpha : Outer → Middle) (beta : Middle → Middle)
    (flat : Outer → Middle) (input : Outer ⊕ Middle)
    (next : Middle → Client Outer Middle Result) (cache : Cache Outer Middle) :
    stop targetMask alpha beta flat (liftM ((clientSpec Outer Middle).query (.inr input)) >>= next) cache =
      (if protectedQuery targetMask input then pure ⟨[], cache, .pending input next⟩ else
        let result := (answer alpha beta flat input).run cache
        prepend ⟨.inr input, result.1⟩ <$> stop targetMask alpha beta flat (next result.1) result.2) := rfl

/-- Exact equality of the stopped computation, including the original coin
observations, raw prefix, boundary cache and pending continuation. -/
theorem stop_same (targetMask : Outer → Bool) (alpha : Outer → Middle) (beta : Middle → Middle)
    (left right : Outer → Middle) (agree : AgreeOutside targetMask left right)
    (client : Client Outer Middle Result) (cache : Cache Outer Middle) (owners : NoOwners targetMask cache) :
    stop targetMask alpha beta left client cache = stop targetMask alpha beta right client cache := by
  induction client using OracleComp.inductionOn generalizing cache with
  | pure result => rfl
  | query_bind query next ih =>
    cases query with
    | inl coin =>
      simp only [stop_coin]
      congr 1
      funext value
      rw [ih value cache owners]
    | inr input =>
      rw [stop_raw, stop_raw]
      by_cases selected : protectedQuery targetMask input = true
      · simp only [selected, ite_true]
      · have free : protectedQuery targetMask input = false := Bool.eq_false_iff.mpr selected
        simp only [free, Bool.false_eq_true, ite_false]
        rw [step_same targetMask alpha beta left right agree input cache owners]
        rw [ih _ _ (step_no_owners targetMask alpha beta right input cache owners free)]

/-- Empty-cache first access is determined by the outside table, alpha,
beta and the same private coins, with no prior-cache assumption. -/
theorem first_block_same (targetMask : Outer → Bool) (alpha : Outer → Middle) (beta : Middle → Middle)
    (left right : Outer → Middle) (agree : AgreeOutside targetMask left right)
    (client : Client Outer Middle Result) :
    stop targetMask alpha beta left client (empty Outer Middle) =
      stop targetMask alpha beta right client (empty Outer Middle) :=
  stop_same targetMask alpha beta left right agree client _ (empty_no_owners targetMask)

abbrev Observation (Outer Middle Result : Type) :=
  (Result × QueryLog (clientSpec Outer Middle)) × Cache Outer Middle

def addLog (priorLog : QueryLog (clientSpec Outer Middle)) (result : Observation Outer Middle Result) :
    Observation Outer Middle Result := ((result.1.1, priorLog ++ result.1.2), result.2)

def fullRun (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (client : Client Outer Middle Result) (cache : Cache Outer Middle) :
    ProbComp (Observation Outer Middle Result) :=
  (simulateQ (withCoins (tableAnswer alpha beta flat)) client.withQueryLog).run cache

def resume (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (cut : Cut Outer Middle Result) : ProbComp (Observation Outer Middle Result) :=
  match cut.remainder with
  | .done result => pure ((result, cut.log), cut.cache)
  | .pending query next => addLog cut.log <$>
      fullRun alpha beta flat (liftM ((clientSpec Outer Middle).query (.inr query)) >>= next) cut.cache

theorem resume_prepend (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (entry : Sigma (clientSpec Outer Middle)) (cut : Cut Outer Middle Result) :
    resume alpha beta flat (prepend entry cut) = addLog [entry] <$> resume alpha beta flat cut := by
  cases cut with
  | mk log cache remainder =>
    cases remainder <;>
      simp only [resume, prepend, map_pure, Functor.map_map, addLog,
        List.cons_append, List.nil_append]; rfl

theorem fullRun_pure (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (result : Result) (cache : Cache Outer Middle) :
    fullRun alpha beta flat (pure result) cache = pure ((result, []), cache) := rfl

theorem fullRun_coin (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (coin : unifSpec.Domain) (next : unifSpec coin → Client Outer Middle Result) (cache : Cache Outer Middle) :
    fullRun alpha beta flat (liftM ((clientSpec Outer Middle).query (.inl coin)) >>= next) cache =
      (do let value ← unifSpec.query coin
          addLog [⟨.inl coin, value⟩] <$> fullRun alpha beta flat (next value) cache) := by
  simp only [fullRun, withQueryLog_bind, withQueryLog_query, simulateQ_bind, simulateQ_spec_query,
    simulateQ_map, StateT.run_bind, StateT.run_map, withCoins, QueryImpl.add_apply_inl,
    QueryImpl.liftTarget_apply_run, bind_assoc, pure_bind, List.singleton_append]
  rfl

theorem fullRun_raw (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (query : Outer ⊕ Middle) (next : Middle → Client Outer Middle Result) (cache : Cache Outer Middle) :
    fullRun alpha beta flat (liftM ((clientSpec Outer Middle).query (.inr query)) >>= next) cache =
      let result := (answer alpha beta flat query).run cache
      addLog [⟨.inr query, result.1⟩] <$> fullRun alpha beta flat (next result.1) result.2 := by
  simp only [fullRun, withQueryLog_bind, withQueryLog_query, simulateQ_bind, simulateQ_spec_query,
    simulateQ_map, StateT.run_bind, StateT.run_map, withCoins, QueryImpl.add_apply_inr]
  simp only [tableAnswer, StateT.run, pure_bind]
  rfl

/-- Resuming the saved original continuation yields the exact original full
execution, including its complete private/raw log and final cache. Stopping
is therefore an actual prefix decomposition, not a separately chosen witness. -/
theorem stop_resume (targetMask : Outer → Bool) (alpha : Outer → Middle) (beta : Middle → Middle)
    (flat : Outer → Middle) (client : Client Outer Middle Result) (cache : Cache Outer Middle) :
    (stop targetMask alpha beta flat client cache >>= resume alpha beta flat) =
      fullRun alpha beta flat client cache := by
  induction client using OracleComp.inductionOn generalizing cache with
  | pure result => rfl
  | query_bind query next ih =>
    cases query with
    | inl coin =>
      rw [stop_coin, fullRun_coin]
      simp only [bind_assoc, map_eq_bind_pure_comp, Function.comp_def, pure_bind, resume_prepend]
      congr 1
      funext value
      rw [← bind_assoc, ih value cache]
    | inr query =>
      rw [stop_raw]
      by_cases selected : protectedQuery targetMask query = true
      · simp only [selected, ite_true, pure_bind, resume]
        have emptyAdd : addLog (Outer := Outer) (Middle := Middle) (Result := Result) [] = id := by
          funext result; cases result; rfl
        rw [emptyAdd, id_map]
      · have free := Bool.eq_false_iff.mpr selected
        simp only [free, Bool.false_eq_true, ite_false, map_eq_bind_pure_comp,
          Function.comp_def, bind_assoc, pure_bind, resume_prepend]
        rw [← bind_assoc, ih]
        simpa only [map_eq_bind_pure_comp, Function.comp_def] using
          (fullRun_raw alpha beta flat query next cache).symm

def PrefixFree (targetMask : Outer → Bool) (log : QueryLog (clientSpec Outer Middle)) : Prop :=
  ∀ query ∈ log, match query.1 with | .inl _ => True | .inr input => protectedQuery targetMask input = false

/-- The returned raw prefix excludes every protected outer query; a pending
continuation starts at one such query, rather than an arbitrary early stop. -/
theorem stop_facts (targetMask : Outer → Bool) (alpha : Outer → Middle) (beta : Middle → Middle)
    (flat : Outer → Middle) (client : Client Outer Middle Result) (cache : Cache Outer Middle)
    (owners : NoOwners targetMask cache) (cut : Cut Outer Middle Result)
    (execution : cut ∈ support (stop targetMask alpha beta flat client cache)) :
    PrefixFree targetMask cut.log ∧ NoOwners targetMask cut.cache ∧
      (match cut.remainder with | .done _ => True | .pending query _ => protectedQuery targetMask query = true) := by
  induction client using OracleComp.inductionOn generalizing cache cut with
  | pure result =>
    rw [stop_pure, mem_support_pure_iff] at execution
    subst cut
    exact ⟨by simp [PrefixFree], owners, trivial⟩
  | query_bind query next ih =>
    cases query with
    | inl coin =>
      rw [stop_coin] at execution
      obtain ⟨value, _, execution⟩ := mem_support_bind_peel _ _ execution
      rw [support_map] at execution
      obtain ⟨tail, tailExecution, rfl⟩ := execution
      have facts := ih value cache owners tail tailExecution
      refine ⟨?_, facts.2⟩
      intro entry present
      rcases List.mem_cons.mp present with rfl | present
      · trivial
      · exact facts.1 entry present
    | inr input =>
      rw [stop_raw] at execution
      by_cases selected : protectedQuery targetMask input = true
      · simp only [selected, ite_true, mem_support_pure_iff] at execution
        subst cut
        exact ⟨by simp [PrefixFree], owners, selected⟩
      · have free := Bool.eq_false_iff.mpr selected
        simp only [free, Bool.false_eq_true, ite_false, support_map, Set.mem_image] at execution
        obtain ⟨tail, tailExecution, rfl⟩ := execution
        have facts := ih _ _ (step_no_owners targetMask alpha beta flat input cache owners free) tail tailExecution
        refine ⟨?_, facts.2⟩
        intro entry present
        rcases List.mem_cons.mp present with rfl | present
        · exact free
        · exact facts.1 entry present

/-- Replacing all protected coordinates by any fixed filler leaves the
stopping computation unchanged. This is an explicit outside-only functional
representation, not an assumed independence of the observed history. -/
def erase (targetMask : Outer → Bool) (filler : Middle) (flat : Outer → Middle) : Outer → Middle :=
  fun outer => if targetMask outer then filler else flat outer

theorem stop_erase (targetMask : Outer → Bool) (alpha : Outer → Middle) (beta : Middle → Middle)
    (flat : Outer → Middle) (filler : Middle) (client : Client Outer Middle Result) :
    stop targetMask alpha beta (erase targetMask filler flat) client (empty Outer Middle) =
      stop targetMask alpha beta flat client (empty Outer Middle) := by
  apply first_block_same
  intro outer outside
  simp only [erase, outside, Bool.false_eq_true, ite_false]

/-- Every resumed result contains exactly the saved chronological prefix. -/
theorem resume_prefix (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (cut : Cut Outer Middle Result) (result : Observation Outer Middle Result)
    (execution : result ∈ support (resume alpha beta flat cut)) : List.IsPrefix cut.log result.1.2 := by
  cases cut with
  | mk log cache remainder =>
    cases remainder with
    | done returned =>
      simp only [resume, mem_support_pure_iff] at execution
      subst result
      exact ⟨[], by simp⟩
    | pending query next =>
      simp only [resume, support_map, Set.mem_image] at execution
      obtain ⟨tail, _, rfl⟩ := execution
      exact ⟨tail.1.2, rfl⟩

/-- Cut the same supported full execution, preserving its complete original
result and final cache. The boundary comes from the proved stopping program. -/
theorem actual_cut (targetMask : Outer → Bool) (alpha : Outer → Middle) (beta : Middle → Middle)
    (flat : Outer → Middle) (client : Client Outer Middle Result) (result : Observation Outer Middle Result)
    (execution : result ∈ support (fullRun alpha beta flat client (empty Outer Middle))) :
    ∃ cut, cut ∈ support (stop targetMask alpha beta flat client (empty Outer Middle)) ∧
      result ∈ support (resume alpha beta flat cut) ∧ List.IsPrefix cut.log result.1.2 ∧
      PrefixFree targetMask cut.log ∧ NoOwners targetMask cut.cache ∧
      (match cut.remainder with | .done _ => True | .pending query _ => protectedQuery targetMask query = true) := by
  rw [← stop_resume targetMask] at execution
  obtain ⟨cut, stopped, resumed⟩ := mem_support_bind_peel _ _ execution
  have facts := stop_facts targetMask alpha beta flat client (empty Outer Middle)
    (empty_no_owners targetMask) cut stopped
  exact ⟨cut, stopped, resumed, resume_prefix alpha beta flat cut result resumed, facts⟩

/-- A pending cut resumes with its saved query as the very next observed
entry, so the stopping boundary is the genuine first protected access. -/
theorem resume_pending_log (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (log : QueryLog (clientSpec Outer Middle)) (cache : Cache Outer Middle)
    (query : Outer ⊕ Middle) (next : Middle → Client Outer Middle Result)
    (result : Observation Outer Middle Result)
    (execution : result ∈ support (resume alpha beta flat ⟨log, cache, .pending query next⟩)) :
    ∃ value tail, result.1.2 = log ++ ⟨Sum.inr query, value⟩ :: tail := by
  simp only [resume, fullRun_raw, support_map, Set.mem_image] at execution
  obtain ⟨continued, ⟨tail, tailExecution, rfl⟩, rfl⟩ := execution
  exact ⟨_, tail.1.2, rfl⟩

/-- The mask uses actual outer addresses; equal values name one coordinate
rather than duplicated samples. No injectivity assumption is needed here. -/
def nineMask (targets : Fin 9 → Outer) (input : Outer) : Bool := decide (∃ gate, input = targets gate)

theorem nineMask_false (targets : Fin 9 → Outer) (input : Outer) :
    nineMask targets input = false ↔ ∀ gate, input ≠ targets gate := by
  simp only [nineMask, decide_eq_false_iff_not, not_exists]

omit [DecidableEq Middle] in
theorem nine_no_owners (targets : Fin 9 → Outer) (cache : Cache Outer Middle)
    (owners : NoOwners (nineMask targets) cache) :
    ∀ middle gate, cache.owner middle ≠ some (targets gate) := by
  intro middle gate owned
  have outside := (nineMask_false targets (targets gate)).mp (owners middle (targets gate) owned)
  exact outside gate rfl

/-- Instantiating targets with CanonicalBlocks.input fixes the actual nine
BIP143 byte coordinates. Their pool/key setup must already be independent
of the resampled flat coordinates; no such independence is inferred here. -/
theorem nine_same (targets : Fin 9 → Outer) (alpha : Outer → Middle) (beta : Middle → Middle)
    (left right : Outer → Middle)
    (outside : ∀ outer, (∀ gate, outer ≠ targets gate) → left outer = right outer)
    (client : Client Outer Middle Result) :
    stop (nineMask targets) alpha beta left client (empty Outer Middle) =
      stop (nineMask targets) alpha beta right client (empty Outer Middle) :=
  first_block_same _ alpha beta left right
    (fun outer free => outside outer ((nineMask_false targets outer).mp free)) client

end PQSBImprove.Security.PrivateBlockPrefix
