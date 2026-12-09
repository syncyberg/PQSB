/- Public memoization of a raw function oracle, using the pinned VCV caching
handler. The client result and chronological logical query log are retained;
only previously unseen inputs are forwarded externally. The program itself
receives no oracle table. Consistent nonempty caches are allowed only as an
explicit compositional interface; the public entry point starts empty. -/
import PQSBImprove.Security.PrefixPuzzle
import VCVio.OracleComp.QueryTracking.CachingOracle

namespace PQSBImprove.Security.MemoizedQueries
open OracleComp OracleSpec

variable {Input Value Result : Type} [DecidableEq Input]
abbrev Spec (Input Value : Type) := Input →ₒ Value
abbrev Cache (Input Value : Type) := (Spec Input Value).QueryCache

def run (client : OracleComp (Spec Input Value) Result) (cache : Cache Input Value) :
    OracleComp (Spec Input Value) (Result × Cache Input Value) :=
  (simulateQ (Spec Input Value).cachingOracle client).run cache

def program (client : OracleComp (Spec Input Value) Result) (cache : Cache Input Value) :
    OracleComp (Spec Input Value) ((Result × QueryLog (Spec Input Value)) × Cache Input Value) :=
  run client.withQueryLog cache

def publicProgram (client : OracleComp (Spec Input Value) Result) := program client ∅

def store (cache : Cache Input Value) (entry : Sigma (Spec Input Value)) : Cache Input Value :=
  match cache entry.1 with
  | some _ => cache
  | none => cache.cacheQuery entry.1 entry.2

def fill (cache : Cache Input Value) : QueryLog (Spec Input Value) → Cache Input Value
  | [] => cache
  | entry :: rest => fill (store cache entry) rest

/-- Preserve first-miss order and actual answers, rather than arbitrarily
sorting a set of inputs. Every cached logical repeat is omitted externally. -/
def fresh (cache : Cache Input Value) : QueryLog (Spec Input Value) → QueryLog (Spec Input Value)
  | [] => []
  | entry :: rest =>
      match cache entry.1 with
      | some _ => fresh cache rest
      | none => entry :: fresh (cache.cacheQuery entry.1 entry.2) rest

theorem run_pure (value : Result) (cache : Cache Input Value) : run (pure value) cache = pure (value, cache) := rfl

theorem run_query (input : Input) (next : Value → OracleComp (Spec Input Value) Result)
    (cache : Cache Input Value) :
    run (liftM ((Spec Input Value).query input) >>= next) cache =
      match cache input with
      | some value => run (next value) cache
      | none => liftM ((Spec Input Value).query input) >>= fun value =>
          run (next value) (cache.cacheQuery input value) := by
  cases known : cache input with
  | some value =>
      simp only [run, simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
        cachingOracle.run_some known, pure_bind]
  | none =>
      simp only [run, simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
        cachingOracle.run_none known, bind_map_left]

theorem agrees_update (table : Input → Value) (cache : Cache Input Value)
    (agrees : cache.AgreesWithFn (QueryImpl.ofFn table)) (input : Input) :
    (cache.cacheQuery input (table input)).AgreesWithFn (QueryImpl.ofFn table) := by
  intro other value present
  by_cases same : other = input
  · subst other
    exact Option.some.inj ((QueryCache.cacheQuery_self cache input (table input)).symm.trans present)
  · rw [QueryCache.cacheQuery_of_ne cache _ same] at present
    exact agrees present

/-- Exact table evaluation, including the final cache, for adaptive clients. -/
theorem run_eval (client : OracleComp (Spec Input Value) Result) (table : Input → Value)
    (cache : Cache Input Value) (agrees : cache.AgreesWithFn (QueryImpl.ofFn table)) :
    evalWithAnswerFn (QueryImpl.ofFn table) (run client cache) =
      (evalWithAnswerFn (QueryImpl.ofFn table) client, fill cache (tableQueryLog client table)) := by
  induction client using OracleComp.inductionOn generalizing cache with
  | pure value => rfl
  | query_bind input next ih =>
      rw [run_query]
      cases known : cache input with
      | some value =>
          have same : table input = value := agrees known
          simpa only [known, evalWithAnswerFn_bind, evalWithAnswerFn_liftM_query, QueryImpl.ofFn_apply,
            tableQueryLog_query_bind, same, fill, store] using ih value cache agrees
      | none =>
          simp only [known, evalWithAnswerFn_bind, evalWithAnswerFn_liftM_query, QueryImpl.ofFn_apply,
            tableQueryLog_query_bind, fill, store]
          exact ih (table input) _ (agrees_update table cache agrees input)

/-- The external transcript is exactly the first cache misses of the
original chronological logical transcript, with their original answers. -/
theorem run_log (client : OracleComp (Spec Input Value) Result) (table : Input → Value)
    (cache : Cache Input Value) (agrees : cache.AgreesWithFn (QueryImpl.ofFn table)) :
    tableQueryLog (run client cache) table = fresh cache (tableQueryLog client table) := by
  induction client using OracleComp.inductionOn generalizing cache with
  | pure value => rfl
  | query_bind input next ih =>
      rw [run_query]
      cases known : cache input with
      | some value =>
          have same : table input = value := agrees known
          simpa only [known, tableQueryLog_query_bind, same, fresh] using ih value cache agrees
      | none =>
          simp only [known, tableQueryLog_query_bind, fresh]
          exact congrArg (List.cons ⟨input, table input⟩) (ih (table input) _ (agrees_update table cache agrees input))

/-- The returned logical log includes cached repeats in their original
positions. It is distinct from the shorter external transcript. -/
theorem program_eval (client : OracleComp (Spec Input Value) Result) (table : Input → Value)
    (cache : Cache Input Value) (agrees : cache.AgreesWithFn (QueryImpl.ofFn table)) :
    evalWithAnswerFn (QueryImpl.ofFn table) (program client cache) =
      ((evalWithAnswerFn (QueryImpl.ofFn table) client, tableQueryLog client table),
        fill cache (tableQueryLog client table)) := by
  rw [program, run_eval _ table cache agrees]
  simp only [evalWithAnswerFn_withQueryLog, tableQueryLog, runLog_withQueryLog]

theorem program_log (client : OracleComp (Spec Input Value) Result) (table : Input → Value)
    (cache : Cache Input Value) (agrees : cache.AgreesWithFn (QueryImpl.ofFn table)) :
    tableQueryLog (program client cache) table = fresh cache (tableQueryLog client table) := by
  rw [program, run_log _ table cache agrees]
  simp only [tableQueryLog, runLog_withQueryLog]

/-- Every externally forwarded receipt is an original logical receipt, in
its original order. -/
theorem fresh_sublist (cache : Cache Input Value) (log : QueryLog (Spec Input Value)) :
    (fresh cache log).Sublist log := by
  induction log generalizing cache with
  | nil => exact .refl _
  | cons entry rest ih =>
      cases known : cache entry.1 with
      | some value => simpa only [fresh, known] using (ih cache).cons entry
      | none => simpa only [fresh, known] using (ih (cache.cacheQuery entry.1 entry.2)).cons_cons entry

/-- The external input set is precisely the originally uncached logical
input set, even when logical addresses repeat or depend on earlier replies. -/
theorem fresh_inputs (cache : Cache Input Value) (log : QueryLog (Spec Input Value)) (input : Input) :
    input ∈ (fresh cache log).map Sigma.fst ↔ input ∈ log.map Sigma.fst ∧ cache input = none := by
  induction log generalizing cache with
  | nil => simp [fresh]
  | cons entry rest ih =>
      cases known : cache entry.1 with
      | some value =>
          by_cases same : input = entry.1
          · subst input
            simp only [fresh, known, ih, List.map_cons, List.mem_cons, true_or, Option.some_ne_none, and_false]
          · simp only [fresh, known, ih, List.map_cons, List.mem_cons, same, false_or]
      | none =>
          by_cases same : input = entry.1
          · subst input
            simp only [fresh, known, List.map_cons, List.mem_cons, true_or, and_true]
          · simp only [fresh, known, List.map_cons, List.mem_cons, same, false_or, ih,
              QueryCache.cacheQuery_of_ne cache entry.2 same]

/-- Each external input appears exactly once. Logical duplicates remain in
the returned log, not in the external query budget. -/
theorem fresh_nodup (cache : Cache Input Value) (log : QueryLog (Spec Input Value)) :
    ((fresh cache log).map Sigma.fst).Nodup := by
  induction log generalizing cache with
  | nil => exact .nil
  | cons entry rest ih =>
      cases known : cache entry.1 with
      | some value => simpa only [fresh, known] using ih cache
      | none =>
          simp only [fresh, known, List.map_cons, List.nodup_cons]
          refine ⟨?_, ih _⟩
          rw [fresh_inputs]
          simp only [QueryCache.cacheQuery_self, Option.some_ne_none, and_false, not_false_eq_true]

/-- Exact external query count, with an arbitrary consistent initial cache. -/
theorem fresh_length (cache : Cache Input Value) (log : QueryLog (Spec Input Value)) :
    (fresh cache log).length = (cache.uncached (log.map Sigma.fst)).card := by
  have same : ((fresh cache log).map Sigma.fst).toFinset = cache.uncached (log.map Sigma.fst) := by
    ext input
    simp only [List.mem_toFinset, QueryCache.mem_uncached, fresh_inputs]
  have count := List.toFinset_card_of_nodup (fresh_nodup cache log)
  rw [same, List.length_map] at count
  exact count.symm

theorem external_count (client : OracleComp (Spec Input Value) Result) (table : Input → Value)
    (cache : Cache Input Value) (agrees : cache.AgreesWithFn (QueryImpl.ofFn table)) :
    (tableQueryLog (program client cache) table).length =
      (cache.uncached ((tableQueryLog client table).map Sigma.fst)).card := by
  rw [program_log client table cache agrees, fresh_length]

/-- Previously cached answers never change, including unused entries. -/
theorem fill_preserves (cache : Cache Input Value) (log : QueryLog (Spec Input Value))
    (input : Input) (value : Value) (known : cache input = some value) :
    fill cache log input = some value := by
  induction log generalizing cache with
  | nil => exact known
  | cons entry rest ih =>
      apply ih
      cases selected : cache entry.1 with
      | some other => simpa only [store, selected] using known
      | none =>
          have different : input ≠ entry.1 := by intro same; subst input; rw [known] at selected; contradiction
          simpa only [store, selected, QueryCache.cacheQuery_of_ne cache entry.2 different] using known

theorem fill_agrees (table : Input → Value) (cache : Cache Input Value)
    (agrees : cache.AgreesWithFn (QueryImpl.ofFn table)) (log : QueryLog (Spec Input Value))
    (consistent : ∀ entry ∈ log, entry.2 = table entry.1) :
    (fill cache log).AgreesWithFn (QueryImpl.ofFn table) := by
  induction log generalizing cache with
  | nil => exact agrees
  | cons entry rest ih =>
      apply ih
      · cases selected : cache entry.1 with
        | some other => simpa only [store, selected] using agrees
        | none =>
            simp only [store, selected]
            rw [consistent entry List.mem_cons_self]
            exact agrees_update table cache agrees entry.1
      · intro other member
        exact consistent other (List.mem_cons_of_mem _ member)

/-- The public compiler starts with an empty cache and returns the complete
original result/log for every table, without a distributional assumption. -/
theorem public_eval (client : OracleComp (Spec Input Value) Result) (table : Input → Value) :
    (evalWithAnswerFn (QueryImpl.ofFn table) (publicProgram client)).1 =
      (evalWithAnswerFn (QueryImpl.ofFn table) client, tableQueryLog client table) := by
  have agrees : (∅ : Cache Input Value).AgreesWithFn (QueryImpl.ofFn table) := by
    intro input value impossible
    simp only [QueryCache.empty_apply] at impossible
    contradiction
  exact congrArg Prod.fst (program_eval client table ∅ agrees)

/-- No uniformity or independence premise is required for this transport:
the entire original output/log has the same law under any table sampler. -/
theorem public_event (sampler : ProbComp (Input → Value))
    (client : OracleComp (Spec Input Value) Result) (event : Result × QueryLog (Spec Input Value) → Prop) :
    Pr{let table ← sampler}[event (evalWithAnswerFn (QueryImpl.ofFn table) (publicProgram client)).1] =
    Pr{let table ← sampler}[event (evalWithAnswerFn (QueryImpl.ofFn table) client, tableQueryLog client table)] := by
  simp only [public_eval]

/-- Memoization never increases an existing literal query budget. -/
theorem program_bound (client : OracleComp (Spec Input Value) Result) (cache : Cache Input Value)
    (queries : Nat) (bounded : IsTotalQueryBound client queries) :
    IsTotalQueryBound (program client cache) queries :=
  cachingOracle.isTotalQueryBound_run_simulateQ
    ((isTotalQueryBound_withQueryLog_iff client queries).mpr bounded) cache

section FreshBound
variable [Nonempty Value]

/-- A uniform bound on the exact first-miss count yields a genuine
external OracleComp query bound, including every adaptive answer path.
It is enough to prove a structural footprint bound for consistent tables. -/
theorem run_bound_of_fresh (client : OracleComp (Spec Input Value) Result) (cache : Cache Input Value)
    (queries : Nat)
    (bounded : ∀ table : Input → Value, cache.AgreesWithFn (QueryImpl.ofFn table) →
      (fresh cache (tableQueryLog client table)).length ≤ queries) :
    IsTotalQueryBound (run client cache) queries := by
  induction client using OracleComp.inductionOn generalizing cache queries with
  | pure value => trivial
  | query_bind input next ih =>
      rw [run_query]
      cases known : cache input with
      | some value =>
          apply ih value cache queries
          intro table agrees
          have same : table input = value := agrees known
          simpa only [tableQueryLog_query_bind, fresh, known, same] using bounded table agrees
      | none =>
          obtain ⟨answers, agrees⟩ := QueryCache.exists_agreesWithFn cache
          have positive : 0 < queries := by
            have counted := bounded (fun query => answers query) agrees
            simp only [tableQueryLog_query_bind, fresh, known, List.length_cons] at counted
            omega
          have result : IsTotalQueryBound
              (liftM ((Spec Input Value).query input) >>= fun value => run (next value) (cache.cacheQuery input value))
              (1 + (queries - 1)) := by
            apply isTotalQueryBound_bind (by simp [IsTotalQueryBound])
            intro value
            apply ih value (cache.cacheQuery input value) (queries - 1)
            intro table agrees
            have prior := (QueryCache.agreesWithFn_cacheQuery_iff cache input value (QueryImpl.ofFn table) known).mp agrees
            have same : table input = value := prior.2
            have counted := bounded table prior.1
            simp only [tableQueryLog_query_bind, fresh, known, same, List.length_cons] at counted
            omega
          exact result.mono (by omega)

/-- The finite set here counts only originally uncached logical inputs.
The theorem converts its proved all-table bound to the compiler's actual
external query budget without assuming a probabilistic security result. -/
theorem program_bound_of_footprint (client : OracleComp (Spec Input Value) Result)
    (cache : Cache Input Value) (queries : Nat)
    (bounded : ∀ table : Input → Value, cache.AgreesWithFn (QueryImpl.ofFn table) →
      (cache.uncached ((tableQueryLog client table).map Sigma.fst)).card ≤ queries) :
    IsTotalQueryBound (program client cache) queries := by
  apply run_bound_of_fresh client.withQueryLog cache queries
  intro table agrees
  rw [fresh_length]
  simpa only [tableQueryLog, runLog_withQueryLog] using bounded table agrees

end FreshBound

/-- The final cache domain contains exactly the old domain and the original
logical inputs. No unrelated public or private input is inserted. -/
theorem fill_domain (cache : Cache Input Value) (log : QueryLog (Spec Input Value)) (input : Input) :
    (fill cache log input).isSome ↔ (cache input).isSome ∨ input ∈ log.map Sigma.fst := by
  induction log generalizing cache with
  | nil => simp [fill]
  | cons entry rest ih =>
      cases known : cache entry.1 with
      | some value =>
          by_cases same : input = entry.1
          · subst input
            simp only [fill, store, known, ih, List.map_cons, List.mem_cons, true_or,
              Option.isSome_some, or_true]
          · simp only [fill, store, known, ih, List.map_cons, List.mem_cons, same, false_or]
      | none =>
          simp only [fill, store, known, ih, QueryCache.isSome_cacheQuery_apply_iff,
            List.map_cons, List.mem_cons]
          tauto

/-- The actual final cache remains table-consistent and records every
original logical response, including cached repeated observations. -/
theorem program_cache (client : OracleComp (Spec Input Value) Result) (table : Input → Value)
    (cache : Cache Input Value) (agrees : cache.AgreesWithFn (QueryImpl.ofFn table)) :
    let result := evalWithAnswerFn (QueryImpl.ofFn table) (program client cache)
    result.2.AgreesWithFn (QueryImpl.ofFn table) ∧
      ∀ entry ∈ result.1.2, result.2 entry.1 = some entry.2 := by
  rw [program_eval client table cache agrees]
  dsimp only
  have consistent := fill_agrees table cache agrees (tableQueryLog client table)
    (fun entry member => PrefixPuzzle.log_answer client table entry member)
  refine ⟨consistent, ?_⟩
  intro entry member
  have present := (fill_domain cache (tableQueryLog client table) entry.1).mpr
    (Or.inr (List.mem_map.mpr ⟨entry, member, rfl⟩))
  cases known : fill cache (tableQueryLog client table) entry.1 with
  | none => simp only [known, Option.isSome_none, Bool.false_eq_true] at present
  | some value =>
      have same := consistent known
      have answer := PrefixPuzzle.log_answer client table entry member
      exact congrArg some (same.symm.trans answer.symm)

end PQSBImprove.Security.MemoizedQueries
