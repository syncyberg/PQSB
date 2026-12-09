/- Recover a deterministic stateful execution from an actually executed
ordered label scan and an exact static-table query log. The scan supplies
its real replies; no uniformity, goodness or cache consistency is assumed. -/
import PQSBImprove.Security.RoutingPrefix
import PQSBImprove.Security.CompletionExecution

namespace PQSBImprove.Security.LabelReplay
open OracleComp OracleSpec LazyDoubleHash DeferredPrivateTables

variable {Outer Middle Result : Type} [DecidableEq Outer] [DecidableEq Middle]

/-- Full-cache scans preserve exactly the requested label order, including
repeats and failed-cache behavior. -/
theorem scan_labels (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (labels : List (Outer ⊕ Middle)) (cache : Cache Outer Middle) :
    (PrefixCounting.observation alpha beta flat (RoutingPrefix.scan labels) cache).1.2.map Sigma.fst = labels := by
  induction labels generalizing cache with
  | nil => rfl
  | cons query rest ih =>
    rw [RoutingPrefix.scan, PrefixCounting.observation_query]
    simpa only [List.map_cons] using congrArg (List.cons query) (ih _)

/-- If a static program follows the scan's actual complete receipt log,
its stateful execution has the same log and final cache, and its actual
return is the static program's return. -/
theorem observation (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (client : OracleComp (spec Outer Middle) Result) (source : Outer ⊕ Middle → Middle)
    (labels : List (Outer ⊕ Middle)) (cache : Cache Outer Middle)
    (same : tableQueryLog client source =
      (PrefixCounting.observation alpha beta flat (RoutingPrefix.scan labels) cache).1.2) :
    PrefixCounting.observation alpha beta flat client cache =
      let scanned := PrefixCounting.observation alpha beta flat (RoutingPrefix.scan labels) cache
      ((evalWithAnswerFn (QueryImpl.ofFn source) client, scanned.1.2), scanned.2) := by
  induction client using OracleComp.inductionOn generalizing labels cache with
  | pure result =>
    have emptyLabels : labels = [] := by
      have mapped := congrArg (List.map Sigma.fst) same
      rw [scan_labels] at mapped
      exact mapped.symm
    subst labels
    rfl
  | query_bind query next ih =>
    cases labels with
    | nil =>
      simp only [tableQueryLog_query_bind, RoutingPrefix.scan, PrefixCounting.observation_pure] at same
      cases same
    | cons label rest =>
      rw [tableQueryLog_query_bind, RoutingPrefix.scan, PrefixCounting.observation_query] at same
      have entries := List.cons.inj same
      have labelsEq : query = label := congrArg Sigma.fst entries.1
      subst label
      let reply := (answer alpha beta flat query).run cache
      have valueEq : source query = reply.1 := by
        have head := entries.1
        exact eq_of_heq (Sigma.mk.inj head).2
      have tail := ih (source query) rest reply.2 entries.2
      rw [valueEq] at tail
      have lifted := congrArg (fun actual : (Result × QueryLog (spec Outer Middle)) × Cache Outer Middle =>
        ((actual.1.1, (⟨query, reply.1⟩ : Sigma (spec Outer Middle)) :: actual.1.2), actual.2)) tail
      simpa only [RoutingPrefix.scan, PrefixCounting.observation_query, evalWithAnswerFn_bind,
        evalWithAnswerFn_liftM_query, QueryImpl.ofFn_apply, valueEq] using lifted

end PQSBImprove.Security.LabelReplay
