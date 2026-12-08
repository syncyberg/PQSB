/- The canonical-free raw prefix has a unique boundary in the complete
execution. Its corresponding external prefix and cache are obtained from
the same supported run, retaining both logs and the original return value. -/
import PQSBImprove.Security.ExternalPrefix

namespace PQSBImprove.Security.CanonicalBoundary
open OracleComp OracleSpec LazyDoubleHash LazyDoubleHashFlat FlatAgreement

variable {Outer Middle : Type} [DecidableEq Outer] [DecidableEq Middle]

def cut (targets : Fin 9 → Outer) (log : QueryLog (spec Outer Middle)) : QueryLog (spec Outer Middle) :=
  log.takeWhile fun entry => decide (∀ gate, entry.1 ≠ Sum.inl (targets gate))

theorem cut_eq (targets : Fin 9 → Outer) (log : QueryLog (spec Outer Middle))
    (gate : Fin 9) (value : Middle) (before after : QueryLog (spec Outer Middle))
    (split : log = before ++ ⟨Sum.inl (targets gate), value⟩ :: after)
    (free : FirstCanonicalBlock.Free targets before) : cut targets log = before := by
  unfold cut
  rw [split, List.takeWhile_append_of_pos (fun entry member => decide_eq_true (free entry member))]
  have stop : ¬ (∀ index, (Sum.inl (targets gate) : Outer ⊕ Middle) ≠ Sum.inl (targets index)) :=
    fun different => different gate rfl
  simp only [List.takeWhile_cons, decide_eq_false stop, Bool.false_eq_true, ite_false, List.append_nil]

theorem prefix_unique (targets : Fin 9 → Outer) (log : QueryLog (spec Outer Middle))
    (left right : Fin 9) (first second : Middle)
    (before after before' after' : QueryLog (spec Outer Middle))
    (split : log = before ++ ⟨Sum.inl (targets left), first⟩ :: after)
    (split' : log = before' ++ ⟨Sum.inl (targets right), second⟩ :: after')
    (free : FirstCanonicalBlock.Free targets before) (free' : FirstCanonicalBlock.Free targets before') :
    before = before' :=
  (cut_eq targets log left first before after split free).symm.trans
    (cut_eq targets log right second before' after' split' free')

variable [SampleableType Middle]

/-- Match any proved earliest canonical raw boundary to the actual external
log split. No independently selected or empty external prefix is substituted. -/
theorem external_prefix {Result : Type} (table : Outer → Middle)
    (client : OracleComp (spec Outer Middle) Result)
    (result : ((Result × QueryLog (spec Outer Middle)) × Cache Outer Middle) ×
      QueryLog (externalSpec Outer Middle))
    (execution : result ∈ support (simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn table))
      (program client.withQueryLog).withQueryLog)) (targets : Fin 9 → Outer)
    (gate : Fin 9) (value : Middle) (before after : QueryLog (spec Outer Middle))
    (split : result.1.1.2 = before ++ ⟨Sum.inl (targets gate), value⟩ :: after)
    (free : FirstCanonicalBlock.Free targets before) :
    ∃ middle left right, result.2 = left ++ right ∧
      ExternalPrefix.Steps (empty Outer Middle) before left middle ∧
      ExternalPrefix.Steps middle (result.1.1.2.drop before.length) right result.1.2 ∧
      ExternalPrefix.NoOwners targets middle ∧ ExternalPrefix.NoReads targets left := by
  have present : ∃ index answer,
      (⟨Sum.inl (targets index), answer⟩ : Sigma (spec Outer Middle)) ∈ result.1.1.2 := by
    refine ⟨gate, value, ?_⟩
    rw [split]
    exact List.mem_append_right before (List.mem_cons_self ..)
  obtain ⟨gate', value', before', after', middle, left, right, split', free', external,
    firstSteps, restSteps, owners, reads⟩ :=
    ExternalPrefix.first_block_external table client result execution targets present
  have equal := prefix_unique targets result.1.1.2 gate gate' value value'
    before after before' after' split split' free free'
  subst before'
  refine ⟨middle, left, right, external, firstSteps, ?_, owners, reads⟩
  simpa only [split', List.drop_left] using restSteps

/-- Existence of the external log follows from the same supported run.
The original full return value, raw receipts and final cache are fixed. -/
theorem recorded_prefix {Result : Type} (table : Outer → Middle)
    (client : OracleComp (spec Outer Middle) Result)
    (result : (Result × QueryLog (spec Outer Middle)) × Cache Outer Middle)
    (execution : result ∈ support (simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn table))
      (program client.withQueryLog))) (targets : Fin 9 → Outer)
    (gate : Fin 9) (value : Middle) (before after : QueryLog (spec Outer Middle))
    (split : result.1.2 = before ++ ⟨Sum.inl (targets gate), value⟩ :: after)
    (free : FirstCanonicalBlock.Free targets before) :
    ∃ log middle left right,
      (result, log) ∈ support (simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn table))
        (program client.withQueryLog).withQueryLog) ∧ log = left ++ right ∧
      ExternalPrefix.Steps (empty Outer Middle) before left middle ∧
      ExternalPrefix.Steps middle (result.1.2.drop before.length) right result.2 ∧
      ExternalPrefix.NoOwners targets middle ∧ ExternalPrefix.NoReads targets left := by
  obtain ⟨log, logged⟩ := FlatQueryLog.simulated_log_exists _ _ _ execution
  obtain ⟨middle, left, right, splitExternal, firstSteps, restSteps, owners, reads⟩ :=
    external_prefix table client (result, log) logged targets gate value before after split free
  exact ⟨log, middle, left, right, logged, splitExternal, firstSteps, restSteps, owners, reads⟩

end PQSBImprove.Security.CanonicalBoundary
