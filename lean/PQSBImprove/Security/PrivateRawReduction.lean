/- Original private coins and the complete observed raw-byte result survive
the good-cache reduction. The deterministic trees are independently sampled
before any oracle table; only supported trees need a query bound. Additive
loss is averaged once, with no factor for coin outcomes or signing attempts. -/
import PQSBImprove.Security.RawTableReduction

namespace PQSBImprove.Security.PrivateRawReduction
open OracleComp OracleSpec TypedHashChain ByteDoubleHash LazyDoubleHash
open scoped ENNReal Classical

variable {bound : Nat} {Result : Type}

/-- Supported conditional bounds average with a single additive error. -/
theorem average {Source Left Right : Type} (sample : ProbComp Source)
    (left : Source → ProbComp Left) (right : Source → ProbComp Right)
    (eventLeft : Left → Prop) (eventRight : Right → Prop) (error : ℝ≥0∞)
    (conditional : ∀ source ∈ support sample,
      Pr{let result ← left source}[eventLeft result] ≤
        Pr{let result ← right source}[eventRight result] + error) :
    Pr{let result ← sample >>= left}[eventLeft result] ≤
      Pr{let result ← sample >>= right}[eventRight result] + error := by
  rw [prEvent_bind_eq_tsum, prEvent_bind_eq_tsum]
  have cell (source : Source) :
      Pr{let other ← sample}[other = source] * Pr{let result ← left source}[eventLeft result] ≤
        Pr{let other ← sample}[other = source] * Pr{let result ← right source}[eventRight result] +
        Pr{let other ← sample}[other = source] * error := by
    by_cases supported : source ∈ support sample
    · have bound := mul_le_mul_of_nonneg_left (conditional source supported)
        (show 0 ≤ Pr{let other ← sample}[other = source] from zero_le)
      simpa only [mul_add] using bound
    · have zero : Pr{let other ← sample}[other = source] = 0 := by
        simpa only [not_not] using (mem_support_iff_prEvent_ne_zero sample source).not.mp supported
      simp only [zero, zero_mul, zero_add, le_refl]
  refine (tsum_le_tsum cell).trans_eq ?_
  rw [tsum_add, ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul]

noncomputable def original (client : OracleComp (unifSpec + byteSpec bound) Result) :
    ProbComp (RawTableReduction.Observation bound Result) := do
  let table ← $ᵗ (Input bound → Middle)
  (fun result => (result.1, PrivateQueryBound.flatLog result.2)) <$>
    simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn table)) client.withQueryLog

noncomputable def independent (enough : 32 ≤ bound) (client : OracleComp (unifSpec + byteSpec bound) Result) :
    ProbComp (RawTableReduction.Observation bound Result × Cache (Outside32 bound) Middle) :=
  PrivateQueryBound.trees client >>= RawTableReduction.independent enough

/-- The actual private experiment equals the independently sampled original
tree experiment, with no supplied raw-log correspondence premise. -/
theorem original_law (client : OracleComp (unifSpec + byteSpec bound) Result) :
    original client =ᵈ
      (do let tree ← PrivateQueryBound.trees client
          let table ← $ᵗ (Input bound → Middle)
          pure (PrivateQueryBound.observe table tree)) := by
  have replaced : original client =ᵈ
      (do let table ← $ᵗ (Input bound → Middle)
          let tree ← PrivateQueryBound.trees client
          pure (PrivateQueryBound.observe table tree)) := by
    apply EvalDistEq.bind_right
    intro table
    simpa only [map_eq_bind_pure_comp, Function.comp_def] using
      (PrivateQueryBound.logged_law client table).symm
  exact replaced.trans (EvalDistEq.bind_bind_swap _ _ _)

/-- Actual raw accesses alone determine the birthday loss, even when private
sampling is arbitrarily interleaved with them. -/
theorem good_bound (enough : 32 ≤ bound) (client : OracleComp (unifSpec + byteSpec bound) Result)
    (queries : Nat) (bounded : IsQueryBoundP client (fun query => query.isRight) queries)
    (event : RawTableReduction.Observation bound Result → Prop) :
    Pr{let result ← original client}[event result] ≤
      Pr{let result ← independent enough client}[event result.1 ∧ result.2.failed = false] +
        RawTableReduction.birthday queries := by
  rw [(original_law client).prEvent_eq]
  apply average (PrivateQueryBound.trees client)
    (fun tree => do let table ← $ᵗ (Input bound → Middle); pure (PrivateQueryBound.observe table tree))
    (RawTableReduction.independent enough) event (fun result => event result.1 ∧ result.2.failed = false)
    (RawTableReduction.birthday queries)
  intro tree supported
  simpa only [prEvent_norm] using RawTableReduction.deterministic_good_bound enough tree queries
    (PrivateQueryBound.trees_bound client queries bounded tree supported) event

/-- The useful branch has both an actually good simulator cache and no
causal prediction/raw collision in the same observed raw history. -/
theorem causal_bound (enough : 32 ≤ bound) (client : OracleComp (unifSpec + byteSpec bound) Result)
    (queries : Nat) (bounded : IsQueryBoundP client (fun query => query.isRight) queries)
    (event : RawTableReduction.Observation bound Result → Prop) :
    Pr{let result ← original client}[event result] ≤
      Pr{let result ← independent enough client}[
        event result.1 ∧ ¬ CausalBadBound.Bad result.1.2 ∧ result.2.failed = false] +
        RawTableReduction.birthday queries + CausalBadBound.charge bound queries := by
  rw [add_assoc, (original_law client).prEvent_eq]
  apply average (PrivateQueryBound.trees client)
    (fun tree => do let table ← $ᵗ (Input bound → Middle); pure (PrivateQueryBound.observe table tree))
    (RawTableReduction.independent enough) event
    (fun result => event result.1 ∧ ¬ CausalBadBound.Bad result.1.2 ∧ result.2.failed = false)
    (RawTableReduction.birthday queries + CausalBadBound.charge bound queries)
  intro tree supported
  simpa only [prEvent_norm, add_assoc] using RawTableReduction.deterministic_causal_bound enough tree queries
    (PrivateQueryBound.trees_bound client queries bounded tree supported) event

end PQSBImprove.Security.PrivateRawReduction
