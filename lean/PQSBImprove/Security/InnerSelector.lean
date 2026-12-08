/- An observed 32-byte component follows two inner-layer accesses. Outside
the actual transcript's prediction and collision events, its digest is a
function of the pre-block raw prefix, the fixed private beta table, and
flat cells outside the block. No common-cache resampling premise is used. -/
import PQSBImprove.Security.PrefixCache
import PQSBImprove.Security.EarlyInnerOwners
import PQSBImprove.Security.DeferredPrivateTables

namespace PQSBImprove.Security.InnerSelector
open OracleComp OracleSpec LazyDoubleHash LazyDoubleHashFlat ExternalPrefix

variable {Outer Middle : Type} [DecidableEq Outer] [DecidableEq Middle]

def reply (beta : Middle → Middle) (flat : Outer → Middle)
    (owner : Middle → Option Outer) (input : Middle) : Middle :=
  match owner input with | none => beta input | some outer => flat outer

def digest (beta : Middle → Middle) (flat : Outer → Middle)
    (before : QueryLog (spec Outer Middle)) (input : Middle) : Middle :=
  beta (reply beta flat (PrefixCache.replay (empty Outer Middle) before).owner input)

omit [DecidableEq Outer] [DecidableEq Middle] in
/-- A stored inner receipt has the exact beta/flat answer determined by
its final owner. Coherence is used only on the explicit good-run branch. -/
theorem cached_reply (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (cache : Cache Outer Middle) (coherent : cache.Coherent)
    (valid : DeferredPrivateTables.Consistent alpha beta flat cache)
    (input value : Middle) (stored : cache.second input = some value) :
    reply beta flat cache.owner input = value := by
  cases owner : cache.owner input with
  | none => simpa only [reply, owner] using valid.second input value owner stored
  | some outer => simpa only [reply, owner] using valid.flat outer value ((coherent.mirror input outer owner).trans stored)

theorem cached_digest (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (cache : Cache Outer Middle) (coherent : cache.Coherent)
    (valid : DeferredPrivateTables.Consistent alpha beta flat cache)
    (before : QueryLog (spec Outer Middle)) (input firstReply value : Middle)
    (first : cache.second input = some firstReply) (second : cache.second firstReply = some value)
    (owner : cache.owner input = (PrefixCache.replay (empty Outer Middle) before).owner input)
    (unowned : cache.owner firstReply = none) : digest beta flat before input = value := by
  have firstValue := cached_reply alpha beta flat cache coherent valid input firstReply first
  have secondValue := valid.second firstReply value unowned second
  change beta (reply beta flat (PrefixCache.replay (empty Outer Middle) before).owner input) = value
  have selected : reply beta flat (PrefixCache.replay (empty Outer Middle) before).owner input = firstReply := by
    simpa only [reply, owner] using firstValue
  rw [selected]
  exact secondValue

/-- Once the prefix owns no cell in this block, the selector reads only
outside flat cells. Its private table and exact raw prefix stay fixed. -/
theorem digest_congr (beta : Middle → Middle) (left right : Outer → Middle)
    (before : QueryLog (spec Outer Middle)) (targets : Fin 9 → Outer)
    (owners : NoOwners targets (PrefixCache.replay (empty Outer Middle) before))
    (outside : ∀ outer, (∀ gate, outer ≠ targets gate) → left outer = right outer)
    (input : Middle) : digest beta left before input = digest beta right before input := by
  unfold digest reply
  cases owned : (PrefixCache.replay (empty Outer Middle) before).owner input with
  | none => rfl
  | some outer =>
    dsimp only
    rw [outside outer (fun gate same => owners input gate (same ▸ owned))]

variable [SampleableType Middle]

/-- Fixing private tables selects an actual supported outcome of each
original lazy step, including failed executions. -/
theorem step_supported (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (query : Outer ⊕ Middle) (cache : Cache Outer Middle) :
    (DeferredPrivateTables.answer alpha beta flat query).run cache ∈
      support ((FlatAgreement.fixed flat query).run cache) := by
  cases query with
  | inl outer =>
    rw [FlatAgreement.fixed_first]
    cases found : cache.first outer with
    | some value => simp [DeferredPrivateTables.answer, StateT.run, firstStep, found]
    | none =>
      simp only [DeferredPrivateTables.answer, StateT.run, found]
      rw [firstStep, found, support_map]
      exact ⟨alpha outer, mem_support_uniformSample Middle, rfl⟩
  | inr input =>
    rw [FlatAgreement.fixed_second]
    cases owner : cache.owner input with
    | none =>
      cases found : cache.second input with
      | some value => simp [DeferredPrivateTables.answer, StateT.run, realSecond, owner, found]
      | none =>
        simp only [realSecond, found, support_map]
        exact ⟨beta input, mem_support_uniformSample Middle, by simp [DeferredPrivateTables.answer, StateT.run, owner, found]⟩
    | some outer =>
      cases found : cache.flat outer <;> simp [DeferredPrivateTables.answer, StateT.run, owner, found]

theorem run_supported {Result : Type} (alpha : Outer → Middle) (beta : Middle → Middle)
    (flat : Outer → Middle) (client : OracleComp (spec Outer Middle) Result) (cache : Cache Outer Middle) :
    (simulateQ (DeferredPrivateTables.answer alpha beta flat) client).run cache ∈
      support ((simulateQ (FlatAgreement.fixed flat) client).run cache) := by
  induction client using OracleComp.inductionOn generalizing cache with
  | pure result =>
    change (result, cache) ∈ support (pure (result, cache))
    simp only [mem_support_pure_iff]
  | query_bind query next ih =>
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff]
    exact ⟨(DeferredPrivateTables.answer alpha beta flat query).run cache,
      step_supported alpha beta flat query cache, ih _ _⟩

/-- Both the old execution support and table consistency are derived for
the same deterministic table result, including its complete raw log. -/
theorem table_facts {Result : Type} (alpha : Outer → Middle) (beta : Middle → Middle)
    (flat : Outer → Middle) (client : OracleComp (spec Outer Middle) Result) :
    let result := (simulateQ (DeferredPrivateTables.answer alpha beta flat) client.withQueryLog).run
      (empty Outer Middle)
    result ∈ support (simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn flat))
      (program client.withQueryLog)) ∧ DeferredPrivateTables.Consistent alpha beta flat result.2 := by
  constructor
  · rw [program, FlatAgreement.fixed_run]
    exact run_supported alpha beta flat client.withQueryLog (empty Outer Middle)
  · exact DeferredPrivateTables.run_consistent alpha beta flat client.withQueryLog (empty Outer Middle)
      (DeferredPrivateTables.consistent_empty alpha beta flat)

/-- The two actual inner receipts, a containing input already visible in
the exact prefix, and the same-run bad-event exclusions derive the selector
formula. The supplied consistency is an invariant of the table experiment,
not an independence claim about a chosen digest. -/
theorem observed_digest {Result : Type} (alpha : Outer → Middle) (beta : Middle → Middle)
    (flat : Outer → Middle) (client : OracleComp (spec Outer Middle) Result)
    (result : (Result × QueryLog (spec Outer Middle)) × Cache Outer Middle)
    (execution : result ∈ support (simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn flat))
      (program client.withQueryLog))) (good : result.2.failed = false)
    (valid : DeferredPrivateTables.Consistent alpha beta flat result.2)
    (contains : (Outer ⊕ Middle) → Middle → Prop)
    (noPrediction : ¬ CausalAliases.Prediction contains result.1.2)
    (noCollision : ¬ CausalAliases.Collision result.1.2)
    (boundary : Cache Outer Middle) (before after : QueryLog (spec Outer Middle))
    (left right : QueryLog (externalSpec Outer Middle))
    (head : Steps (empty Outer Middle) before left boundary)
    (tail : Steps boundary after right result.2) (sameRun : result.1.2 = before ++ after)
    (query : Outer ⊕ Middle) (queryValue : Middle)
    (visible : (⟨query, queryValue⟩ : Sigma (spec Outer Middle)) ∈ before)
    (input firstReply value : Middle) (embedded : contains query input)
    (first : (⟨Sum.inr input, firstReply⟩ : Sigma (spec Outer Middle)) ∈ result.1.2)
    (second : (⟨Sum.inr firstReply, value⟩ : Sigma (spec Outer Middle)) ∈ result.1.2) :
    digest beta flat before input = value := by
  have owner := EarlyInnerOwners.owner_eq_of_visible_input flat client result execution good contains
    noPrediction boundary before after left right head tail sameRun query queryValue visible input firstReply first embedded
  have unowned := EarlyInnerOwners.first_reply_owner_none flat client result execution good noCollision
    input firstReply value first second
  have cached := CausalAliases.actual_cached flat client result execution good
  have member := execution
  rw [program, FlatAgreement.fixed_run] at member
  have coherent := (FlatAgreement.run_facts flat client.withQueryLog (empty Outer Middle)
    (empty_invariant Outer Middle) (FlatAgreement.consistent_empty flat) result member).1 good
  exact cached_digest alpha beta flat result.2 coherent valid before input firstReply value
    (cached _ first) (cached _ second) (owner.trans (congrArg (fun cache => cache.owner input)
      (PrefixCache.boundary_replay boundary before left head))) unowned

/-- In the factored table experiment, the result's execution support and
alpha/beta consistency are proved, rather than supplied as new premises. -/
theorem table_digest {Result : Type} (alpha : Outer → Middle) (beta : Middle → Middle)
    (flat : Outer → Middle) (client : OracleComp (spec Outer Middle) Result)
    (result : (Result × QueryLog (spec Outer Middle)) × Cache Outer Middle)
    (returned : result = (simulateQ (DeferredPrivateTables.answer alpha beta flat) client.withQueryLog).run
      (empty Outer Middle)) (good : result.2.failed = false)
    (contains : (Outer ⊕ Middle) → Middle → Prop)
    (noPrediction : ¬ CausalAliases.Prediction contains result.1.2)
    (noCollision : ¬ CausalAliases.Collision result.1.2)
    (boundary : Cache Outer Middle) (before after : QueryLog (spec Outer Middle))
    (left right : QueryLog (externalSpec Outer Middle))
    (head : Steps (empty Outer Middle) before left boundary)
    (tail : Steps boundary after right result.2) (sameRun : result.1.2 = before ++ after)
    (query : Outer ⊕ Middle) (queryValue : Middle)
    (visible : (⟨query, queryValue⟩ : Sigma (spec Outer Middle)) ∈ before)
    (input firstReply value : Middle) (embedded : contains query input)
    (first : (⟨Sum.inr input, firstReply⟩ : Sigma (spec Outer Middle)) ∈ result.1.2)
    (second : (⟨Sum.inr firstReply, value⟩ : Sigma (spec Outer Middle)) ∈ result.1.2) :
    digest beta flat before input = value := by
  have facts := table_facts alpha beta flat client
  change _ ∧ _ at facts
  rw [← returned] at facts
  exact observed_digest alpha beta flat client result facts.1 good facts.2 contains noPrediction noCollision
    boundary before after left right head tail sameRun query queryValue visible input firstReply value embedded first second

end PQSBImprove.Security.InnerSelector
