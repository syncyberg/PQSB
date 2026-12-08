/- Move the original client's private coins before the factored oracle,
then append exactly one deterministic completion. The full original return,
ordered raw log and final cache are preserved. The appended probes do not
sample another private tree or introduce a second completion charge. -/
import PQSBImprove.Security.CompletionExecution

set_option maxRecDepth 4096

namespace PQSBImprove.Security.PrivateCompletion
open OracleComp OracleSpec LazyDoubleHash LazyDoubleHashFlat PrivateBlockPrefix

section Generic
variable {Outer Middle Result Final : Type} [DecidableEq Outer] [DecidableEq Middle]

def rawRoute : QueryImpl (spec Outer Middle) (OracleComp (clientSpec Outer Middle)) :=
  ⟨fun query => (clientSpec Outer Middle).query (.inr query)⟩

def liftRaw (client : OracleComp (spec Outer Middle) Result) : Client Outer Middle Result :=
  simulateQ rawRoute client

omit [DecidableEq Outer] [DecidableEq Middle] in
@[simp] theorem liftRaw_pure (result : Result) :
    liftRaw (Outer := Outer) (Middle := Middle) (pure result) = pure result := rfl

omit [DecidableEq Outer] [DecidableEq Middle] in
theorem liftRaw_query (query : Outer ⊕ Middle)
    (next : Middle → OracleComp (spec Outer Middle) Result) :
    liftRaw (liftM ((spec Outer Middle).query query) >>= next) =
      (liftM ((clientSpec Outer Middle).query (.inr query)) >>= fun value => liftRaw (next value)) := by
  simp only [liftRaw, simulateQ_bind, simulateQ_spec_query, rawRoute]
  rfl

theorem run_liftRaw (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (client : OracleComp (spec Outer Middle) Result) (cache : Cache Outer Middle) :
    PrivatePrefixCounting.run alpha beta flat (liftRaw client) cache =
      pure (PrefixCounting.observation alpha beta flat client cache) := by
  induction client using OracleComp.inductionOn generalizing cache with
  | pure result => rfl
  | query_bind query next ih =>
    simp only [liftRaw_query, PrivatePrefixCounting.run_raw, ih, map_pure,
      PrefixCounting.observation_query]
    rfl

omit [DecidableEq Outer] [DecidableEq Middle] in
theorem liftRaw_bound (client : OracleComp (spec Outer Middle) Result) (queries : Nat)
    (bounded : IsTotalQueryBound client queries) :
    IsQueryBoundP (liftRaw client) (fun query => query.isRight) queries := by
  induction client using OracleComp.inductionOn generalizing queries with
  | pure result => trivial
  | query_bind query next ih =>
    rw [liftRaw_query, isQueryBoundP_query_bind_iff]
    exact ⟨by simpa using bounded.1, fun value => ih value (queries - 1) (bounded.2 value)⟩

variable [Fintype Middle]

/-- The sampled trees represent only the original client. Its deterministic
post-processing is appended once after each tree's actual return. -/
theorem post_law (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (client : Client Outer Middle Result) (post : Result → OracleComp (spec Outer Middle) Final)
    (cache : Cache Outer Middle) :
    (fun tree => PrefixCounting.observation alpha beta flat (tree >>= post) cache) <$>
      PrivateQueryBound.trees client =ᵈ
    PrivatePrefixCounting.run alpha beta flat (client >>= fun result => liftRaw (post result)) cache := by
  induction client using OracleComp.inductionOn generalizing cache with
  | pure result => simp only [PrivateQueryBound.trees_pure, map_pure, pure_bind, run_liftRaw]; rfl
  | query_bind query next ih =>
    cases query with
    | inl coin =>
      simp only [PrivateQueryBound.trees_coin, map_bind, bind_assoc, PrivatePrefixCounting.run_coin]
      apply EvalDistEq.bind_right
      intro value
      exact ih value cache
    | inr input =>
      simp only [PrivateQueryBound.trees_flat, map_bind, map_pure, bind_assoc,
        PrivatePrefixCounting.run_raw]
      let replied := (DeferredPrivateTables.answer alpha beta flat input).run cache
      have selected := (PrivateQueryBound.family_read
        (fun value : Middle => PrivateQueryBound.trees (next value)) replied.1).map
          (fun tree => PrivatePrefixCounting.push ⟨input, replied.1⟩
            (PrefixCounting.observation alpha beta flat (tree >>= post) replied.2))
      have continued := (ih replied.1 replied.2).map (PrivatePrefixCounting.push ⟨input, replied.1⟩)
      simp only [Functor.map_map] at continued
      simpa only [PrefixCounting.observation_query, PrivatePrefixCounting.push, replied,
        Functor.map_map, Function.comp_def, map_eq_bind_pure_comp, bind_assoc, pure_bind] using
        selected.trans continued

omit [DecidableEq Outer] [DecidableEq Middle] in
/-- The private draws remain free in the raw-query budget. -/
theorem post_bound (client : Client Outer Middle Result)
    (post : Result → OracleComp (spec Outer Middle) Final) (queries extra : Nat)
    (bounded : IsQueryBoundP client (fun query => query.isRight) queries)
    (postBound : ∀ result, IsTotalQueryBound (post result) extra)
    (tree : OracleComp (spec Outer Middle) Result) (sampled : tree ∈ support (PrivateQueryBound.trees client)) :
    IsTotalQueryBound (tree >>= post) (queries + extra) :=
  isTotalQueryBound_bind (PrivateQueryBound.trees_bound client queries bounded tree sampled) postBound

end Generic

section Bytes
open Selection Segwit Transaction TypedHashChain ByteDoubleHash WitnessLocality CompletionExecution
variable {bound : Nat} {Result : Type}

def byteRoute (enough : 32 ≤ bound) : QueryImpl (splitSpec bound) (OracleComp (byteSpec bound)) :=
  ⟨fun query => (byteSpec bound).query ((queryEquiv bound enough).symm query)⟩

def uncompile (enough : 32 ≤ bound) (client : OracleComp (splitSpec bound) Result) :
    OracleComp (byteSpec bound) Result := simulateQ (byteRoute enough) client

theorem compile_uncompile (enough : 32 ≤ bound) (client : OracleComp (splitSpec bound) Result) :
    compile bound enough (uncompile enough client) = client := by
  induction client using OracleComp.inductionOn with
  | pure result => rfl
  | query_bind query next ih =>
    simp only [uncompile, simulateQ_bind, simulateQ_spec_query, byteRoute, compile,
      ByteDoubleHash.route]
    change (liftM ((splitSpec bound).query ((queryEquiv bound enough) ((queryEquiv bound enough).symm query))) >>=
      fun value => compile bound enough (uncompile enough (next value))) = _
    rw [Equiv.apply_symm_apply]
    exact congrArg (fun next => liftM ((splitSpec bound).query query) >>= next) (funext ih)

theorem uncompile_bound (enough : 32 ≤ bound) (client : OracleComp (splitSpec bound) Result)
    (queries : Nat) (bounded : IsTotalQueryBound client queries) :
    IsTotalQueryBound (uncompile enough client) queries := by
  apply bounded.simulateQ_of_step
  intro query
  simp [byteRoute, IsTotalQueryBound]

/-- Append actual two-call digest probes and return the original complete
result. Input repetitions and exactly-32-byte components remain literal. -/
def post (enough : 32 ≤ bound) (metadata : Result → Metadata bound) (result : Result) :
    OracleComp (splitSpec bound) Result :=
  compile bound enough (do
    let _ ← simulateQ (shaRoute enough) (probeList (metadata result).requests)
    pure result)

def complete (enough : 32 ≤ bound) (metadata : Result → Metadata bound)
    (client : Client (Outside32 bound) Middle Result) : Client (Outside32 bound) Middle Result :=
  client >>= fun result => liftRaw (post enough metadata result)

theorem post_budget (enough : 32 ≤ bound) (metadata : Result → Metadata bound) (result : Result) :
    IsTotalQueryBound (post enough metadata result) 58 := by
  apply compile_budget
  have bound := completion_budget enough metadata (pure result) 0 (by trivial)
  simpa only [shaComplete, pure_bind, Nat.zero_add] using bound

theorem compile_completed (enough : 32 ≤ bound) (metadata : Result → Metadata bound)
    (tree : OracleComp (splitSpec bound) Result) :
    compile bound enough (shaComplete enough (fun result => (metadata result).requests) (uncompile enough tree)) =
      tree >>= post enough metadata := by
  change simulateQ (ByteDoubleHash.route bound enough)
    (uncompile enough tree >>= fun result =>
      simulateQ (shaRoute enough) (probeList (metadata result).requests) >>= fun _ => pure result) = _
  rw [simulateQ_bind]
  change compile bound enough (uncompile enough tree) >>= _ = _
  rw [compile_uncompile]
  rfl

/-- Exact private-client law for the one concrete witness/component
completion. Trees are sampled independently before the oracle answers. -/
theorem completed_law (enough : 32 ≤ bound) (alpha : Outside32 bound → Middle)
    (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (metadata : Result → Metadata bound) (client : Client (Outside32 bound) Middle Result) :
    (fun tree => CompletionExecution.execution enough alpha beta flat metadata (uncompile enough tree)) <$>
      PrivateQueryBound.trees client =ᵈ
      PrivatePrefixCounting.run alpha beta flat (complete enough metadata client) (empty _ _) := by
  simpa only [CompletionExecution.execution, compile_completed, complete] using
    post_law alpha beta flat client (post enough metadata) (empty _ _)

theorem completed_tree_budget (enough : 32 ≤ bound) (metadata : Result → Metadata bound)
    (client : Client (Outside32 bound) Middle Result) (queries : Nat)
    (bounded : IsQueryBoundP client (fun query => query.isRight) queries)
    (tree : OracleComp (splitSpec bound) Result) (sampled : tree ∈ support (PrivateQueryBound.trees client)) :
    IsTotalQueryBound
      (compile bound enough (shaComplete enough (fun result => (metadata result).requests) (uncompile enough tree)))
      (queries + 58) := by
  rw [compile_completed]
  exact post_bound client (post enough metadata) queries 58 bounded (post_budget enough metadata) tree sampled

theorem completed_client_budget (enough : 32 ≤ bound) (metadata : Result → Metadata bound)
    (client : Client (Outside32 bound) Middle Result) (queries : Nat)
    (bounded : IsQueryBoundP client (fun query => query.isRight) queries) :
    IsQueryBoundP (complete enough metadata client) (fun query => query.isRight) (queries + 58) :=
  isQueryBoundP_bind bounded (fun result _ => liftRaw_bound _ 58 (post_budget enough metadata result))

theorem post_value (enough : 32 ≤ bound) (alpha : Outside32 bound → Middle)
    (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (metadata : Result → Metadata bound) (result : Result) (cache : Cache (Outside32 bound) Middle) :
    ((simulateQ (DeferredPrivateTables.answer alpha beta flat) (post enough metadata result)).run cache).1 = result := by
  simp only [post, compile, simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure]
  rfl

theorem observation_value (alpha : Outside32 bound → Middle)
    (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (client : OracleComp (splitSpec bound) Result) (cache : Cache (Outside32 bound) Middle) :
    (PrefixCounting.observation alpha beta flat client cache).1.1 =
      ((simulateQ (DeferredPrivateTables.answer alpha beta flat) client).run cache).1 := by
  induction client using OracleComp.inductionOn generalizing cache with
  | pure result => rfl
  | query_bind query next ih =>
    simp only [PrefixCounting.observation_query, simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    exact ih _ _

theorem completed_value (enough : 32 ≤ bound) (alpha : Outside32 bound → Middle)
    (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (metadata : Result → Metadata bound) (tree : OracleComp (splitSpec bound) Result)
    (cache : Cache (Outside32 bound) Middle) :
    (PrefixCounting.observation alpha beta flat (tree >>= post enough metadata) cache).1.1 =
      (PrefixCounting.observation alpha beta flat tree cache).1.1 := by
  induction tree using OracleComp.inductionOn generalizing cache with
  | pure result =>
    rw [pure_bind, PrefixCounting.observation_pure]
    exact (observation_value alpha beta flat (post enough metadata result) cache).trans
      (post_value enough alpha beta flat metadata result cache)
  | query_bind query next ih =>
    simp only [bind_assoc, PrefixCounting.observation_query]
    exact ih _ _

/-- Even the full arbitrary original result has exactly the same law.
Only the diagnostic log and cache acquire the appended probe observations. -/
theorem result_law (enough : 32 ≤ bound) (alpha : Outside32 bound → Middle)
    (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (metadata : Result → Metadata bound) (client : Client (Outside32 bound) Middle Result) :
    (fun result => result.1.1) <$> PrivatePrefixCounting.run alpha beta flat (complete enough metadata client) (empty _ _) =ᵈ
      (fun result => result.1.1) <$> PrivatePrefixCounting.run alpha beta flat client (empty _ _) := by
  have completed := (post_law alpha beta flat client (post enough metadata) (empty _ _)).symm.map
    (fun result => result.1.1)
  have original := (PrivatePrefixCounting.trees_logged_law alpha beta flat client (empty _ _)).map
    (fun result => result.1.1)
  simp only [Functor.map_map, completed_value] at completed original
  exact completed.trans original

/-- Every supported actual completed observation has an originating
independent original tree with the same complete result, raw log and cache. -/
theorem supported_tree (enough : 32 ≤ bound) (alpha : Outside32 bound → Middle)
    (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (metadata : Result → Metadata bound) (client : Client (Outside32 bound) Middle Result)
    (queries : Nat) (bounded : IsQueryBoundP client (fun query => query.isRight) queries)
    (result : PrivatePrefixCounting.RawObservation (Outside32 bound) Middle Result)
    (returned : result ∈ support (PrivatePrefixCounting.run alpha beta flat (complete enough metadata client) (empty _ _))) :
    ∃ tree ∈ support (PrivateQueryBound.trees client),
      CompletionExecution.execution enough alpha beta flat metadata (uncompile enough tree) = result ∧
      IsTotalQueryBound (uncompile enough tree) queries := by
  rw [← support_eq_of_evalDistEq (completed_law enough alpha beta flat metadata client), support_map] at returned
  obtain ⟨tree, present, same⟩ := returned
  exact ⟨tree, present, same, uncompile_bound enough tree queries
    (PrivateQueryBound.trees_bound client queries bounded tree present)⟩

/-- The concrete Completion object exists for each actual supported good
private run with checked returned addresses. No same-run equality or probe
inclusion is supplied by the caller. The chosen client is only the original
private tree; its completion is still performed once. -/
theorem completion_exists (enough : 32 ≤ bound) (alpha : Outside32 bound → Middle)
    (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (metadata : Result → Metadata bound) (client : Client (Outside32 bound) Middle Result)
    (queries : Nat) (bounded : IsQueryBoundP client (fun query => query.isRight) queries)
    (result : PrivatePrefixCounting.RawObservation (Outside32 bound) Middle Result)
    (returned : result ∈ support (PrivatePrefixCounting.run alpha beta flat (complete enough metadata client) (empty _ _)))
    (good : result.2.failed = false) (ripemd : Bytes → Fin 20 → UInt8) (context : Sighash.Context)
    (references : Fin 113 → Segwit.ReferenceOpening) (first : Nat) (pub : Bytes) (trace : WitnessTrace)
    (checked : (metadata result.1.1).Interprets (algorithms (byteSource enough result.2) ripemd)
      context references first pub trace)
    (fits : Sighash.CanonicalFields.blockBound
      (referencePool (algorithms (byteSource enough result.2) ripemd).scriptHash references) first pub ≤ bound) :
    ∃ original : OracleComp (byteSpec bound) Result, IsTotalQueryBound original queries ∧
      ∃ data : AcceptedPrefix.Completion bound Result (algorithms (byteSource enough result.2) ripemd)
          context references first pub trace,
        data.client = original ∧ data.alpha = alpha ∧ data.beta = beta ∧ data.cache = result.2 ∧
        evalWithAnswerFn (QueryImpl.ofFn data.source) original = result.1.1 := by
  obtain ⟨tree, _, same, budget⟩ := supported_tree enough alpha beta flat metadata client queries bounded result returned
  subst result
  let data := CompletionExecution.completion enough alpha beta flat metadata (uncompile enough tree)
    good ripemd context references first pub trace checked fits
  refine ⟨uncompile enough tree, budget, data, rfl, rfl, rfl, rfl, ?_⟩
  have replayed := completed_replay enough alpha beta flat (fun result => (metadata result).requests)
    (uncompile enough tree) good
  exact congrArg (fun observation => observation.1.1) replayed

end Bytes

end PQSBImprove.Security.PrivateCompletion
