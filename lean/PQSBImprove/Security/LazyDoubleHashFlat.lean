/- Factor the lazy simulator through an independent flat digest oracle.
Only private uniform sampling and flat-oracle queries occur in the external
simulator. The shadow flat cache records answers it has already observed; it
is not a supplied full random table. A synchronization invariant relates that
shadow to the actual lazy flat-oracle cache. -/
import PQSBImprove.Security.LazyDoubleHash
import PQSBImprove.Security.LazyDoubleHashBounds

namespace PQSBImprove.Security.LazyDoubleHashFlat
open OracleComp OracleSpec LazyDoubleHash

abbrev flatSpec (Outer Middle : Type) : OracleSpec Outer := OracleSpec.ofFn (fun _ => Middle)
abbrev externalSpec (Outer Middle : Type) := unifSpec + flatSpec Outer Middle

section Simulator
variable {Outer Middle : Type} [DecidableEq Outer] [DecidableEq Middle] [SampleableType Middle]

def externalFirst (outer : Outer) :
    StateT (Cache Outer Middle) (OracleComp (externalSpec Outer Middle)) Middle :=
  fun cache => match cache.first outer with
    | some middle => pure (middle, cache)
    | none => (fun middle => (middle, recordFirst cache outer middle)) <$>
        (liftM ($ᵗ Middle) : OracleComp (externalSpec Outer Middle) Middle)

def externalSecond (middle : Middle) :
    StateT (Cache Outer Middle) (OracleComp (externalSpec Outer Middle)) Middle :=
  fun cache => match cache.owner middle with
    | none => match cache.second middle with
      | some value => pure (value, cache)
      | none => (fun value => (value, recordSecond cache middle value)) <$>
          (liftM ($ᵗ Middle) : OracleComp (externalSpec Outer Middle) Middle)
    | some outer => match cache.flat outer with
      | some value => pure (value, cache)
      | none => (fun value => (value, recordSecond cache middle value)) <$>
          (externalSpec Outer Middle).query (.inr outer)

def external : QueryImpl (spec Outer Middle)
    (StateT (Cache Outer Middle) (OracleComp (externalSpec Outer Middle))) :=
  ⟨Sum.elim externalFirst externalSecond⟩

def compiled : QueryImpl (spec Outer Middle)
    (StateT (Cache Outer Middle × (flatSpec Outer Middle).QueryCache) ProbComp) :=
  ((flatSpec Outer Middle).romImpl.mapStateTBase external).flattenStateT

def Synchronized (state : Cache Outer Middle × (flatSpec Outer Middle).QueryCache) : Prop :=
  ∀ outer, state.2 outer = state.1.flat outer

theorem compiled_first (outer : Outer) (cache : Cache Outer Middle)
    (flat : (flatSpec Outer Middle).QueryCache) :
    (compiled (.inl outer)).run (cache, flat) =
      match cache.first outer with
      | some middle => pure (middle, (cache, flat))
      | none => (fun middle => (middle, (recordFirst cache outer middle, flat))) <$> ($ᵗ Middle) := by
  change (fun result : (Middle × Cache Outer Middle) × (flatSpec Outer Middle).QueryCache =>
    (result.1.1, (result.1.2, result.2))) <$>
    (simulateQ (flatSpec Outer Middle).romImpl (externalFirst outer cache)).run flat = _
  cases found : cache.first outer with
  | some middle =>
    simp only [externalFirst, found, simulateQ_pure, StateT.run_pure, map_pure]
  | none =>
    simp only [externalFirst, found, simulateQ_map, StateT.run_map,
      simulateQ_romImpl_liftM_run, Functor.map_map]

theorem compiled_second (middle : Middle) (cache : Cache Outer Middle)
    (flat : (flatSpec Outer Middle).QueryCache) :
    (compiled (.inr middle)).run (cache, flat) =
      match cache.owner middle with
      | none => match cache.second middle with
        | some value => pure (value, (cache, flat))
        | none => (fun value => (value, (recordSecond cache middle value, flat))) <$> ($ᵗ Middle)
      | some outer => match cache.flat outer with
        | some value => pure (value, (cache, flat))
        | none => (fun result => (result.1, (recordSecond cache middle result.1, result.2))) <$>
            ((flatSpec Outer Middle).randomOracle outer).run flat := by
  change (fun result : (Middle × Cache Outer Middle) × (flatSpec Outer Middle).QueryCache =>
    (result.1.1, (result.1.2, result.2))) <$>
    (simulateQ (flatSpec Outer Middle).romImpl (externalSecond middle cache)).run flat = _
  cases owner : cache.owner middle with
  | none =>
    cases found : cache.second middle with
    | some value =>
      simp only [externalSecond, owner, found, simulateQ_pure, StateT.run_pure, map_pure]
    | none =>
      simp only [externalSecond, owner, found, simulateQ_map, StateT.run_map,
        simulateQ_romImpl_liftM_run, Functor.map_map]
  | some outer =>
    cases found : cache.flat outer with
    | some value =>
      simp only [externalSecond, owner, found, simulateQ_pure, StateT.run_pure, map_pure]
    | none =>
      simp only [externalSecond, owner, found, simulateQ_map, simulateQ_spec_query,
        romImpl_apply_inr, StateT.run_map, Functor.map_map]

theorem compiled_second_sync (middle : Middle) (cache : Cache Outer Middle)
    (flat : (flatSpec Outer Middle).QueryCache) (synced : Synchronized (cache, flat)) :
    (compiled (.inr middle)).run (cache, flat) =
      match cache.owner middle with
      | none => match cache.second middle with
        | some value => pure (value, (cache, flat))
        | none => (fun value => (value, (recordSecond cache middle value, flat))) <$> ($ᵗ Middle)
      | some outer => match cache.flat outer with
        | some value => pure (value, (cache, flat))
        | none => (fun value => (value, (recordSecond cache middle value,
            flat.cacheQuery outer value))) <$> ($ᵗ Middle) := by
  rw [compiled_second]
  cases owner : cache.owner middle with
  | none => rfl
  | some outer =>
    dsimp only
    cases found : cache.flat outer with
    | some value => rfl
    | none =>
      dsimp only
      rw [randomOracle.run_eq, synced outer, found]
      simp only [map_bind, map_pure]
      rw [map_eq_bind_pure_comp]
      rfl

omit [SampleableType Middle] in
theorem sync_first {cache : Cache Outer Middle} {flat : (flatSpec Outer Middle).QueryCache}
    (synced : Synchronized (cache, flat)) (outer : Outer) (middle : Middle) :
    Synchronized (recordFirst cache outer middle, flat) := synced

omit [SampleableType Middle] in
theorem sync_second_unowned {cache : Cache Outer Middle} {flat : (flatSpec Outer Middle).QueryCache}
    (synced : Synchronized (cache, flat)) (middle value : Middle) (owner : cache.owner middle = none) :
    Synchronized (recordSecond cache middle value, flat) := by
  intro outer
  simpa only [recordSecond, owner] using synced outer

omit [SampleableType Middle] in
theorem sync_second_owned {cache : Cache Outer Middle} {flat : (flatSpec Outer Middle).QueryCache}
    (synced : Synchronized (cache, flat)) (middle value : Middle) (outer : Outer)
    (owner : cache.owner middle = some outer) :
    Synchronized (recordSecond cache middle value, flat.cacheQuery outer value) := by
  intro other
  by_cases same : other = outer
  · subst other
    simp only [QueryCache.cacheQuery_self, recordSecond, owner, Function.update_self]
  · rw [QueryCache.cacheQuery_of_ne flat value same]
    simpa only [recordSecond, owner, Function.update_of_ne same] using synced other

theorem compiled_invariant : QueryImpl.PreservesInv
    (compiled (Outer := Outer) (Middle := Middle)) Synchronized := by
  intro query state synced result member
  obtain ⟨cache, flat⟩ := state
  cases query with
  | inl outer =>
    rw [compiled_first] at member
    cases found : cache.first outer with
    | some middle =>
      simp only [found, mem_support_pure_iff] at member
      subst result
      exact synced
    | none =>
      simp only [found, support_map, Set.mem_image] at member
      obtain ⟨middle, _, rfl⟩ := member
      exact sync_first synced outer middle
  | inr middle =>
    rw [compiled_second_sync middle cache flat synced] at member
    cases owner : cache.owner middle with
    | none =>
      cases found : cache.second middle with
      | some value =>
        simp only [owner, found, mem_support_pure_iff] at member
        subst result
        exact synced
      | none =>
        simp only [owner, found, support_map, Set.mem_image] at member
        obtain ⟨value, _, rfl⟩ := member
        exact sync_second_unowned synced middle value owner
    | some outer =>
      cases found : cache.flat outer with
      | some value =>
        simp only [owner, found, mem_support_pure_iff] at member
        subst result
        exact synced
      | none =>
        simp only [owner, found, support_map, Set.mem_image] at member
        obtain ⟨value, _, rfl⟩ := member
        exact sync_second_owned synced middle value outer owner

theorem compiled_step_projection (query : Outer ⊕ Middle)
    (state : Cache Outer Middle × (flatSpec Outer Middle).QueryCache) (synced : Synchronized state) :
    Prod.map id Prod.fst <$> (compiled query).run state = (ideal query).run state.1 := by
  obtain ⟨cache, flat⟩ := state
  cases query with
  | inl outer =>
    rw [compiled_first]
    change _ = firstStep outer cache
    cases found : cache.first outer <;>
      simp only [found, firstStep, map_pure, Functor.map_map, Prod.map_apply, id_eq]
  | inr middle =>
    rw [compiled_second_sync middle cache flat synced]
    change _ = idealSecond middle cache
    cases owner : cache.owner middle with
    | none =>
      cases found : cache.second middle <;>
        simp only [owner, found, idealSecond, realSecond, map_pure, Functor.map_map, Prod.map_apply, id_eq]
    | some outer =>
      cases found : cache.flat outer <;>
        simp only [owner, found, idealSecond, map_pure, Functor.map_map, Prod.map_apply, id_eq]

theorem compiled_run_projection {Result : Type} (client : OracleComp (spec Outer Middle) Result)
    (state : Cache Outer Middle × (flatSpec Outer Middle).QueryCache) (synced : Synchronized state) :
    Prod.map id Prod.fst <$> (simulateQ compiled client).run state =
      (simulateQ ideal client).run state.1 :=
  map_run_simulateQ_eq_of_query_map_eq_inv' compiled ideal Synchronized Prod.fst
    compiled_invariant compiled_step_projection client state synced

theorem compiled_return_eq {Result : Type} (client : OracleComp (spec Outer Middle) Result)
    (state : Cache Outer Middle × (flatSpec Outer Middle).QueryCache) (synced : Synchronized state) :
    (simulateQ compiled client).run' state = (simulateQ ideal client).run' state.1 :=
  run'_simulateQ_eq_of_query_map_eq_inv' compiled ideal Synchronized Prod.fst
    compiled_invariant compiled_step_projection client state synced

def program {Result : Type} (client : OracleComp (spec Outer Middle) Result) :
    OracleComp (externalSpec Outer Middle) (Result × Cache Outer Middle) :=
  (simulateQ external client).run (empty Outer Middle)

/-- The simulator's actual flat-oracle execution equals the internal ideal
handler, retaining its complete result and cache. The external cache starts
empty and is neither chosen as a function of nor revealed to private coins. -/
theorem external_run_eq {Result : Type} (client : OracleComp (spec Outer Middle) Result) :
    (simulateQ (flatSpec Outer Middle).romImpl (program client)).run' ∅ =
      (simulateQ ideal client).run (empty Outer Middle) := by
  unfold program
  rw [StateT.run'_eq, simulateQ_mapStateTBase_run_eq_map_flattenStateT]
  simp only [Functor.map_map]
  change Prod.map id Prod.fst <$> (simulateQ compiled client).run (empty Outer Middle, ∅) = _
  exact compiled_run_projection client (empty Outer Middle, ∅) (fun _ => rfl)

/-- One raw query makes at most one flat digest query. Private uniform
sampling is accounted for by its separate oracle summand. -/
theorem external_step_bound (query : Outer ⊕ Middle) (cache : Cache Outer Middle) :
    IsQueryBoundP ((external query).run cache) (fun query => query.isRight) 1 := by
  cases query with
  | inl outer =>
    change IsQueryBoundP (externalFirst outer cache) _ _
    unfold externalFirst
    cases cache.first outer with
    | some middle => simp
    | none =>
      rw [isQueryBoundP_map_iff]
      exact (isQueryBoundP_liftM_isRight ($ᵗ Middle)).mono (by decide)
  | inr middle =>
    change IsQueryBoundP (externalSecond middle cache) _ _
    unfold externalSecond
    cases cache.owner middle with
    | none =>
      cases cache.second middle with
      | some value => simp
      | none =>
        rw [isQueryBoundP_map_iff]
        exact (isQueryBoundP_liftM_isRight ($ᵗ Middle)).mono (by decide)
    | some outer =>
      dsimp only
      cases cache.flat outer with
      | some value => simp
      | none => simp

theorem program_query_bound {Result : Type} (client : OracleComp (spec Outer Middle) Result)
    (queries : Nat) (bounded : IsTotalQueryBound client queries) :
    IsQueryBoundP (program client) (fun query => query.isRight) queries := by
  exact (bounded.isQueryBoundP (p := fun _ => True)).simulateQ_run_of_step
    (fun query _ cache => external_step_bound query cache)
    (fun _ impossible => (impossible trivial).elim) (empty Outer Middle)

variable [Fintype Outer]

/-- Exact factorization into a uniform flat table sampled first and private
randomness sampled during the external simulation. The client remains fully
adaptive and receives all original raw SHA replies, including H1 values. -/
theorem uniform_flat_law {Result : Type} (client : OracleComp (spec Outer Middle) Result) :
    (simulateQ ideal client).run (empty Outer Middle) =ᵈ
      (do let table ← $ᵗ (Outer → Middle)
          simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn table)) (program client)) := by
  let : MeasurableSpace (Result × Cache Outer Middle) := ⊤
  rw [← external_run_eq client]
  apply EvalDistEq.of_evalDist_eq
  simpa only [completeTable_empty] using
    evalDist_simulateQ_romImpl_run'_eq_completeTable (program client) ∅

variable [Fintype Middle]
open scoped ENNReal

/-- A complete raw-query reduction: the real lazy two-domain SHA oracle is
bounded by an independent flat table plus the occupied-address hazard. The
external simulator retains at most one flat query per original raw query.
This theorem alone does not identify a raw accepted-spend event with the
curve-counting event, whose necessary final-message probes remain explicit. -/
theorem random_oracle_flat_bound {Result : Type} (client : OracleComp (spec Outer Middle) Result)
    (queries : Nat) (bounded : IsTotalQueryBound client queries) (event : Result → Prop) :
    Pr{let result ← (simulateQ randomOracle client).run' ∅}[event result] ≤
      Pr{let table ← $ᵗ (Outer → Middle);
         let result ← simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn table)) (program client)}[
        event result.1] +
      ((queries * (queries - 1) : Nat) : ℝ≥0∞) / (2 * Fintype.card Middle) := by
  have bound := LazyDoubleHashBounds.random_oracle_event_bound client queries bounded event
  simp only [StateT.run'_eq, prEvent_map] at bound ⊢
  rw [(uniform_flat_law client).prEvent_eq (fun result => event result.1)] at bound
  simpa only [prEvent_norm] using bound

end Simulator
end PQSBImprove.Security.LazyDoubleHashFlat
