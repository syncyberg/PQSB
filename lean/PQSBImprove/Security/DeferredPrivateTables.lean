/- Defer the lazy double-hash simulator's private samples to independent
finite tables. Alpha supplies fresh outer answers and beta supplies fresh
unowned inner answers. The third table supplies flat digest answers. These
are an ideal-oracle factorization, not a concrete SHA distribution claim.
All cache statements below include failed executions. -/
import PQSBImprove.Security.FlatAgreement
import PQSBImprove.Security.PrivateQueryBound
import VCVio.OracleComp.QueryTracking.RandomOracle.EagerTable

namespace PQSBImprove.Security.DeferredPrivateTables
open OracleComp OracleSpec LazyDoubleHash LazyDoubleHashFlat

variable {Outer Middle : Type} [DecidableEq Outer] [DecidableEq Middle]

/-- Fully deterministic handler after the three tables have been fixed. -/
def answer (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle) :
    QueryImpl (spec Outer Middle) (StateT (Cache Outer Middle) Id) := ⟨fun query cache =>
  match query with
  | .inl outer => match cache.first outer with
    | some value => (value, cache)
    | none => (alpha outer, recordFirst cache outer (alpha outer))
  | .inr middle => match cache.owner middle with
    | none => match cache.second middle with
      | some value => (value, cache)
      | none => (beta middle, recordSecond cache middle (beta middle))
    | some outer => match cache.flat outer with
      | some value => (value, cache)
      | none => (flat outer, recordSecond cache middle (flat outer))⟩

structure Consistent (alpha : Outer → Middle) (beta : Middle → Middle)
    (flat : Outer → Middle) (cache : Cache Outer Middle) : Prop where
  first : ∀ outer value, cache.first outer = some value → alpha outer = value
  second : ∀ middle value, cache.owner middle = none → cache.second middle = some value → beta middle = value
  flat : FlatAgreement.Consistent flat cache

omit [DecidableEq Outer] [DecidableEq Middle] in
theorem consistent_empty (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle) :
    Consistent alpha beta flat (empty Outer Middle) := by
  constructor
  · intro a b h; cases h
  · intro a b _ h; cases h
  · intro a b h; cases h

theorem consistent_first {alpha : Outer → Middle} {beta : Middle → Middle} {flat : Outer → Middle}
    {cache : Cache Outer Middle} (valid : Consistent alpha beta flat cache) (outer : Outer) :
    Consistent alpha beta flat (recordFirst cache outer (alpha outer)) := by
  constructor
  · intro other value known
    by_cases same : other = outer
    · subst other; simpa only [recordFirst, Function.update_self, Option.some.injEq] using known
    · exact valid.first other value (by simpa only [recordFirst, Function.update_of_ne same] using known)
  · intro middle value unowned known
    by_cases same : middle = alpha outer
    · subst middle; simp only [recordFirst, Function.update_self] at unowned; cases unowned
    · exact valid.second middle value
        (by simpa only [recordFirst, Function.update_of_ne same] using unowned) known
  · exact valid.flat

theorem consistent_second {alpha : Outer → Middle} {beta : Middle → Middle} {flat : Outer → Middle}
    {cache : Cache Outer Middle} (valid : Consistent alpha beta flat cache) (middle value : Middle)
    (answerEq : match cache.owner middle with | none => beta middle = value | some outer => flat outer = value) :
    Consistent alpha beta flat (recordSecond cache middle value) := by
  constructor
  · exact valid.first
  · intro other found unowned known
    change cache.owner other = none at unowned
    by_cases same : other = middle
    · subst other
      have equal : value = found := by simpa only [recordSecond, Function.update_self, Option.some.injEq] using known
      rw [unowned] at answerEq
      exact answerEq.trans equal
    · exact valid.second other found unowned
        (by simpa only [recordSecond, Function.update_of_ne same] using known)
  · apply FlatAgreement.consistent_second valid.flat middle value
    intro outer owner
    simpa only [owner] using answerEq

theorem answer_consistent (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (query : Outer ⊕ Middle) (cache : Cache Outer Middle) (valid : Consistent alpha beta flat cache) :
    Consistent alpha beta flat ((answer alpha beta flat query).run cache).2 := by
  cases query with
  | inl outer =>
    change Consistent alpha beta flat (match cache.first outer with
      | some value => (value, cache) | none => (alpha outer, recordFirst cache outer (alpha outer))).2
    cases cache.first outer
    · exact consistent_first valid outer
    · exact valid
  | inr middle =>
    change Consistent alpha beta flat (match cache.owner middle with
      | none => match cache.second middle with
        | some value => (value, cache) | none => (beta middle, recordSecond cache middle (beta middle))
      | some outer => match cache.flat outer with
        | some value => (value, cache) | none => (flat outer, recordSecond cache middle (flat outer))).2
    cases owner : cache.owner middle with
    | none =>
      cases cache.second middle
      · exact consistent_second valid middle (beta middle) (by rw [owner])
      · exact valid
    | some outer =>
      dsimp only
      cases cache.flat outer
      · exact consistent_second valid middle (flat outer) (by rw [owner])
      · exact valid

/-- Cached and uncached branches expose the same table answer, without a
no-failure premise. In particular the unowned second layer is beta. -/
theorem answer_value (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (query : Outer ⊕ Middle) (cache : Cache Outer Middle) (valid : Consistent alpha beta flat cache) :
    ((answer alpha beta flat query).run cache).1 =
      match query with
      | .inl outer => alpha outer
      | .inr middle => match cache.owner middle with | none => beta middle | some outer => flat outer := by
  cases query with
  | inl outer =>
    change (match cache.first outer with
      | some value => (value, cache)
      | none => (alpha outer, recordFirst cache outer (alpha outer))).1 = alpha outer
    cases found : cache.first outer with
    | none => rfl
    | some value => exact (valid.first outer value found).symm
  | inr middle =>
    change (match cache.owner middle with
      | none => match cache.second middle with
        | some value => (value, cache) | none => (beta middle, recordSecond cache middle (beta middle))
      | some outer => match cache.flat outer with
        | some value => (value, cache) | none => (flat outer, recordSecond cache middle (flat outer))).1 = _
    dsimp only
    cases owner : cache.owner middle with
    | none =>
      cases found : cache.second middle with
      | none => rfl
      | some value => exact (valid.second middle value owner found).symm
    | some outer =>
      dsimp only
      cases found : cache.flat outer with
      | none => rfl
      | some value => exact (valid.flat outer value found).symm

theorem answer_second_owner (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (middle : Middle) (cache : Cache Outer Middle) :
    ((answer alpha beta flat (.inr middle)).run cache).2.owner = cache.owner := by
  change (match cache.owner middle with
    | none => match cache.second middle with
      | some value => (value, cache) | none => (beta middle, recordSecond cache middle (beta middle))
    | some outer => match cache.flat outer with
      | some value => (value, cache) | none => (flat outer, recordSecond cache middle (flat outer))).2.owner = _
  cases cache.owner middle with
  | none => cases cache.second middle <;> rfl
  | some outer => dsimp only; cases cache.flat outer <;> rfl

theorem run_consistent {Result : Type} (alpha : Outer → Middle) (beta : Middle → Middle)
    (flat : Outer → Middle) (client : OracleComp (spec Outer Middle) Result)
    (cache : Cache Outer Middle) (valid : Consistent alpha beta flat cache) :
    Consistent alpha beta flat ((simulateQ (answer alpha beta flat) client).run cache).2 := by
  induction client using OracleComp.inductionOn generalizing cache with
  | pure result => exact valid
  | query_bind query next ih =>
    change Consistent alpha beta flat
      ((simulateQ (answer alpha beta flat) (next ((answer alpha beta flat query).run cache).1)).run
        ((answer alpha beta flat query).run cache).2).2
    exact ih _ _ (answer_consistent alpha beta flat query cache valid)

/-- Only fresh addresses ask their corresponding private oracle. Owned inner
queries read the independent flat table, including after a failure. -/
def route (flat : Outer → Middle) :
    QueryImpl (spec Outer Middle) (StateT (Cache Outer Middle) (OracleComp (spec Outer Middle))) :=
  ⟨fun query cache => match query with
  | .inl outer => match cache.first outer with
    | some value => pure (value, cache)
    | none => (fun value => (value, recordFirst cache outer value)) <$>
        liftM ((spec Outer Middle).query (.inl outer))
  | .inr middle => match cache.owner middle with
    | none => match cache.second middle with
      | some value => pure (value, cache)
      | none => (fun value => (value, recordSecond cache middle value)) <$>
          liftM ((spec Outer Middle).query (.inr middle))
    | some outer => match cache.flat outer with
      | some value => pure (value, cache)
      | none => pure (flat outer, recordSecond cache middle (flat outer))⟩

/-- Private beta cells need agree with the cache only while unowned. Once
owned, a second-layer answer may deliberately be overwritten by a flat one. -/
structure Synchronized (state : Cache Outer Middle × (spec Outer Middle).QueryCache) : Prop where
  first : ∀ outer, state.2 (.inl outer) = state.1.first outer
  second : ∀ middle, state.1.owner middle = none → state.2 (.inr middle) = state.1.second middle

omit [DecidableEq Outer] [DecidableEq Middle] in
theorem sync_empty : Synchronized (empty Outer Middle, (∅ : (spec Outer Middle).QueryCache)) :=
  ⟨fun _ => rfl, fun _ _ => rfl⟩

theorem sync_first {cache : Cache Outer Middle} {privateCache : (spec Outer Middle).QueryCache}
    (synced : Synchronized (cache, privateCache)) (outer : Outer) (value : Middle) :
    Synchronized (recordFirst cache outer value, privateCache.cacheQuery (.inl outer) value) := by
  constructor
  · intro other
    by_cases same : other = outer
    · subst other; simp only [QueryCache.cacheQuery_self, recordFirst, Function.update_self]
    · rw [QueryCache.cacheQuery_of_ne _ _ (by simpa using same)]
      simpa only [recordFirst, Function.update_of_ne same] using synced.first other
  · intro middle unowned
    have different : middle ≠ value := by
      intro same; subst middle
      simp only [recordFirst, Function.update_self] at unowned
      cases unowned
    rw [QueryCache.cacheQuery_of_ne _ _ (by simp)]
    exact synced.second middle (by simpa only [recordFirst, Function.update_of_ne different] using unowned)

theorem sync_second_unowned {cache : Cache Outer Middle} {privateCache : (spec Outer Middle).QueryCache}
    (synced : Synchronized (cache, privateCache)) (middle value : Middle)
    (_unowned : cache.owner middle = none) :
    Synchronized (recordSecond cache middle value, privateCache.cacheQuery (.inr middle) value) := by
  constructor
  · intro outer
    rw [QueryCache.cacheQuery_of_ne _ _ (by simp)]
    exact synced.first outer
  · intro other owner
    by_cases same : other = middle
    · subst other; simp only [QueryCache.cacheQuery_self, recordSecond, Function.update_self]
    · rw [QueryCache.cacheQuery_of_ne _ _ (by simpa using same)]
      simpa only [recordSecond, Function.update_of_ne same] using synced.second other owner

theorem sync_second_owned {cache : Cache Outer Middle} {privateCache : (spec Outer Middle).QueryCache}
    (synced : Synchronized (cache, privateCache)) (middle value : Middle) (outer : Outer)
    (owned : cache.owner middle = some outer) :
    Synchronized (recordSecond cache middle value, privateCache) := by
  constructor
  · exact synced.first
  · intro other unowned
    have different : other ≠ middle := by
      intro same; subst other
      change cache.owner middle = none at unowned
      rw [owned] at unowned; cases unowned
    simpa only [recordSecond, Function.update_of_ne different] using synced.second other unowned

variable [SampleableType Middle]

def compiled (flat : Outer → Middle) : QueryImpl (spec Outer Middle)
    (StateT (Cache Outer Middle × (spec Outer Middle).QueryCache) ProbComp) :=
  (randomOracle.mapStateTBase (route flat)).flattenStateT

theorem compiled_first (flat : Outer → Middle) (outer : Outer) (cache : Cache Outer Middle)
    (privateCache : (spec Outer Middle).QueryCache) (synced : Synchronized (cache, privateCache)) :
    (compiled flat (.inl outer)).run (cache, privateCache) =
      match cache.first outer with
      | some value => pure (value, (cache, privateCache))
      | none => (fun value => (value, (recordFirst cache outer value,
          privateCache.cacheQuery (.inl outer) value))) <$> ($ᵗ Middle) := by
  unfold compiled
  rw [QueryImpl.flattenStateT_mapStateTBase_apply_run]
  change (fun y : (Middle × Cache Outer Middle) × (spec Outer Middle).QueryCache =>
    (y.1.1, (y.1.2, y.2))) <$>
    (simulateQ randomOracle (match cache.first outer with
      | some value => pure (value, cache)
      | none => (fun value => (value, recordFirst cache outer value)) <$>
          liftM ((spec Outer Middle).query (.inl outer)))).run privateCache = _
  cases found : cache.first outer with
  | some value => simp only [simulateQ_pure, StateT.run_pure, map_pure]
  | none =>
    simp only [simulateQ_map, simulateQ_spec_query, StateT.run_map, Functor.map_map]
    rw [randomOracle.run_eq, synced.first outer, found]
    simp only [map_bind, map_pure]
    rw [map_eq_bind_pure_comp]
    rfl

theorem compiled_second (flat : Outer → Middle) (middle : Middle) (cache : Cache Outer Middle)
    (privateCache : (spec Outer Middle).QueryCache) (synced : Synchronized (cache, privateCache)) :
    (compiled flat (.inr middle)).run (cache, privateCache) =
      match cache.owner middle with
      | none => match cache.second middle with
        | some value => pure (value, (cache, privateCache))
        | none => (fun value => (value, (recordSecond cache middle value,
            privateCache.cacheQuery (.inr middle) value))) <$> ($ᵗ Middle)
      | some outer => match cache.flat outer with
        | some value => pure (value, (cache, privateCache))
        | none => pure (flat outer, (recordSecond cache middle (flat outer), privateCache)) := by
  unfold compiled
  rw [QueryImpl.flattenStateT_mapStateTBase_apply_run]
  change (fun y : (Middle × Cache Outer Middle) × (spec Outer Middle).QueryCache =>
    (y.1.1, (y.1.2, y.2))) <$>
    (simulateQ randomOracle (match cache.owner middle with
      | none => match cache.second middle with
        | some value => pure (value, cache)
        | none => (fun value => (value, recordSecond cache middle value)) <$>
            liftM ((spec Outer Middle).query (.inr middle))
      | some outer => match cache.flat outer with
        | some value => pure (value, cache)
        | none => pure (flat outer, recordSecond cache middle (flat outer)))).run privateCache = _
  cases owner : cache.owner middle with
  | none =>
    cases found : cache.second middle with
    | some value => simp only [simulateQ_pure, StateT.run_pure, map_pure]
    | none =>
      simp only [simulateQ_map, simulateQ_spec_query, StateT.run_map, Functor.map_map]
      rw [randomOracle.run_eq, synced.second middle owner, found]
      simp only [map_bind, map_pure]
      rw [map_eq_bind_pure_comp]
      rfl
  | some outer =>
    dsimp only
    cases cache.flat outer <;> simp only [simulateQ_pure, StateT.run_pure, map_pure]

theorem compiled_invariant (flat : Outer → Middle) :
    QueryImpl.PreservesInv (compiled flat) Synchronized := by
  intro query state synced result member
  obtain ⟨cache, privateCache⟩ := state
  cases query with
  | inl outer =>
    rw [compiled_first flat outer cache privateCache synced] at member
    cases found : cache.first outer with
    | some value =>
      simp only [found, mem_support_pure_iff] at member
      subst result; exact synced
    | none =>
      simp only [found, support_map, Set.mem_image] at member
      obtain ⟨value, _, rfl⟩ := member
      exact sync_first synced outer value
  | inr middle =>
    rw [compiled_second flat middle cache privateCache synced] at member
    cases owner : cache.owner middle with
    | none =>
      cases found : cache.second middle with
      | some value =>
        simp only [owner, found, mem_support_pure_iff] at member
        subst result; exact synced
      | none =>
        simp only [owner, found, support_map, Set.mem_image] at member
        obtain ⟨value, _, rfl⟩ := member
        exact sync_second_unowned synced middle value owner
    | some outer =>
      cases found : cache.flat outer with
      | some value =>
        simp only [owner, found, mem_support_pure_iff] at member
        subst result; exact synced
      | none =>
        simp only [owner, found, mem_support_pure_iff] at member
        subst result
        exact sync_second_owned synced middle (flat outer) outer owner

theorem compiled_step_projection (flat : Outer → Middle) (query : Outer ⊕ Middle)
    (state : Cache Outer Middle × (spec Outer Middle).QueryCache) (synced : Synchronized state) :
    Prod.map id Prod.fst <$> (compiled flat query).run state =
      (FlatAgreement.fixed flat query).run state.1 := by
  obtain ⟨cache, privateCache⟩ := state
  cases query with
  | inl outer =>
    rw [compiled_first flat outer cache privateCache synced, FlatAgreement.fixed_first]
    cases found : cache.first outer <;>
      simp only [firstStep, found, map_pure, Functor.map_map, Prod.map_apply, id_eq]
  | inr middle =>
    rw [compiled_second flat middle cache privateCache synced, FlatAgreement.fixed_second]
    cases cache.owner middle with
    | none =>
      cases found : cache.second middle <;>
        simp only [realSecond, found, map_pure, Functor.map_map, Prod.map_apply, id_eq]
    | some outer =>
      dsimp only
      cases cache.flat outer <;> simp only [map_pure, Prod.map_apply, id_eq]

theorem compiled_run_projection {Result : Type} (flat : Outer → Middle)
    (client : OracleComp (spec Outer Middle) Result)
    (state : Cache Outer Middle × (spec Outer Middle).QueryCache) (synced : Synchronized state) :
    Prod.map id Prod.fst <$> (simulateQ (compiled flat) client).run state =
      (simulateQ (FlatAgreement.fixed flat) client).run state.1 :=
  map_run_simulateQ_eq_of_query_map_eq_inv' (compiled flat) (FlatAgreement.fixed flat)
    Synchronized Prod.fst (compiled_invariant flat) (compiled_step_projection flat) client state synced

def program {Result : Type} (flat : Outer → Middle) (client : OracleComp (spec Outer Middle) Result) :
    OracleComp (spec Outer Middle) (Result × Cache Outer Middle) :=
  (simulateQ (route flat) client).run (empty Outer Middle)

/-- The private-ROM route has exactly the old simulator law, retaining the
full actual result and cache. Instantiating Result with a raw log retains it. -/
theorem private_run_eq {Result : Type} (flat : Outer → Middle)
    (client : OracleComp (spec Outer Middle) Result) :
    (simulateQ randomOracle (program flat client)).run' ∅ =
      (simulateQ (FlatAgreement.fixed flat) client).run (empty Outer Middle) := by
  unfold program
  rw [StateT.run'_eq, simulateQ_mapStateTBase_run_eq_map_flattenStateT]
  simp only [Functor.map_map]
  change Prod.map id Prod.fst <$> (simulateQ (compiled flat) client).run (empty Outer Middle, ∅) = _
  exact compiled_run_projection flat client (empty Outer Middle, ∅) sync_empty

omit [SampleableType Middle] in
theorem table_step (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (query : Outer ⊕ Middle) (cache : Cache Outer Middle) :
    evalWithAnswerFn (QueryImpl.ofFn (Sum.elim alpha beta)) ((route flat query).run cache) =
      (answer alpha beta flat query).run cache := by
  cases query with
  | inl outer =>
    change evalWithAnswerFn _ (match cache.first outer with
      | some value => pure (value, cache)
      | none => (fun value => (value, recordFirst cache outer value)) <$>
          liftM ((spec Outer Middle).query (.inl outer))) = _
    cases found : cache.first outer <;> simp [answer, StateT.run, found, evalWithAnswerFn] <;> rfl
  | inr middle =>
    change evalWithAnswerFn _ (match cache.owner middle with
      | none => match cache.second middle with
        | some value => pure (value, cache)
        | none => (fun value => (value, recordSecond cache middle value)) <$>
            liftM ((spec Outer Middle).query (.inr middle))
      | some outer => match cache.flat outer with
        | some value => pure (value, cache)
        | none => pure (flat outer, recordSecond cache middle (flat outer))) = _
    cases owner : cache.owner middle with
    | none => cases found : cache.second middle <;> simp [answer, StateT.run, owner, found, evalWithAnswerFn] <;> rfl
    | some outer =>
      dsimp only
      cases found : cache.flat outer <;> simp [answer, StateT.run, owner, found, evalWithAnswerFn] <;> rfl

omit [SampleableType Middle] in
theorem table_run {Result : Type} (alpha : Outer → Middle) (beta : Middle → Middle)
    (flat : Outer → Middle) (client : OracleComp (spec Outer Middle) Result) (cache : Cache Outer Middle) :
    evalWithAnswerFn (QueryImpl.ofFn (Sum.elim alpha beta)) ((simulateQ (route flat) client).run cache) =
      (simulateQ (answer alpha beta flat) client).run cache := by
  have steps : (QueryImpl.ofFn (Sum.elim alpha beta)).mapStateTBase (route flat) =
      answer alpha beta flat := by
    apply QueryImpl.ext
    intro query
    exact funext (table_step alpha beta flat query)
  exact (QueryImpl.simulateQ_mapStateTBase_run _ _ client cache).trans (by rw [steps])

variable [Fintype Outer] [Fintype Middle]

/-- One uniform private table on the disjoint address sum. The identity
retains the old execution's complete result and cache, even on failed runs. -/
theorem deferred_law {Result : Type} (flat : Outer → Middle)
    (client : OracleComp (spec Outer Middle) Result) :
    (simulateQ (FlatAgreement.fixed flat) client).run (empty Outer Middle) =ᵈ
      (do let privateTable ← $ᵗ (Outer ⊕ Middle → Middle)
          pure ((simulateQ (answer (fun x => privateTable (.inl x))
            (fun m => privateTable (.inr m)) flat) client).run (empty Outer Middle))) := by
  let : MeasurableSpace (Result × Cache Outer Middle) := ⊤
  rw [← private_run_eq flat client]
  apply EvalDistEq.of_evalDist_eq
  rw [evalDist_simulateQ_randomOracle_run'_empty_eq_uniformTable]
  congr 1
  congr 1
  funext privateTable
  have split : Sum.elim (fun x => privateTable (.inl x)) (fun m => privateTable (.inr m)) = privateTable := by
    funext input; cases input <;> rfl
  rw [program, ← split, table_run]
  rfl

def splitTable : (Outer ⊕ Middle → Middle) ≃ (Outer → Middle) × (Middle → Middle) where
  toFun table := (fun x => table (.inl x), fun m => table (.inr m))
  invFun tables := Sum.elim tables.1 tables.2
  left_inv table := by funext input; cases input <;> rfl
  right_inv tables := by cases tables; rfl

omit [DecidableEq Outer] [DecidableEq Middle] in
theorem splitTable_law :
    splitTable (Outer := Outer) (Middle := Middle) <$> ($ᵗ (Outer ⊕ Middle → Middle)) =ᵈ
      (do let alpha ← $ᵗ (Outer → Middle)
          let beta ← $ᵗ (Middle → Middle)
          pure (alpha, beta)) :=
  (SampleableType.map_uniformSample_evalDistEq_of_bijective splitTable.bijective).trans
    (SampleableType.evalDistEq_uniformSample_pair_of_bijective
      (f := Prod.mk (α := Outer → Middle) (β := Middle → Middle)) Function.bijective_id).symm

/-- Independent alpha and beta tables may be fixed before any adaptive raw
queries. The flat table remains an arbitrary separately fixed parameter. -/
theorem tables_law {Result : Type} (flat : Outer → Middle)
    (client : OracleComp (spec Outer Middle) Result) :
    (simulateQ (FlatAgreement.fixed flat) client).run (empty Outer Middle) =ᵈ
      (do let alpha ← $ᵗ (Outer → Middle)
          let beta ← $ᵗ (Middle → Middle)
          pure ((simulateQ (answer alpha beta flat) client).run (empty Outer Middle))) := by
  have law := (splitTable_law (Outer := Outer) (Middle := Middle)).map
    (fun tables => (simulateQ (answer tables.1 tables.2 flat) client).run (empty Outer Middle))
  exact (deferred_law flat client).trans (by
    simpa only [Functor.map_map, splitTable, Equiv.coe_fn_mk, Function.comp_def, map_bind, map_pure,
      map_eq_bind_pure_comp, bind_assoc, pure_bind] using law)

/-- Forward an original client's independent coins without charging them as
raw SHA queries or identifying repeated uniform draws with cached cells. -/
def withCoins (handler : QueryImpl (spec Outer Middle) (StateT (Cache Outer Middle) ProbComp)) :
    QueryImpl (unifSpec + spec Outer Middle) (StateT (Cache Outer Middle) ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (Cache Outer Middle) ProbComp) + handler

omit [DecidableEq Outer] [DecidableEq Middle] [SampleableType Middle] [Fintype Outer] in
/-- Sampling a deterministic continuation tree preserves every stateful
adaptive execution, not merely a computation answered by a stateless table. -/
theorem trees_state_law {Result : Type}
    (handler : QueryImpl (spec Outer Middle) (StateT (Cache Outer Middle) ProbComp))
    (client : OracleComp (unifSpec + spec Outer Middle) Result) (cache : Cache Outer Middle) :
    (do let tree ← PrivateQueryBound.trees client
        (simulateQ handler tree).run cache) =ᵈ
      (simulateQ (withCoins handler) client).run cache := by
  induction client using OracleComp.inductionOn generalizing cache with
  | pure result => simp [withCoins]
  | query_bind query next ih =>
    cases query with
    | inl coin =>
      simp only [PrivateQueryBound.trees_coin, bind_assoc,
        simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
      change (do let value ← (liftM (unifSpec.query coin) : ProbComp _)
                 let tree ← PrivateQueryBound.trees (next value)
                 (simulateQ handler tree).run cache) =ᵈ
        (do let value ← (liftM (unifSpec.query coin) : ProbComp _)
            (simulateQ (withCoins handler) (next value)).run cache)
      apply EvalDistEq.bind_right
      intro value
      exact ih value cache
    | inr input =>
      simp only [PrivateQueryBound.trees_flat, bind_assoc, pure_bind,
        simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
      change (do let family ← Fintype.mPi (fun value : Middle => PrivateQueryBound.trees (next value))
                 let result ← (handler input).run cache
                 (simulateQ handler (family result.1)).run result.2) =ᵈ
        (do let result ← (handler input).run cache
            (simulateQ (withCoins handler) (next result.1)).run result.2)
      refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
      apply EvalDistEq.bind_right
      intro result
      have law := (PrivateQueryBound.family_read
        (fun value : Middle => PrivateQueryBound.trees (next value)) result.1).bind_left
          (fun tree => (simulateQ handler tree).run result.2)
      have selected : (do
          let family ← Fintype.mPi (fun value : Middle => PrivateQueryBound.trees (next value))
          (simulateQ handler (family result.1)).run result.2) =ᵈ
          (do let tree ← PrivateQueryBound.trees (next result.1)
              (simulateQ handler tree).run result.2) := by
        simpa only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind] using law
      exact selected.trans (ih result.1 result.2)

def tableAnswer (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle) :
    QueryImpl (spec Outer Middle) (StateT (Cache Outer Middle) ProbComp) :=
  ⟨fun query cache => pure ((answer alpha beta flat query).run cache)⟩

omit [SampleableType Middle] [Fintype Outer] [Fintype Middle] in
theorem tableAnswer_run {Result : Type} (alpha : Outer → Middle) (beta : Middle → Middle)
    (flat : Outer → Middle) (client : OracleComp (spec Outer Middle) Result) (cache : Cache Outer Middle) :
    (simulateQ (tableAnswer alpha beta flat) client).run cache =
      pure ((simulateQ (answer alpha beta flat) client).run cache) := by
  induction client using OracleComp.inductionOn generalizing cache with
  | pure result => rfl
  | query_bind query next ih =>
    rw [simulateQ_bind, simulateQ_bind, simulateQ_spec_query, simulateQ_spec_query, StateT.run_bind]
    change (pure ((answer alpha beta flat query).run cache) >>= fun result =>
      (simulateQ (tableAnswer alpha beta flat) (next result.1)).run result.2) = _
    rw [pure_bind, ih]
    rfl

/-- Original private coins remain interleaved with adaptive raw queries.
All result fields, including any original coin/raw transcript, are retained. -/
theorem mixed_tables_law {Result : Type} (flat : Outer → Middle)
    (client : OracleComp (unifSpec + spec Outer Middle) Result) :
    (simulateQ (withCoins (FlatAgreement.fixed flat)) client).run (empty Outer Middle) =ᵈ
      (do let alpha ← $ᵗ (Outer → Middle)
          let beta ← $ᵗ (Middle → Middle)
          (simulateQ (withCoins (tableAnswer alpha beta flat)) client).run (empty Outer Middle)) := by
  refine (trees_state_law (FlatAgreement.fixed flat) client (empty Outer Middle)).symm.trans ?_
  have replace : (do
      let tree ← PrivateQueryBound.trees client
      (simulateQ (FlatAgreement.fixed flat) tree).run (empty Outer Middle)) =ᵈ
      (do let tree ← PrivateQueryBound.trees client
          let alpha ← $ᵗ (Outer → Middle)
          let beta ← $ᵗ (Middle → Middle)
          (simulateQ (tableAnswer alpha beta flat) tree).run (empty Outer Middle)) := by
    apply EvalDistEq.bind_right
    intro tree
    simpa only [tableAnswer_run] using tables_law flat tree
  refine replace.trans ?_
  refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
  apply EvalDistEq.bind_right
  intro alpha
  refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
  apply EvalDistEq.bind_right
  intro beta
  exact trees_state_law (tableAnswer alpha beta flat) client (empty Outer Middle)

/-- Exact raw transcript preservation is obtained by running the original
instrumented client, not by reconstructing a different sequence afterward. -/
theorem logged_tables_law {Result : Type} (flat : Outer → Middle)
    (client : OracleComp (spec Outer Middle) Result) :
    (simulateQ (FlatAgreement.fixed flat) client.withQueryLog).run (empty Outer Middle) =ᵈ
      (do let alpha ← $ᵗ (Outer → Middle)
          let beta ← $ᵗ (Middle → Middle)
          pure ((simulateQ (answer alpha beta flat) client.withQueryLog).run (empty Outer Middle))) :=
  tables_law flat client.withQueryLog

/-- All three tables are mutually independent in the ideal lazy game. This
law includes failed executions and the original complete raw transcript. -/
theorem all_tables_law {Result : Type} (client : OracleComp (spec Outer Middle) Result) :
    (simulateQ ideal client.withQueryLog).run (empty Outer Middle) =ᵈ
      (do let flat ← $ᵗ (Outer → Middle)
          let alpha ← $ᵗ (Outer → Middle)
          let beta ← $ᵗ (Middle → Middle)
          pure ((simulateQ (answer alpha beta flat) client.withQueryLog).run (empty Outer Middle))) := by
  refine (uniform_flat_law client.withQueryLog).trans ?_
  apply EvalDistEq.bind_right
  intro flat
  rw [LazyDoubleHashFlat.program, FlatAgreement.fixed_run]
  exact logged_tables_law flat client

omit [SampleableType Middle] [Fintype Outer] [Fintype Middle] in
theorem tableAnswer_invariant (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle) :
    QueryImpl.PreservesInv (tableAnswer alpha beta flat) (Consistent alpha beta flat) := by
  intro query cache valid result member
  change result ∈ support (pure ((answer alpha beta flat query).run cache)) at member
  rw [mem_support_pure_iff] at member
  subst result
  exact answer_consistent alpha beta flat query cache valid

omit [SampleableType Middle] [Fintype Outer] [Fintype Middle] in
theorem mixed_invariant (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle) :
    QueryImpl.PreservesInv (withCoins (tableAnswer alpha beta flat)) (Consistent alpha beta flat) := by
  intro query cache valid result member
  cases query with
  | inl coin =>
    change result ∈ support ((fun value => (value, cache)) <$>
      (liftM (unifSpec.query coin) : ProbComp _)) at member
    rw [support_map] at member
    obtain ⟨_, _, rfl⟩ := member
    exact valid
  | inr input => exact tableAnswer_invariant alpha beta flat input cache valid result member

omit [SampleableType Middle] [Fintype Outer] [Fintype Middle] in
/-- Every actual final table-experiment cache satisfies the alpha/beta/flat
invariant, with client coins and arbitrary failure status included. -/
theorem mixed_run_consistent {Result : Type} (alpha : Outer → Middle) (beta : Middle → Middle)
    (flat : Outer → Middle) (client : OracleComp (unifSpec + spec Outer Middle) Result)
    (result : Result × Cache Outer Middle)
    (execution : result ∈ support ((simulateQ (withCoins (tableAnswer alpha beta flat)) client).run
      (empty Outer Middle))) : Consistent alpha beta flat result.2 :=
  simulateQ_run_preservesInv (withCoins (tableAnswer alpha beta flat))
    (Consistent alpha beta flat) (mixed_invariant alpha beta flat) client
    (empty Outer Middle) (consistent_empty alpha beta flat) result execution

omit [DecidableEq Outer] [DecidableEq Middle] [SampleableType Middle] [Fintype Outer] [Fintype Middle] in
/-- A private first-layer read is fresh in the actual private ROM cache. -/
theorem private_first_fresh (cache : Cache Outer Middle) (privateCache : (spec Outer Middle).QueryCache)
    (synced : Synchronized (cache, privateCache)) (outer : Outer) (fresh : cache.first outer = none) :
    privateCache (.inl outer) = none := (synced.first outer).trans fresh

omit [DecidableEq Outer] [DecidableEq Middle] [SampleableType Middle] [Fintype Outer] [Fintype Middle] in
/-- A beta read is fresh too; an owned inner input never asks this oracle.
Together with cacheQuery's persistent cells this excludes repeated private
sampling of either address, even when the failed flag has become true. -/
theorem private_second_fresh (cache : Cache Outer Middle) (privateCache : (spec Outer Middle).QueryCache)
    (synced : Synchronized (cache, privateCache)) (middle : Middle)
    (unowned : cache.owner middle = none) (fresh : cache.second middle = none) :
    privateCache (.inr middle) = none := (synced.second middle unowned).trans fresh

end PQSBImprove.Security.DeferredPrivateTables
