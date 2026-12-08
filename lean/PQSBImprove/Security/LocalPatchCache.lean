/- A public finite inner-SHA patch and a restored flat-table patch have the
same post observations on the final-good branch. Selected inner replies
already exist in the initial cache, so intercepting them does not change
its presence/ownership shadow. Ownership overwrites on failed runs are not
identified. The theorem is deterministic and supplies no distribution law
for choosing the initial cache or the patched coordinates. -/
import PQSBImprove.Security.RoutingFirstAccess

namespace PQSBImprove.Security.LocalPatchCache
open OracleComp OracleSpec LazyDoubleHash DeferredPrivateTables RoutingSafety

variable {Outer Middle Result : Type} {count : Nat}
variable [DecidableEq Outer] [DecidableEq Middle]

def choose {A : Type} [DecidableEq A] (selected : Fin count → A) (input : A) : Option (Fin count) :=
  (List.finRange count).find? (fun index => decide (input = selected index))

theorem choose_some {A : Type} [DecidableEq A] (selected : Fin count → A) (input : A) (index : Fin count)
    (found : choose selected input = some index) : input = selected index :=
  of_decide_eq_true (List.find?_some (p := fun index => decide (input = selected index)) found)

theorem choose_none {A : Type} [DecidableEq A] (selected : Fin count → A) (input : A) :
    choose selected input = none ↔ ∀ index, input ≠ selected index := by
  simp only [choose, List.find?_eq_none]
  constructor
  · intro absent index
    simpa only [decide_eq_true_eq] using absent index (List.mem_finRange index)
  · intro absent index _
    simpa only [decide_eq_true_eq] using absent index

theorem choose_at {A : Type} [DecidableEq A] (selected : Fin count → A)
    (injective : Function.Injective selected) (index : Fin count) : choose selected (selected index) = some index := by
  cases found : choose selected (selected index) with
  | none => exact False.elim ((choose_none selected _).mp found index rfl)
  | some other =>
    have same := injective (choose_some selected _ other found)
    subst other
    rfl

def flatPatch (selected : Fin count → Outer) (values : Fin count → Middle) (flat : Outer → Middle) : Outer → Middle :=
  fun outer => match choose selected outer with
    | none => flat outer | some index => values index

omit [DecidableEq Middle] in
theorem flatPatch_at (selected : Fin count → Outer) (values : Fin count → Middle) (flat : Outer → Middle)
    (injective : Function.Injective selected) (index : Fin count) :
    flatPatch selected values flat (selected index) = values index := by
  simp only [flatPatch, choose_at selected injective index]

omit [DecidableEq Middle] in
/-- Identify a concrete table update by its selected and unchanged cells. -/
theorem flatPatch_eq (selected : Fin count → Outer) (values : Fin count → Middle) (left right : Outer → Middle)
    (atSelected : ∀ index, right (selected index) = values index)
    (outside : ∀ outer, (∀ index, outer ≠ selected index) → right outer = left outer) :
    flatPatch selected values left = right := by
  funext outer
  cases chosen : choose selected outer with
  | none =>
    rw [flatPatch, chosen]
    exact (outside outer ((choose_none selected outer).mp chosen)).symm
  | some index =>
    have same := choose_some selected outer index chosen
    rw [flatPatch, chosen, same]
    exact (atSelected index).symm

/-- Only selected inner queries are intercepted. Original outer queries
and all other inner queries are actually forwarded to the raw oracle. -/
def patch (alpha : Outer → Middle) (selected : Fin count → Outer) (values : Fin count → Middle) :
    QueryImpl (spec Outer Middle) (OracleComp (spec Outer Middle)) :=
  ⟨fun query => match query with
    | .inl _ => liftM ((spec Outer Middle).query query)
    | .inr middle => match choose (alpha ∘ selected) middle with
      | none => liftM ((spec Outer Middle).query query)
      | some index => pure (values index)⟩

def Routed (alpha : Outer → Middle) (shadow : Shadow Outer Middle) : Prop :=
  ∀ middle outer, shadow.routing.owner middle = some outer → alpha outer = middle

def Ready (alpha : Outer → Middle) (selected : Fin count → Outer) (shadow : Shadow Outer Middle) : Prop :=
  ∀ index, shadow.routing.owner (alpha (selected index)) = some (selected index) ∧ shadow.flat (selected index) = true

theorem routed_first (alpha : Outer → Middle) (shadow : Shadow Outer Middle)
    (routed : Routed alpha shadow) (outer : Outer) : Routed alpha (first shadow outer (alpha outer)) := by
  intro middle owner known
  change Function.update shadow.routing.owner (alpha outer) (some outer) middle = some owner at known
  by_cases same : middle = alpha outer
  · subst middle
    have equal : outer = owner := Option.some.inj (by simpa only [Function.update_self] using known)
    exact congrArg alpha equal.symm
  · exact routed middle owner (by simpa only [Function.update_of_ne same] using known)

theorem routed_second (alpha : Outer → Middle) (shadow : Shadow Outer Middle)
    (routed : Routed alpha shadow) (middle : Middle) : Routed alpha (second shadow middle) := routed

theorem routed_advance (alpha : Outer → Middle) (shadow : Shadow Outer Middle)
    (routed : Routed alpha shadow) (query : Outer ⊕ Middle) : Routed alpha (advance alpha shadow query) := by
  cases query with
  | inl outer =>
    simp only [advance]
    split
    · exact routed
    · exact routed_first alpha shadow routed outer
  | inr middle =>
    simp only [advance]
    split <;> split
    · exact routed
    · exact routed_second alpha shadow routed middle
    · exact routed
    · exact routed_second alpha shadow routed middle

theorem ready_second (alpha : Outer → Middle) (selected : Fin count → Outer)
    (shadow : Shadow Outer Middle) (ready : Ready alpha selected shadow) (middle : Middle) :
    Ready alpha selected (second shadow middle) := by
  intro index
  refine ⟨(ready index).1, ?_⟩
  change (match shadow.routing.owner middle with
    | none => shadow.flat | some outer => Function.update shadow.flat outer true) (selected index) = true
  cases shadow.routing.owner middle with
  | none => exact (ready index).2
  | some outer =>
    by_cases same : selected index = outer
    · simp only [same, Function.update_self]
    · simpa only [Function.update_of_ne same] using (ready index).2

theorem advance_good (alpha : Outer → Middle) (shadow : Shadow Outer Middle) (query : Outer ⊕ Middle)
    (good : (advance alpha shadow query).failed = false) : shadow.failed = false := by
  cases query with
  | inl outer =>
    simp only [advance] at good
    split at good
    · exact good
    · exact (Bool.or_eq_false_iff.mp (Bool.or_eq_false_iff.mp good).1).1
  | inr middle =>
    simp only [advance] at good
    split at good <;> split at good <;> exact good

theorem ready_advance (alpha : Outer → Middle) (selected : Fin count → Outer)
    (shadow : Shadow Outer Middle) (ready : Ready alpha selected shadow) (query : Outer ⊕ Middle)
    (good : (advance alpha shadow query).failed = false) : Ready alpha selected (advance alpha shadow query) := by
  cases query with
  | inl outer =>
    simp only [advance] at good ⊢
    split_ifs at good ⊢
    · exact ready
    · intro index
      have absent : (shadow.routing.owner (alpha outer)).isSome = false :=
        (Bool.or_eq_false_iff.mp (Bool.or_eq_false_iff.mp good).1).2
      have distinct : alpha (selected index) ≠ alpha outer := by
        intro same
        have owned := (ready index).1
        rw [same] at owned
        rw [owned] at absent
        cases absent
      refine ⟨?_, (ready index).2⟩
      change Function.update shadow.routing.owner (alpha outer) (some outer) (alpha (selected index)) = _
      simpa only [Function.update_of_ne distinct] using (ready index).1
  | inr middle =>
    simp only [advance]
    split <;> split
    · exact ready
    · exact ready_second alpha selected shadow ready middle
    · exact ready
    · exact ready_second alpha selected shadow ready middle

/-- The fixed selected address already has its owner and flat presence;
an intercepted repeated H2 call therefore leaves the shadow unchanged. -/
theorem advance_selected (alpha : Outer → Middle) (selected : Fin count → Outer)
    (shadow : Shadow Outer Middle) (ready : Ready alpha selected shadow) (index : Fin count) :
    advance alpha shadow (.inr (alpha (selected index))) = shadow := by
  simp only [advance, (ready index).1, (ready index).2, ite_true]

def patchedHandler (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (selected : Fin count → Outer) (values : Fin count → Middle) :
    QueryImpl (spec Outer Middle) (StateT (Shadow Outer Middle) Id) :=
  QueryImpl.compose (RoutingFirstAccess.handler alpha beta flat) (patch alpha selected values)

theorem step_eq (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (selected : Fin count → Outer) (values : Fin count → Middle) (injective : Function.Injective selected)
    (shadow : Shadow Outer Middle) (routed : Routed alpha shadow) (ready : Ready alpha selected shadow)
    (query : Outer ⊕ Middle) :
    ((patchedHandler alpha beta flat selected values) query).run shadow =
      ((RoutingFirstAccess.handler alpha beta (flatPatch selected values flat)) query).run shadow := by
  cases query with
  | inl outer =>
    simp only [patchedHandler, QueryImpl.apply_compose, patch, simulateQ_spec_query]
    rfl
  | inr middle =>
    cases chosen : choose (alpha ∘ selected) middle with
    | none =>
      simp only [patchedHandler, QueryImpl.apply_compose, patch, chosen, simulateQ_spec_query]
      change (PostRouting.response alpha beta flat shadow.routing (.inr middle), advance alpha shadow (.inr middle)) =
        (PostRouting.response alpha beta (flatPatch selected values flat) shadow.routing (.inr middle), advance alpha shadow (.inr middle))
      apply congrArg (fun value : Middle => (value, advance alpha shadow (.inr middle)))
      cases owner : shadow.routing.owner middle with
      | none => simp only [PostRouting.response, owner]
      | some outer =>
        have unselected : choose selected outer = none := by
          apply (choose_none selected outer).mpr
          intro index same
          have reply := routed middle outer owner
          rw [same] at reply
          exact (choose_none (alpha ∘ selected) middle).mp chosen index reply.symm
        simp only [PostRouting.response, owner, flatPatch, unselected]
    | some index =>
      have address := choose_some (alpha ∘ selected) middle index chosen
      change middle = alpha (selected index) at address
      subst middle
      simp only [patchedHandler, QueryImpl.apply_compose, patch, chosen, simulateQ_pure,
        RoutingFirstAccess.handler, StateT.run, PostRouting.response,
        (ready index).1, flatPatch_at selected values flat injective index,
        advance_selected alpha selected shadow ready index]
      rfl

/-- The shadow failure flag cannot be cleared by later queries. -/
theorem observe_good (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (client : OracleComp (spec Outer Middle) Result) (shadow : Shadow Outer Middle)
    (good : (RoutingFirstAccess.observe alpha beta flat client shadow).2.failed = false) : shadow.failed = false := by
  induction client using OracleComp.inductionOn generalizing shadow with
  | pure result => exact good
  | query_bind query next ih =>
    rw [RoutingFirstAccess.observe_query] at good
    exact advance_good alpha shadow query (ih _ _ good)

/-- Logging occurs before the public patch, so the original caller retains
its requested address and substituted answer even for intercepted queries. -/
def observePatch (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (selected : Fin count → Outer) (values : Fin count → Middle)
    (client : OracleComp (spec Outer Middle) Result) (shadow : Shadow Outer Middle) :
    RoutingFirstAccess.Observation Outer Middle Result :=
  (simulateQ (patchedHandler alpha beta flat selected values) client.withQueryLog).run shadow

theorem observePatch_query (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (selected : Fin count → Outer) (values : Fin count → Middle) (query : Outer ⊕ Middle)
    (next : Middle → OracleComp (spec Outer Middle) Result) (shadow : Shadow Outer Middle) :
    observePatch alpha beta flat selected values (liftM ((spec Outer Middle).query query) >>= next) shadow =
      let replied := (patchedHandler alpha beta flat selected values query).run shadow
      let tail := observePatch alpha beta flat selected values (next replied.1) replied.2
      ((tail.1.1, ⟨query, replied.1⟩ :: tail.1.2), tail.2) := by
  simp only [observePatch, FlatAgreement.logged_query, simulateQ_bind, simulateQ_spec_query,
    simulateQ_map, StateT.run_bind, StateT.run_map]
  rfl

/-- Exact adaptive post observations on the final-good path. The proof does
not identify continuations following failed ownership overwrites. -/
theorem observe_eq (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (selected : Fin count → Outer) (values : Fin count → Middle) (injective : Function.Injective selected)
    (client : OracleComp (spec Outer Middle) Result) (shadow : Shadow Outer Middle)
    (routed : Routed alpha shadow) (ready : Ready alpha selected shadow)
    (good : (RoutingFirstAccess.observe alpha beta (flatPatch selected values flat) client shadow).2.failed = false) :
    observePatch alpha beta flat selected values client shadow =
      RoutingFirstAccess.observe alpha beta (flatPatch selected values flat) client shadow := by
  induction client using OracleComp.inductionOn generalizing shadow with
  | pure result => rfl
  | query_bind query next ih =>
    rw [RoutingFirstAccess.observe_query] at good ⊢
    rw [observePatch_query, step_eq alpha beta flat selected values injective shadow routed ready query]
    dsimp only [RoutingFirstAccess.handler, StateT.run]
    have nextGood := observe_good alpha beta (flatPatch selected values flat) _ _ good
    have tail := ih _ (advance alpha shadow query) (routed_advance alpha shadow routed query)
      (ready_advance alpha selected shadow ready query nextGood) good
    exact congrArg (fun result => ((result.1.1, ⟨query,
      PostRouting.response alpha beta (flatPatch selected values flat) shadow.routing query⟩ :: result.1.2), result.2)) tail

/-- The shadow execution is the projection of the genuine old-table cache
execution, for arbitrary source programs, including intercepted ones. -/
theorem run_shadow (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (client : OracleComp (spec Outer Middle) Result) (cache : Cache Outer Middle)
    (valid : Consistent alpha beta flat cache) :
    (simulateQ (RoutingFirstAccess.handler alpha beta flat) client).run (capture cache) =
      let actual := (simulateQ (answer alpha beta flat) client).run cache
      (actual.1, capture actual.2) := by
  induction client using OracleComp.inductionOn generalizing cache with
  | pure result => rfl
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    change (simulateQ (RoutingFirstAccess.handler alpha beta flat)
      (next (PostRouting.response alpha beta flat (capture cache).routing query))).run
      (advance alpha (capture cache) query) = _
    have value := answer_value alpha beta flat query cache valid
    change ((answer alpha beta flat query).run cache).1 =
      PostRouting.response alpha beta flat (capture cache).routing query at value
    rw [← value, ← answer_shadow alpha beta flat query cache]
    exact ih _ _ (answer_consistent alpha beta flat query cache valid)

theorem patched_projection (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (selected : Fin count → Outer) (values : Fin count → Middle)
    (client : OracleComp (spec Outer Middle) Result) (cache : Cache Outer Middle)
    (valid : Consistent alpha beta flat cache) :
    observePatch alpha beta flat selected values client (capture cache) =
      let actual := (simulateQ (answer alpha beta flat)
        (simulateQ (patch alpha selected values) client.withQueryLog)).run cache
      (actual.1, capture actual.2) := by
  have same := run_shadow alpha beta flat (simulateQ (patch alpha selected values) client.withQueryLog) cache valid
  rw [← QueryImpl.simulateQ_compose] at same
  exact same

omit [DecidableEq Outer] [DecidableEq Middle] in
theorem routed_cache (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (cache : Cache Outer Middle) (coherent : cache.Coherent) (valid : Consistent alpha beta flat cache) :
    Routed alpha (capture cache) := by
  intro middle outer owner
  exact valid.first outer middle ((coherent.inverse outer middle).mpr owner)

omit [DecidableEq Outer] [DecidableEq Middle] in
/-- Completed selected digest receipts provide readiness. Their cached
responses may be replaced; only their actual ownership/presence is used. -/
theorem ready_cache (alpha : Outer → Middle) (selected : Fin count → Outer)
    (cache : Cache Outer Middle) (coherent : cache.Coherent)
    (firsts : ∀ index, cache.first (selected index) = some (alpha (selected index)))
    (seconds : ∀ index, (cache.second (alpha (selected index))).isSome = true) :
    Ready alpha selected (capture cache) := by
  intro index
  have owner := (coherent.inverse (selected index) (alpha (selected index))).mp (firsts index)
  refine ⟨owner, ?_⟩
  change (cache.flat (selected index)).isSome = true
  rw [coherent.mirror (alpha (selected index)) (selected index) owner]
  exact seconds index

omit [DecidableEq Outer] [DecidableEq Middle] in
/-- Injectivity is derived only at the actually assigned selected cells,
not assumed for the entire first-layer hash function. -/
theorem Ready.addresses_injective (alpha : Outer → Middle) (selected : Fin count → Outer)
    (injective : Function.Injective selected) (shadow : Shadow Outer Middle) (ready : Ready alpha selected shadow) :
    Function.Injective (alpha ∘ selected) := by
  intro left right same
  have owner := (ready left).1
  change alpha (selected left) = alpha (selected right) at same
  rw [same] at owner
  exact injective (Option.some.inj (owner.symm.trans (ready right).1))

/-- Full original post output, original observed raw replies, and final
presence/ownership/failure shadow agree on the actual restored-good run.
The public program never receives the old hidden cached response array. -/
theorem restored_observations (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (selected : Fin count → Outer) (values : Fin count → Middle) (injective : Function.Injective selected)
    (client : OracleComp (spec Outer Middle) Result) (cache : Cache Outer Middle)
    (valid : Consistent alpha beta flat cache) (invariant : cache.Invariant)
    (firsts : ∀ index, cache.first (selected index) = some (alpha (selected index)))
    (seconds : ∀ index, (cache.second (alpha (selected index))).isSome = true)
    (good : (PrefixCounting.observation alpha beta (flatPatch selected values flat) client
      (RestoredPostCache.restore alpha beta (flatPatch selected values flat) (capture cache))).2.failed = false) :
    let patchedRun := (simulateQ (answer alpha beta flat)
      (simulateQ (patch alpha selected values) client.withQueryLog)).run cache
    let restored := PrefixCounting.observation alpha beta (flatPatch selected values flat) client
      (RestoredPostCache.restore alpha beta (flatPatch selected values flat) (capture cache))
    (patchedRun.1, capture patchedRun.2) = (restored.1, capture restored.2) := by
  have restoredEq := RoutingFirstAccess.observe_restored alpha beta (flatPatch selected values flat) client (capture cache)
  have shadowGood : (RoutingFirstAccess.observe alpha beta (flatPatch selected values flat) client (capture cache)).2.failed = false := by
    rw [restoredEq]
    exact good
  have initialGood := observe_good alpha beta (flatPatch selected values flat) client (capture cache) shadowGood
  have coherent := invariant initialGood
  exact (patched_projection alpha beta flat selected values client cache valid).symm.trans
    ((observe_eq alpha beta flat selected values injective client (capture cache)
      (routed_cache alpha beta flat cache coherent valid) (ready_cache alpha selected cache coherent firsts seconds) shadowGood).trans restoredEq)

omit [DecidableEq Outer] in
theorem patch_bound (alpha : Outer → Middle) (selected : Fin count → Outer) (values : Fin count → Middle)
    (query : Outer ⊕ Middle) : IsTotalQueryBound (patch alpha selected values query) 1 := by
  cases query with
  | inl outer => simp [patch, IsTotalQueryBound]
  | inr middle =>
    cases chosen : choose (alpha ∘ selected) middle <;> simp [patch, chosen, IsTotalQueryBound]

omit [DecidableEq Outer] in
theorem program_bound (alpha : Outer → Middle) (selected : Fin count → Outer) (values : Fin count → Middle)
    (client : OracleComp (spec Outer Middle) Result) (queries : Nat) (bounded : IsTotalQueryBound client queries) :
    IsTotalQueryBound (simulateQ (patch alpha selected values) client) queries :=
  bounded.simulateQ_of_step (patch_bound alpha selected values)

end PQSBImprove.Security.LocalPatchCache
