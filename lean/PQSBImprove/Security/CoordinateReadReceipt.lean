/- A literal first visible inner receipt supplies the guarded window event.
Target ownership is derived from a stored first-layer assignment and the
same final-good physical continuation. No owner-wide alias exclusion or
fresh-response premise is assumed. -/
import PQSBImprove.Security.CoordinateBackground
import PQSBImprove.Security.RestoredPostCache

namespace PQSBImprove.Security.CoordinateReadReceipt
open OracleComp OracleSpec LazyDoubleHash PostRouting RoutingCoordinatePrefix TypedHashChain Selection

variable {Outer Before After Value : Type} [DecidableEq Outer] [DecidableEq Value]

theorem compatible_replay (alpha : Outer → Value) (routing : State Outer Value)
    (compatible : OwnerCompatible alpha routing) (labels : List (Outer ⊕ Value)) :
    OwnerCompatible alpha (replay alpha routing labels) := by
  induction labels generalizing routing with
  | nil => exact compatible
  | cons label rest ih => exact ih _ (compatible_advance alpha routing compatible label)

theorem compatible_observe (alpha : Outer → Value) (beta : Value → Value) (table : Outer → Value)
    (client : OracleComp (spec Outer Value) Before) (routing : State Outer Value)
    (compatible : OwnerCompatible alpha routing) :
    OwnerCompatible alpha (RoutingPrefix.observe alpha beta table client routing).2 := by
  induction client using OracleComp.inductionOn generalizing routing with
  | pure result => exact compatible
  | query_bind query next ih =>
    rw [RoutingPrefix.observe_query]
    exact ih _ _ (compatible_advance alpha routing compatible query)

theorem accessed_at_split (target : Outer) (alpha : Outer → Value) (routing : State Outer Value)
    (before after : QueryLog (spec Outer Value)) (query : Outer ⊕ Value) (value : Value)
    (selected : reads target (replay alpha routing (before.map Sigma.fst)) query = true) :
    accessed target alpha routing (before ++ ⟨query, value⟩ :: after) = true := by
  induction before generalizing routing with
  | nil =>
    change reads target routing query = true at selected
    simp only [List.nil_append, accessed, selected, Bool.true_or]
  | cons entry rest ih =>
    simp only [List.cons_append, accessed]
    rw [ih _ selected, Bool.or_true]

section GoodCache
variable [SampleableType Value]

/-- A good physical continuation preserves a previously assigned owner at
every exact raw prefix, including before a repeated inner query. -/
theorem prefix_owner (alpha : Outer → Value) (beta : Value → Value) (flat : Outer → Value)
    (client : OracleComp (spec Outer Value) After) (cache : Cache Outer Value)
    (valid : cache.Invariant) (consistent : DeferredPrivateTables.Consistent alpha beta flat cache)
    (target : Outer) (assigned : cache.first target = some (alpha target))
    (before after : QueryLog (spec Outer Value))
    (split : (PrefixCounting.observation alpha beta flat client cache).1.2 = before ++ after)
    (good : (PrefixCounting.observation alpha beta flat client cache).2.failed = false) :
    (replay alpha (state cache) (before.map Sigma.fst)).owner (alpha target) = some target := by
  induction client using OracleComp.inductionOn generalizing cache before with
  | pure result =>
    have empty : before = [] := List.append_eq_nil_iff.mp split.symm |>.1
    subst before
    exact ((valid good).inverse target (alpha target)).mp assigned
  | query_bind query next ih =>
    rw [PrefixCounting.observation_query] at split good
    let step := (DeferredPrivateTables.answer alpha beta flat query).run cache
    have head := FlatAgreement.step_facts flat query cache valid consistent.flat step
      (InnerSelector.step_supported alpha beta flat query cache)
    have tail := FlatAgreement.run_facts flat (next step.1).withQueryLog step.2 head.1 head.2.1 _
      (InnerSelector.run_supported alpha beta flat (next step.1).withQueryLog step.2)
    have nextGood := (tail.2.2 good).1
    have previous := head.2.2 nextGood
    cases before with
    | nil => exact ((valid previous.1).inverse target (alpha target)).mp assigned
    | cons entry rest =>
      have equal := List.cons.inj split
      obtain ⟨entryEq, restEq⟩ := equal
      have nextAssigned := previous.2.1 (Sum.inl target) (alpha target) assigned
      have later := ih step.1 step.2 head.1 (DeferredPrivateTables.answer_consistent alpha beta flat query cache consistent)
        nextAssigned rest restEq good
      have labels : entry.1 = query := (congrArg Sigma.fst entryEq).symm
      simp only [List.map_cons, replay, List.foldl_cons, labels]
      rw [← PostRouting.answer_state alpha beta flat query cache]
      exact later

/-- The owner used by the thin router is obtained from the same physical
post execution and its actual cached scan assignment. -/
theorem selected_of_good (alpha : Outer → Value) (beta : Value → Value) (flat : Outer → Value)
    (client : OracleComp (spec Outer Value) After) (cache : Cache Outer Value)
    (valid : cache.Invariant) (consistent : DeferredPrivateTables.Consistent alpha beta flat cache)
    (target : Outer) (assigned : cache.first target = some (alpha target))
    (before after : QueryLog (spec Outer Value))
    (split : (RoutingPrefix.observe alpha beta flat client (state cache)).1.2 = before ++ after)
    (good : (PrefixCounting.observation alpha beta flat client cache).2.failed = false) :
    reads target (replay alpha (state cache) (before.map Sigma.fst)) (Sum.inr (alpha target)) = true := by
  have observation := PostRouting.observations_eq alpha beta flat client cache consistent
  change RoutingPrefix.observe alpha beta flat client (state cache) = _ at observation
  have actualSplit : (PrefixCounting.observation alpha beta flat client cache).1.2 = before ++ after := by
    rw [observation] at split
    exact split
  have owned := prefix_owner alpha beta flat client cache valid consistent target assigned before after actualSplit good
  simp only [reads, owned, decide_true]

end GoodCache

variable (alpha : Outer → Middle) (beta : Middle → Middle)
    (pre : OracleComp (spec Outer Middle) Before) (initial : State Outer Middle)
    (scanLabels : Before → List (Outer ⊕ Middle)) (scanInputs : Before → List Bytes)
    (release : Before → Outer → Option Middle) (post : Before → OracleComp (spec Outer Middle) After)
    (background : Outer → Option Middle)

/-- This pointwise bridge keeps the actual post split and only its earlier
inputs. The current owner is a deterministic routing fact, discharged by
prefix_owner for a good physical cache containing the scan assignment. -/
theorem event_of_receipt (inputBytes : Outer ⊕ Middle → Bytes) (table : Outer → Middle)
    (compatible : OwnerCompatible alpha initial) (target : Outer) (value : Middle)
    (earlier later : QueryLog (spec Outer Middle)) :
    let actual := CoordinateWindowGame.patched background table
    let before := RoutingPrefix.observe alpha beta actual pre initial
    let start := replay alpha before.2 (scanLabels before.1.1)
    let after := RoutingPrefix.observe alpha beta (CoordinateWindowGame.patched (release before.1.1) actual) (post before.1.1) start
    background target = none → release before.1.1 target = none →
    after.1.2 = earlier ++ ⟨Sum.inr (alpha target), value⟩ :: later →
    (∀ entry ∈ before.1.2 ++ earlier, entry.1 ≠ Sum.inr (alpha target)) →
    (replay alpha start (earlier.map Sigma.fst)).owner (alpha target) = some target →
    value = actual target →
    (∃ input ∈ before.1.2.map (fun entry => inputBytes entry.1) ++ scanInputs before.1.1 ++
      (earlier.map Sigma.fst ++ [Sum.inr (alpha target)]).map inputBytes, (List.ofFn value).IsInfix input) →
    CoordinateBackground.Event alpha beta pre initial scanLabels scanInputs release post background inputBytes table := by
  dsimp only
  intro backgroundFresh releasedFresh split absent owned reply embedded
  have beforeCompatible := compatible_observe alpha beta (CoordinateWindowGame.patched background table) pre initial compatible
  have startCompatible := compatible_replay alpha _ beforeCompatible (scanLabels (RoutingPrefix.observe alpha beta
    (CoordinateWindowGame.patched background table) pre initial).1.1)
  have preFree := absent_accessed target alpha initial compatible _
    (fun entry member => absent entry (List.mem_append_left _ member))
  have postFree := absent_accessed target alpha _ startCompatible earlier
    (fun entry member => absent entry (List.mem_append_right _ member))
  have selected : reads target (replay alpha
      (replay alpha (RoutingPrefix.observe alpha beta (CoordinateWindowGame.patched background table) pre initial).2
        (scanLabels (RoutingPrefix.observe alpha beta (CoordinateWindowGame.patched background table) pre initial).1.1))
      (earlier.map Sigma.fst)) (Sum.inr (alpha target)) = true := by
    simpa only [reads, owned] using (decide_eq_true_eq.mpr (rfl : some target = some target))
  refine ⟨target, backgroundFresh, preFree, releasedFresh, ?_, ?_⟩
  · rw [split]
    exact accessed_at_split target alpha _ earlier later _ value selected
  · rw [split, through_prefix target alpha _ earlier later _ value postFree selected]
    simpa only [reply] using embedded

end PQSBImprove.Security.CoordinateReadReceipt
