/- Actual owner assignments for bytes already visible before a block.
Outside raw prediction, an outer response embedded in an earlier known
input must have been queried before that input. The exact execution-prefix
cache therefore already contains that owner. This concerns observed runs;
no support-wide PotentialAlias or independent resampling is assumed. -/
import PQSBImprove.Security.ExternalPrefix

namespace PQSBImprove.Security.EarlyInnerOwners
open OracleComp OracleSpec LazyDoubleHash LazyDoubleHashFlat FlatAgreement ExternalPrefix

variable {Outer Middle : Type} [DecidableEq Outer] [DecidableEq Middle] [SampleableType Middle]

/-- Structural cache facts do not need a supplied flat-table consistency
assumption. They hold for every actual external handler response. -/
theorem step_facts (query : Outer ⊕ Middle) (cache : Cache Outer Middle)
    (invariant : cache.Invariant) (result : Middle × Cache Outer Middle)
    (member : result ∈ support ((external query).run cache)) :
    result.2.Invariant ∧ (result.2.failed = false → cache.failed = false ∧
      Extends cache result.2 ∧ result.2.raw query = some result.1) := by
  cases query with
  | inl outer =>
    change result ∈ support (externalFirst outer cache) at member
    cases found : cache.first outer with
    | some middle =>
      simp only [externalFirst, found, mem_support_pure_iff] at member
      subst result
      exact ⟨invariant, fun good => ⟨good, extends_refl cache, found⟩⟩
    | none =>
      simp only [externalFirst, found, support_map, Set.mem_image] at member
      obtain ⟨middle, _, rfl⟩ := member
      refine ⟨recordFirst_invariant invariant outer middle found,
        fun good => ⟨?_, extends_first cache outer middle found, ?_⟩⟩
      · have parts : cache.failed = false ∧ (cache.owner middle).isSome = false ∧
            (cache.second middle).isSome = false := by
          simpa only [recordFirst, Bool.or_eq_false_iff, and_assoc] using good
        exact parts.1
      · rw [raw_recordFirst, QueryCache.cacheQuery_self]
  | inr middle =>
    change result ∈ support (externalSecond middle cache) at member
    cases owner : cache.owner middle with
    | none =>
      cases found : cache.second middle with
      | some value =>
        simp only [externalSecond, owner, found, mem_support_pure_iff] at member
        subst result
        exact ⟨invariant, fun good => ⟨good, extends_refl cache, found⟩⟩
      | none =>
        simp only [externalSecond, owner, found, support_map, Set.mem_image] at member
        obtain ⟨value, _, rfl⟩ := member
        refine ⟨recordSecond_invariant invariant middle value,
          fun good => ⟨good, extends_second cache middle value found, ?_⟩⟩
        rw [raw_recordSecond, QueryCache.cacheQuery_self]
    | some outer =>
      cases found : cache.flat outer with
      | some value =>
        simp only [externalSecond, owner, found, mem_support_pure_iff] at member
        subst result
        refine ⟨invariant, fun good => ⟨good, extends_refl cache, ?_⟩⟩
        exact ((invariant good).mirror middle outer owner).symm.trans found
      | none =>
        simp only [externalSecond, owner, found, support_map, Set.mem_image] at member
        obtain ⟨value, _, rfl⟩ := member
        refine ⟨recordSecond_invariant invariant middle value,
          fun good => ⟨good, extends_second cache middle value ?_, ?_⟩⟩
        · exact ((invariant good).mirror middle outer owner).symm.trans found
        · rw [raw_recordSecond, QueryCache.cacheQuery_self]

theorem steps_facts (cache final : Cache Outer Middle)
    (raw : QueryLog (spec Outer Middle)) (log : QueryLog (externalSpec Outer Middle))
    (steps : Steps cache raw log final) (invariant : cache.Invariant) :
    final.Invariant ∧ (final.failed = false → cache.failed = false ∧ Extends cache final) := by
  induction steps with
  | nil cache => exact ⟨invariant, fun good => ⟨good, extends_refl cache⟩⟩
  | cons cache query value next head raw rest final headStep tailSteps ih =>
    have headFacts := step_facts query cache invariant (value, next)
      (FlatQueryLog.logged_projection _ _ headStep)
    have tailFacts := ih headFacts.1
    refine ⟨tailFacts.1, fun good => ?_⟩
    have tailGood := tailFacts.2 good
    have headGood := headFacts.2 tailGood.1
    exact ⟨headGood.1, extends_trans headGood.2.1 tailGood.2⟩

/-- Every prefix receipt is present in that prefix's own final cache on
a good run, before any later raw accesses or block responses. -/
theorem steps_cached (cache final : Cache Outer Middle)
    (raw : QueryLog (spec Outer Middle)) (log : QueryLog (externalSpec Outer Middle))
    (steps : Steps cache raw log final) (invariant : cache.Invariant) (good : final.failed = false) :
    ∀ entry ∈ raw, final.raw entry.1 = some entry.2 := by
  induction steps with
  | nil cache => simp
  | cons cache query value next head raw rest final headStep tailSteps ih =>
    have headFacts := step_facts query cache invariant (value, next)
      (FlatQueryLog.logged_projection _ _ headStep)
    have tailFacts := steps_facts next final raw rest tailSteps headFacts.1
    have tailGood := tailFacts.2 good
    have headGood := headFacts.2 tailGood.1
    intro entry present
    rcases List.mem_cons.mp present with rfl | present
    · exact tailGood.2 _ _ headGood.2.2
    · exact ih headFacts.1 good entry present

/-- A final owner of an observed inner address must have an assigning
receipt before any input containing its encoded response, unless this
same raw transcript predicts an earlier/current input window. -/
theorem owner_before_input {Result : Type} (table : Outer → Middle)
    (client : OracleComp (spec Outer Middle) Result)
    (result : (Result × QueryLog (spec Outer Middle)) × Cache Outer Middle)
    (execution : result ∈ support (simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn table))
      (program client.withQueryLog))) (good : result.2.failed = false)
    (contains : (Outer ⊕ Middle) → Middle → Prop)
    (absent : ¬ CausalAliases.Prediction contains result.1.2)
    (query : Outer ⊕ Middle) (queryValue : Middle) (before : QueryLog (spec Outer Middle))
    (first : CausalAliases.FirstReceipt result.1.2 query queryValue before)
    (outer : Outer) (middle value : Middle)
    (owner : result.2.owner middle = some outer)
    (receipt : (⟨Sum.inr middle, value⟩ : Sigma (spec Outer Middle)) ∈ result.1.2)
    (embedded : contains query middle) :
    (⟨Sum.inl outer, middle⟩ : Sigma (spec Outer Middle)) ∈ before := by
  have assigning := CausalAliases.owner_receipt table client result execution good outer middle value owner receipt
  obtain ⟨earlier, firstOwner⟩ := CausalAliases.first_receipt result.2 result.1.2
    (CausalAliases.actual_cached table client result execution good) (.inl outer) middle assigning
  exact (CausalAliases.edge_prefix contains result.1.2 (.inl outer) query middle queryValue earlier before
    firstOwner first embedded absent).mem (by simp)

/-- On the exact prefix/suffix execution, an assigning receipt already
in the prefix yields that owner in the boundary cache itself. -/
theorem owner_at_boundary (boundary final : Cache Outer Middle)
    (before after : QueryLog (spec Outer Middle))
    (left right : QueryLog (externalSpec Outer Middle))
    (head : Steps (empty Outer Middle) before left boundary)
    (tail : Steps boundary after right final) (good : final.failed = false)
    (outer : Outer) (middle : Middle)
    (assigned : (⟨Sum.inl outer, middle⟩ : Sigma (spec Outer Middle)) ∈ before) :
    boundary.owner middle = some outer := by
  have headFacts := steps_facts (empty Outer Middle) boundary before left head (empty_invariant Outer Middle)
  have tailFacts := steps_facts boundary final after right tail headFacts.1
  have boundaryGood := (tailFacts.2 good).1
  have stored := steps_cached (empty Outer Middle) boundary before left head
    (empty_invariant Outer Middle) boundaryGood ⟨.inl outer, middle⟩ assigned
  exact ((headFacts.1 boundaryGood).inverse outer middle).mp stored

/-- A good suffix cannot overwrite an owner already present at its
boundary: the corresponding first-layer receipt persists in the cache. -/
theorem owner_persists (boundary final : Cache Outer Middle)
    (after : QueryLog (spec Outer Middle)) (right : QueryLog (externalSpec Outer Middle))
    (tail : Steps boundary after right final) (invariant : boundary.Invariant) (good : final.failed = false)
    (outer : Outer) (middle : Middle) (owner : boundary.owner middle = some outer) :
    final.owner middle = some outer := by
  have facts := steps_facts boundary final after right tail invariant
  have priorGood := facts.2 good
  have first : boundary.first outer = some middle := ((invariant priorGood.1).inverse outer middle).mpr owner
  have retained : final.first outer = some middle := priorGood.2 (.inl outer) middle first
  exact ((facts.1 good).inverse outer middle).mp retained

/-- If the address bytes were visible in a known input before the block,
absence of raw prediction fixes its entire owner lookup to the exact
pre-block cache, including the none case. Both cache states come from the
same supported full execution and its actual handler-segment cut. -/
theorem owner_eq_boundary {Result : Type} (table : Outer → Middle)
    (client : OracleComp (spec Outer Middle) Result)
    (result : (Result × QueryLog (spec Outer Middle)) × Cache Outer Middle)
    (execution : result ∈ support (simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn table))
      (program client.withQueryLog))) (good : result.2.failed = false)
    (contains : (Outer ⊕ Middle) → Middle → Prop)
    (absent : ¬ CausalAliases.Prediction contains result.1.2)
    (query : Outer ⊕ Middle) (queryValue : Middle) (knownBefore : QueryLog (spec Outer Middle))
    (first : CausalAliases.FirstReceipt result.1.2 query queryValue knownBefore)
    (boundary : Cache Outer Middle) (before after : QueryLog (spec Outer Middle))
    (left right : QueryLog (externalSpec Outer Middle))
    (head : Steps (empty Outer Middle) before left boundary)
    (tail : Steps boundary after right result.2)
    (_sameRun : result.1.2 = before ++ after)
    (earlier : knownBefore ⊆ before) (middle value : Middle)
    (receipt : (⟨Sum.inr middle, value⟩ : Sigma (spec Outer Middle)) ∈ result.1.2)
    (embedded : contains query middle) : result.2.owner middle = boundary.owner middle := by
  cases finalOwner : result.2.owner middle with
  | some outer =>
    have assigned := owner_before_input table client result execution good contains absent query queryValue
      knownBefore first outer middle value finalOwner receipt embedded
    exact (owner_at_boundary boundary result.2 before after left right head tail good
      outer middle (earlier assigned)).symm
  | none =>
    cases initialOwner : boundary.owner middle with
    | none => rfl
    | some outer =>
      have invariant := (steps_facts (empty Outer Middle) boundary before left head (empty_invariant Outer Middle)).1
      have retained := owner_persists boundary result.2 after right tail invariant good outer middle initialOwner
      rw [finalOwner] at retained
      cases retained

/-- It suffices that a containing input has any receipt in the actual
boundary prefix. Its global first occurrence is constructed from that
receipt and the exact raw-log split, preserving repetitions. -/
theorem owner_eq_of_visible_input {Result : Type} (table : Outer → Middle)
    (client : OracleComp (spec Outer Middle) Result)
    (result : (Result × QueryLog (spec Outer Middle)) × Cache Outer Middle)
    (execution : result ∈ support (simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn table))
      (program client.withQueryLog))) (good : result.2.failed = false)
    (contains : (Outer ⊕ Middle) → Middle → Prop)
    (absent : ¬ CausalAliases.Prediction contains result.1.2)
    (boundary : Cache Outer Middle) (before after : QueryLog (spec Outer Middle))
    (left right : QueryLog (externalSpec Outer Middle))
    (head : Steps (empty Outer Middle) before left boundary)
    (tail : Steps boundary after right result.2) (sameRun : result.1.2 = before ++ after)
    (query : Outer ⊕ Middle) (queryValue : Middle)
    (visible : (⟨query, queryValue⟩ : Sigma (spec Outer Middle)) ∈ before)
    (middle value : Middle)
    (receipt : (⟨Sum.inr middle, value⟩ : Sigma (spec Outer Middle)) ∈ result.1.2)
    (embedded : contains query middle) : result.2.owner middle = boundary.owner middle := by
  have cached := CausalAliases.actual_cached table client result execution good
  have cachedBefore : ∀ entry ∈ before, result.2.raw entry.1 = some entry.2 := by
    intro entry member
    apply cached entry
    rw [sameRun]
    exact List.mem_append_left _ member
  obtain ⟨knownBefore, rest, split, fresh⟩ :=
    CausalAliases.first_receipt result.2 before cachedBefore query queryValue visible
  have first : CausalAliases.FirstReceipt result.1.2 query queryValue knownBefore := by
    refine ⟨rest ++ after, ?_, fresh⟩
    rw [sameRun, split]
    simp only [List.append_assoc, List.cons_append]
  have earlier : knownBefore ⊆ before := by
    intro entry member
    rw [split]
    exact List.mem_append_left _ member
  exact owner_eq_boundary table client result execution good contains absent query queryValue knownBefore first
    boundary before after left right head tail sameRun earlier middle value receipt embedded

/-- Any owner of the first reply would collide with the original inner
query's actual reply, whatever outer block that owner belongs to. -/
theorem first_reply_owner_none {Result : Type} (table : Outer → Middle)
    (client : OracleComp (spec Outer Middle) Result)
    (result : (Result × QueryLog (spec Outer Middle)) × Cache Outer Middle)
    (execution : result ∈ support (simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn table))
      (program client.withQueryLog))) (good : result.2.failed = false)
    (absent : ¬ CausalAliases.Collision result.1.2) (input firstReply digest : Middle)
    (first : (⟨Sum.inr input, firstReply⟩ : Sigma (spec Outer Middle)) ∈ result.1.2)
    (second : (⟨Sum.inr firstReply, digest⟩ : Sigma (spec Outer Middle)) ∈ result.1.2) :
    result.2.owner firstReply = none := by
  cases owner : result.2.owner firstReply with
  | none => rfl
  | some outer => exact False.elim (absent (CausalAliases.reply_owner_collision table client result execution good
      outer input firstReply digest owner first second))

end PQSBImprove.Security.EarlyInnerOwners
