/- Causal owner provenance in actual good logged executions.
Once an inner address has been answered, a later successful first-layer
allocation cannot change its owner: such an allocation would set failed.
Consequently an owned inner receipt from an empty-cache good run has an
earlier raw first-layer receipt assigning that same intermediate value.
These are execution/log statements, not probability or independence claims. -/
import PQSBImprove.Security.InnerDigestRouting
import PQSBImprove.Security.FlatQueryLog

namespace PQSBImprove.Security.OwnerChronology
open OracleComp OracleSpec LazyDoubleHash FlatAgreement

variable {Outer Middle : Type} [DecidableEq Outer] [DecidableEq Middle] [SampleableType Middle]

theorem step_owner_after_second (table : Outer → Middle) (query : Outer ⊕ Middle)
    (cache : Cache Outer Middle) (middle value : Middle) (known : cache.second middle = some value)
    (result : Middle × Cache Outer Middle)
    (present : result ∈ support ((fixed table query).run cache)) (good : result.2.failed = false) :
    result.2.owner middle = cache.owner middle := by
  cases query with
  | inr input => exact congrFun (InnerDigestRouting.second_owner table input cache result present) middle
  | inl outer =>
    rw [fixed_first] at present
    cases found : cache.first outer with
    | some answer =>
      simp only [firstStep, found, mem_support_pure_iff] at present
      subst result
      rfl
    | none =>
      simp only [firstStep, found, support_map, Set.mem_image] at present
      obtain ⟨answer, _, rfl⟩ := present
      have different : middle ≠ answer := by
        intro same
        subst answer
        simp [recordFirst, known] at good
      simp only [recordFirst, Function.update_of_ne different]

/-- A good future cannot allocate a new owner for an already answered
inner address. The actual final owner is retained, not merely its domain. -/
theorem run_owner_after_second {Result : Type} (table : Outer → Middle)
    (client : OracleComp (spec Outer Middle) Result) (cache : Cache Outer Middle)
    (invariant : cache.Invariant) (consistent : Consistent table cache)
    (middle value : Middle) (known : cache.second middle = some value)
    (result : Result × Cache Outer Middle)
    (present : result ∈ support ((simulateQ (fixed table) client).run cache))
    (good : result.2.failed = false) : result.2.owner middle = cache.owner middle := by
  induction client using OracleComp.inductionOn generalizing cache result with
  | pure returned =>
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at present
    subst result
    rfl
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at present
    obtain ⟨intermediate, step, tail⟩ := present
    have headFacts := step_facts table query cache invariant consistent intermediate step
    have tailFacts := run_facts table (next intermediate.1) intermediate.2 headFacts.1 headFacts.2.1 result tail
    have headGood := (tailFacts.2.2 good).1
    have extended := (headFacts.2.2 headGood).2.1
    have stillKnown : intermediate.2.second middle = some value := extended (.inr middle) value known
    exact (ih intermediate.1 intermediate.2 headFacts.1 headFacts.2.1 stillKnown result tail good).trans
      (step_owner_after_second table query cache middle value known intermediate step headGood)

/-- A new owner is assigned only by a first-layer query returning exactly
that intermediate value. This structural fact also holds on failed runs. -/
theorem step_owner_origin (table : Outer → Middle) (query : Outer ⊕ Middle)
    (cache : Cache Outer Middle) (result : Middle × Cache Outer Middle)
    (present : result ∈ support ((fixed table query).run cache)) (outer : Outer) (middle : Middle)
    (owned : result.2.owner middle = some outer) :
    cache.owner middle = some outer ∨ (query = .inl outer ∧ result.1 = middle) := by
  cases query with
  | inr input =>
    exact Or.inl ((congrFun (InnerDigestRouting.second_owner table input cache result present) middle).symm.trans owned)
  | inl input =>
    rw [fixed_first] at present
    cases found : cache.first input with
    | some answer =>
      simp only [firstStep, found, mem_support_pure_iff] at present
      subst result
      exact Or.inl owned
    | none =>
      simp only [firstStep, found, support_map, Set.mem_image] at present
      obtain ⟨answer, _, rfl⟩ := present
      by_cases same : middle = answer
      · subst answer
        have equal : input = outer := by simpa only [recordFirst, Function.update_self, Option.some.injEq] using owned
        exact Or.inr ⟨congrArg Sum.inl equal, rfl⟩
      · exact Or.inl (by simpa only [recordFirst, Function.update_of_ne same] using owned)

/-- For a specified actual inner receipt, its final owner either existed
in the initial cache or has an earlier assigning receipt in the same raw
log. Repeated queries are retained; no first-use receipt is assumed. -/
theorem logged_owner_order {Result : Type} (table : Outer → Middle)
    (client : OracleComp (spec Outer Middle) Result) (cache : Cache Outer Middle)
    (invariant : cache.Invariant) (consistent : Consistent table cache)
    (result : (Result × QueryLog (spec Outer Middle)) × Cache Outer Middle)
    (present : result ∈ support ((simulateQ (fixed table) client.withQueryLog).run cache))
    (good : result.2.failed = false) (outer : Outer) (middle value : Middle)
    (owned : result.2.owner middle = some outer)
    (receipt : (⟨Sum.inr middle, value⟩ : Sigma (spec Outer Middle)) ∈ result.1.2) :
    cache.owner middle = some outer ∨
      List.Sublist [⟨Sum.inl outer, middle⟩, ⟨Sum.inr middle, value⟩] result.1.2 := by
  induction client using OracleComp.inductionOn generalizing cache result with
  | pure returned =>
    simp only [withQueryLog_pure, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at present
    subst result
    cases receipt
  | query_bind query next ih =>
    rw [logged_query] at present
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff,
      simulateQ_map, StateT.run_map, support_map, Set.mem_image] at present
    obtain ⟨head, step, tail, tailMember, rfl⟩ := present
    have headFacts := step_facts table query cache invariant consistent head step
    have tailFacts := run_facts table (next head.1).withQueryLog head.2 headFacts.1 headFacts.2.1 tail tailMember
    have headGood := (tailFacts.2.2 good).1
    rcases List.mem_cons.mp receipt with atHead | inTail
    · have queryEq := congrArg Sigma.fst atHead
      cases query with
      | inl input => cases queryEq
      | inr input =>
        have same : middle = input := Sum.inr.inj queryEq
        subst input
        have known : head.2.second middle = some head.1 := (headFacts.2.2 headGood).2.2
        have preserved := run_owner_after_second table (next head.1).withQueryLog head.2
          headFacts.1 headFacts.2.1 middle head.1 known tail tailMember good
        exact Or.inl ((congrFun (InnerDigestRouting.second_owner table middle cache head step) middle).symm.trans
          (preserved.symm.trans owned))
    · rcases ih head.1 head.2 headFacts.1 headFacts.2.1 tail tailMember good owned inTail with initial | earlier
      · rcases step_owner_origin table query cache head step outer middle initial with old | assigned
        · exact Or.inl old
        · obtain ⟨rfl, headValue⟩ := assigned
          apply Or.inr
          rw [headValue]
          exact List.Sublist.cons_cons _ (List.singleton_sublist.mpr inTail)
      · exact Or.inr (List.Sublist.cons _ earlier)

/-- Starting from the real empty cache removes the initial-owner branch. -/
theorem empty_owner_order {Result : Type} (table : Outer → Middle)
    (client : OracleComp (spec Outer Middle) Result)
    (result : (Result × QueryLog (spec Outer Middle)) × Cache Outer Middle)
    (present : result ∈ support (simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn table))
      (LazyDoubleHashFlat.program client.withQueryLog)))
    (good : result.2.failed = false) (outer : Outer) (middle value : Middle)
    (owned : result.2.owner middle = some outer)
    (receipt : (⟨Sum.inr middle, value⟩ : Sigma (spec Outer Middle)) ∈ result.1.2) :
    List.Sublist [⟨Sum.inl outer, middle⟩, ⟨Sum.inr middle, value⟩] result.1.2 := by
  rw [LazyDoubleHashFlat.program, fixed_run] at present
  rcases logged_owner_order table client (empty Outer Middle) (empty_invariant Outer Middle)
    (consistent_empty table) result present good outer middle value owned receipt with impossible | ordered
  · cases impossible
  · exact ordered

end PQSBImprove.Security.OwnerChronology
