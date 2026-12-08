/- Adaptive failure bounds for lazy two-layer hashing with raw intermediate
queries. Failure is a fresh intermediate landing at an already owned or
queried address. Every raw query adds at most one such occupied address. -/
import PQSBImprove.Security.LazyDoubleHash

namespace PQSBImprove.Security.LazyDoubleHashBounds
open OracleComp OracleSpec LazyDoubleHash Finset
open scoped ENNReal

section Occupancy
variable {Outer Middle : Type} [DecidableEq Outer] [DecidableEq Middle] [Fintype Middle]

def occupied (cache : Cache Outer Middle) : Finset Middle :=
  univ.filter (fun middle => (cache.owner middle).isSome || (cache.second middle).isSome)

omit [DecidableEq Outer] [DecidableEq Middle] in
@[simp] theorem mem_occupied (cache : Cache Outer Middle) (middle : Middle) :
    middle ∈ occupied cache ↔
      (cache.owner middle).isSome = true ∨ (cache.second middle).isSome = true := by
  simp [occupied]

omit [DecidableEq Outer] [DecidableEq Middle] in
@[simp] theorem occupied_empty : occupied (empty Outer Middle) = ∅ := by
  ext middle; simp [empty]

theorem occupied_recordFirst (cache : Cache Outer Middle) (outer : Outer) (middle : Middle) :
    occupied (recordFirst cache outer middle) = insert middle (occupied cache) := by
  ext other
  by_cases same : other = middle
  · subst other; simp [recordFirst]
  · simp [recordFirst, same]

theorem occupied_recordSecond (cache : Cache Outer Middle) (middle value : Middle) :
    occupied (recordSecond cache middle value) = insert middle (occupied cache) := by
  ext other
  by_cases same : other = middle
  · subst other; simp [recordSecond]
  · simp [recordSecond, same]

theorem occupied_recordFirst_le (cache : Cache Outer Middle) (outer : Outer) (middle : Middle) :
    (occupied (recordFirst cache outer middle)).card ≤ (occupied cache).card + 1 := by
  rw [occupied_recordFirst]
  exact card_insert_le _ _

theorem occupied_recordSecond_le (cache : Cache Outer Middle) (middle value : Middle) :
    (occupied (recordSecond cache middle value)).card ≤ (occupied cache).card + 1 := by
  rw [occupied_recordSecond]
  exact card_insert_le _ _

end Occupancy

section Probability
variable {Outer Middle : Type} [DecidableEq Outer] [DecidableEq Middle]
  [Fintype Middle] [SampleableType Middle]

/-- The local hazard counts addresses, including raw second-layer queries.
It does not assume that intermediates or final scalar keys are independent. -/
theorem firstStep_failure (outer : Outer) (cache : Cache Outer Middle) (good : cache.failed = false) :
    Pr{let result ← firstStep outer cache}[result.2.failed = true] ≤
      (occupied cache).card * (Fintype.card Middle : ℝ≥0∞)⁻¹ := by
  cases found : cache.first outer with
  | some middle => simp [firstStep, found, good]
  | none =>
    simp only [firstStep, found, prEvent_map]
    rw [prEvent_congr ($ᵗ Middle)
      (fun middle => (recordFirst cache outer middle).failed = true)
      (fun middle => middle ∈ occupied cache)
      (fun middle => (recordFirst_new_failure good outer middle).trans (mem_occupied cache middle).symm)]
    rw [SampleableType.prEvent_uniformSample]
    simp only [filter_mem_eq_inter, univ_inter, div_eq_mul_inv, le_refl]

theorem realSecond_failure (middle : Middle) (cache : Cache Outer Middle)
    (good : cache.failed = false) :
    Pr{let result ← realSecond middle cache}[result.2.failed = true] = 0 := by
  cases found : cache.second middle <;> simp [realSecond, found, recordSecond, good]

theorem idealSecond_failure (middle : Middle) (cache : Cache Outer Middle)
    (good : cache.failed = false) :
    Pr{let result ← idealSecond middle cache}[result.2.failed = true] = 0 := by
  cases owner : cache.owner middle with
  | none => simpa only [idealSecond, owner] using realSecond_failure middle cache good
  | some outer =>
    cases found : cache.flat outer <;> simp [idealSecond, owner, found, recordSecond, good]

theorem ideal_step_failure (query : Outer ⊕ Middle) (cache : Cache Outer Middle)
    (good : cache.failed = false) :
    Pr{let result ← (ideal query).run cache}[result.2.failed = true] ≤
      (occupied cache).card * (Fintype.card Middle : ℝ≥0∞)⁻¹ := by
  cases query with
  | inl outer => exact firstStep_failure outer cache good
  | inr middle =>
    change Pr{let result ← idealSecond middle cache}[result.2.failed = true] ≤ _
    rw [idealSecond_failure middle cache good]
    exact zero_le

theorem firstStep_occupied_le (outer : Outer) (cache : Cache Outer Middle)
    (result : Middle × Cache Outer Middle) (reachable : result ∈ support (firstStep outer cache)) :
    (occupied result.2).card ≤ (occupied cache).card + 1 := by
  cases found : cache.first outer with
  | some middle =>
    simp only [firstStep, found, mem_support_pure_iff] at reachable
    subst result
    exact Nat.le_succ _
  | none =>
    simp only [firstStep, found, support_map, Set.mem_image] at reachable
    obtain ⟨middle, _, rfl⟩ := reachable
    exact occupied_recordFirst_le cache outer middle

theorem realSecond_occupied_le (middle : Middle) (cache : Cache Outer Middle)
    (result : Middle × Cache Outer Middle) (reachable : result ∈ support (realSecond middle cache)) :
    (occupied result.2).card ≤ (occupied cache).card + 1 := by
  cases found : cache.second middle with
  | some value =>
    simp only [realSecond, found, mem_support_pure_iff] at reachable
    subst result
    exact Nat.le_succ _
  | none =>
    simp only [realSecond, found, support_map, Set.mem_image] at reachable
    obtain ⟨value, _, rfl⟩ := reachable
    exact occupied_recordSecond_le cache middle value

theorem idealSecond_occupied_le (middle : Middle) (cache : Cache Outer Middle)
    (result : Middle × Cache Outer Middle) (reachable : result ∈ support (idealSecond middle cache)) :
    (occupied result.2).card ≤ (occupied cache).card + 1 := by
  cases owner : cache.owner middle with
  | none =>
    apply realSecond_occupied_le middle cache result
    simpa only [idealSecond, owner] using reachable
  | some outer =>
    cases found : cache.flat outer with
    | some value =>
      simp only [idealSecond, owner, found, mem_support_pure_iff] at reachable
      subst result
      exact Nat.le_succ _
    | none =>
      simp only [idealSecond, owner, found, support_map, Set.mem_image] at reachable
      obtain ⟨value, _, rfl⟩ := reachable
      exact occupied_recordSecond_le cache middle value

theorem ideal_step_occupied_le (query : Outer ⊕ Middle) (cache : Cache Outer Middle)
    (result : Middle × Cache Outer Middle) (reachable : result ∈ support ((ideal query).run cache)) :
    (occupied result.2).card ≤ (occupied cache).card + 1 := by
  cases query with
  | inl outer => exact firstStep_occupied_le outer cache result reachable
  | inr middle => exact idealSecond_occupied_le middle cache result reachable

/-- Adaptive clients may choose arbitrary raw first- or second-layer inputs
after seeing all earlier responses. The bound charges occupied addresses at
each draw and therefore includes prequeried intermediate inputs. -/
theorem ideal_failure_sum {Result : Type} (client : OracleComp (spec Outer Middle) Result)
    (queries used : Nat) (bounded : IsTotalQueryBound client queries)
    (cache : Cache Outer Middle) (good : cache.failed = false)
    (capacity : (occupied cache).card ≤ used) :
    Pr{let result ← (simulateQ ideal client).run cache}[result.2.failed = true] ≤
      ∑ index ∈ range queries, ((used + index : Nat) : ℝ≥0∞) *
        (Fintype.card Middle : ℝ≥0∞)⁻¹ := by
  induction client using OracleComp.inductionOn generalizing queries used cache with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, prEvent_pure, good, Bool.false_eq_true,
      ↓reduceIte]
    exact zero_le
  | query_bind query continuation ih =>
    obtain ⟨positive, remaining⟩ := isTotalQueryBound_query_bind_iff.mp bounded
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    have later : ∀ result ∈ support ((ideal query).run cache), ¬ result.2.failed = true →
        Pr{let final ← (simulateQ ideal (continuation result.1)).run result.2}[final.2.failed = true] ≤
          ∑ index ∈ range (queries - 1), ((used + 1 + index : Nat) : ℝ≥0∞) *
            (Fintype.card Middle : ℝ≥0∞)⁻¹ := by
      intro result reachable notFailed
      exact ih result.1 (queries - 1) (used + 1) (remaining result.1) result.2
        (Bool.eq_false_of_not_eq_true notFailed)
        ((ideal_step_occupied_le query cache result reachable).trans (by omega))
    have hazard := (ideal_step_failure query cache good).trans
      (mul_le_mul' (Nat.cast_le.mpr capacity) le_rfl)
    calc
      _ ≤ Pr{let result ← (ideal query).run cache}[result.2.failed = true] +
          ∑ index ∈ range (queries - 1), ((used + 1 + index : Nat) : ℝ≥0∞) *
            (Fintype.card Middle : ℝ≥0∞)⁻¹ :=
        prEvent_bind_le_prEvent_add_of_support ((ideal query).run cache)
          (fun result => (simulateQ ideal (continuation result.1)).run result.2)
          (fun result => result.2.failed = true) (fun result => result.2.failed = true) later
      _ ≤ (used : ℝ≥0∞) * (Fintype.card Middle : ℝ≥0∞)⁻¹ +
          ∑ index ∈ range (queries - 1), ((used + 1 + index : Nat) : ℝ≥0∞) *
            (Fintype.card Middle : ℝ≥0∞)⁻¹ := add_le_add hazard le_rfl
      _ = _ := by
        conv_rhs => rw [show queries = (queries - 1) + 1 from by omega]
        rw [sum_range_succ']
        simp only [Nat.add_zero]
        rw [add_comm]
        congr 1
        apply sum_congr rfl
        intro index _
        rw [show used + 1 + index = used + (index + 1) from by omega]

/-- Tight total-query failure bound. Repeated queries are counted in the
budget, so no unproved freshness or uniform nonce assumption is required. -/
theorem ideal_failure_bound {Result : Type} (client : OracleComp (spec Outer Middle) Result)
    (queries : Nat) (bounded : IsTotalQueryBound client queries) :
    Pr{let result ← (simulateQ ideal client).run (empty Outer Middle)}[result.2.failed = true] ≤
      ((queries * (queries - 1) : Nat) : ℝ≥0∞) / (2 * Fintype.card Middle) := by
  have bound := ideal_failure_sum client queries 0 bounded (empty Outer Middle) rfl (by simp)
  simpa only [Nat.zero_add, ENNReal.gauss_sum_inv_eq] using bound

/-- The same adaptive output/cache event transfers with an explicit numeric
loss, retaining every raw observation when the client logs its transcript. -/
theorem event_bound {Result : Type} (client : OracleComp (spec Outer Middle) Result)
    (queries : Nat) (bounded : IsTotalQueryBound client queries)
    (event : Result × Cache Outer Middle → Prop) :
    Pr{let result ← (simulateQ real client).run (empty Outer Middle)}[event result] ≤
      Pr{let result ← (simulateQ ideal client).run (empty Outer Middle)}[event result] +
        ((queries * (queries - 1) : Nat) : ℝ≥0∞) / (2 * Fintype.card Middle) :=
  (LazyDoubleHash.event_bound client event).trans
    (add_le_add le_rfl (ideal_failure_bound client queries bounded))

/-- The real side is the standard lazy random oracle on the disjoint raw
input domains. No restriction on how this client chooses those inputs occurs. -/
theorem random_oracle_event_bound {Result : Type} (client : OracleComp (spec Outer Middle) Result)
    (queries : Nat) (bounded : IsTotalQueryBound client queries) (event : Result → Prop) :
    Pr{let result ← (simulateQ randomOracle client).run' ∅}[event result] ≤
      Pr{let result ← (simulateQ ideal client).run' (empty Outer Middle)}[event result] +
        ((queries * (queries - 1) : Nat) : ℝ≥0∞) / (2 * Fintype.card Middle) := by
  have law := real_return_eq client (empty Outer Middle)
  rw [raw_empty] at law
  rw [← law]
  simpa only [StateT.run'_eq, prEvent_map] using
    event_bound client queries bounded (fun result => event result.1)

end Probability

open scoped Classical in
/-- SHA256-width instance of the raw-query hazard. The count is raw SHA
accesses, not digest queries and not the proof-only canonical block probe. -/
theorem sha256_failure_bound {Outer Result : Type}
    (client : OracleComp (spec Outer TypedHashChain.Middle) Result)
    (queries : Nat) (bounded : IsTotalQueryBound client queries) :
    Pr{let result ← (simulateQ ideal client).run (empty Outer TypedHashChain.Middle)}[
      result.2.failed = true] ≤
      ((queries * (queries - 1) : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞)) := by
  simpa only [TypedHashChain.middle_card, Nat.cast_pow, Nat.cast_ofNat] using
    ideal_failure_bound client queries bounded

end PQSBImprove.Security.LazyDoubleHashBounds
