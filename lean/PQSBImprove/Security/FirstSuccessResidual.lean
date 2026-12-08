/- Exact finite residual laws after a fixed injective schedule's first
successful outcome and a compatible preexisting cache. The outcome retains
the accepted cell's complete challenge and payload, but does not reveal the
internal list of failed draws. The residual family fixes cached and accepted
cells, restricts uncached earlier cells to failures, and leaves uncached later
cells unrestricted.

The cache and schedule are fixed before uniform-table sampling. Applying
this law to an adaptive prequery transcript requires the separate statement
that its residual table is uniform on compatible completions. No adaptive
query bound or concrete shared-hash distribution is assumed here. -/
import PQSBImprove.Security.DeterministicSchedule
import PQSBImprove.Security.RejectedSampling
import Batteries.Data.Fin.Lemmas

namespace PQSBImprove.Security.FirstSuccessResidual
open OracleComp OracleSpec Introspection.Script
open scoped ENNReal

variable {Value Result Nonce : Type} {count : Nat}

section Search
variable {X V K P N S : Type} {components : Nat}
  (construction : Construction X V K P N S components Value Result)

theorem rounds_eq_findSome (oracle : X → V) (key : K)
    (schedule : Fin count → Nonce) (table : Fin count → Value) :
    construction.rounds oracle key (List.ofFn fun index => (schedule index, table index)) =
      Fin.findSome? (fun index => (construction.search oracle key (table index)).map
        (fun payload => (schedule index, payload, table index))) := by
  induction count with
  | zero => simp [Construction.rounds, Fin.findSome?]
  | succ count induction =>
    rw [List.ofFn_succ, Fin.findSome?_succ]
    cases first : construction.search oracle key (table 0) <;>
      simp [Construction.rounds, first, induction]

/-- Schedule injectivity identifies the original successful position;
the returned full challenge fixes that cell and every earlier search fails. -/
theorem rounds_eq_some_iff (oracle : X → V) (key : K)
    (schedule : Fin count → Nonce) (distinct : Function.Injective schedule)
    (table : Fin count → Value) (chosen : Fin count) (value : Value) (payload : Result) :
    construction.rounds oracle key (List.ofFn fun index => (schedule index, table index)) =
        some (schedule chosen, payload, value) ↔
      table chosen = value ∧ construction.search oracle key value = some payload ∧
        ∀ index, index < chosen → construction.search oracle key (table index) = none := by
  rw [rounds_eq_findSome, Fin.findSome?_eq_some_iff]
  constructor
  · rintro ⟨index, found, earlier⟩
    obtain ⟨actual, accepted, same⟩ := Option.map_eq_some_iff.mp found
    have indexEq := distinct (congrArg Prod.fst same)
    subst index
    have valueEq : table chosen = value := congrArg (fun result => result.2.2) same
    have payloadEq : actual = payload := congrArg (fun result => result.2.1) same
    subst actual
    refine ⟨valueEq, valueEq ▸ accepted, ?_⟩
    intro index before
    exact Option.map_eq_none_iff.mp (earlier index before)
  · rintro ⟨atChosen, accepted, earlier⟩
    refine ⟨chosen, ?_, fun index before => ?_⟩
    · simp [atChosen, accepted]
    · simp [earlier index before]

theorem rounds_eq_none_iff (oracle : X → V) (key : K)
    (schedule : Fin count → Nonce) (table : Fin count → Value) :
    construction.rounds oracle key (List.ofFn fun index => (schedule index, table index)) = none ↔
      ∀ index, construction.search oracle key (table index) = none := by
  rw [rounds_eq_findSome, Fin.findSome?_eq_none_iff]
  simp only [Option.map_eq_none_iff]

end Search

abbrev Cache (count : Nat) (Value : Type) := Fin count → Option Value

def CacheMatches (cache : Cache count Value) (table : Fin count → Value) : Prop :=
  ∀ index cached, cache index = some cached → table index = cached

def CellAllowed (accept : Value → Option Result) (cache : Cache count Value)
    (chosen : Fin count) (value : Value) (index : Fin count) (candidate : Value) : Prop :=
  (∀ cached, cache index = some cached → candidate = cached) ∧
    (index < chosen → accept candidate = none) ∧ (index = chosen → candidate = value)

abbrev ResidualFamily (accept : Value → Option Result) (cache : Cache count Value)
    (chosen : Fin count) (value : Value) :=
  (index : Fin count) → {candidate : Value // CellAllowed accept cache chosen value index candidate}

def unpack {accept : Value → Option Result} {cache : Cache count Value}
    {chosen : Fin count} {value : Value} (family : ResidualFamily accept cache chosen value) : Fin count → Value :=
  fun index => (family index).val

theorem allowed_iff (accept : Value → Option Result) (cache : Cache count Value)
    (chosen : Fin count) (value : Value) (table : Fin count → Value) :
    (∀ index, CellAllowed accept cache chosen value index (table index)) ↔
      CacheMatches cache table ∧ table chosen = value ∧ ∀ index, index < chosen → accept (table index) = none := by
  constructor
  · intro allowed
    exact ⟨fun index => (allowed index).1, (allowed chosen).2.2 rfl, fun index => (allowed index).2.1⟩
  · rintro ⟨cached, selected, earlier⟩ index
    exact ⟨cached index, earlier index, fun same => same ▸ selected⟩

/-- The preexisting cache agrees with the proposed first-success outcome.
Earlier cached cells must fail; a cached chosen cell must be the exact value. -/
def Compatible (accept : Value → Option Result) (cache : Cache count Value)
    (chosen : Fin count) (value : Value) : Prop :=
  ∀ index cached, cache index = some cached →
    (index < chosen → accept cached = none) ∧ (index = chosen → cached = value)

/-- Nonempty rejected fibers are required only at uncached earlier cells. -/
def MissingFailures (accept : Value → Option Result) (cache : Cache count Value)
    (chosen : Fin count) : Prop :=
  ∀ index, index < chosen → cache index = none → ∃ rejected, accept rejected = none

theorem cell_nonempty (accept : Value → Option Result) (cache : Cache count Value)
    (chosen : Fin count) (value : Value) (compatible : Compatible accept cache chosen value)
    (available : MissingFailures accept cache chosen) (index : Fin count) :
    Nonempty {candidate : Value // CellAllowed accept cache chosen value index candidate} := by
  classical
  cases atCache : cache index with
  | some cached =>
    refine ⟨⟨cached, ?_, (compatible index cached atCache).1, (compatible index cached atCache).2⟩⟩
    intro other same
    exact Option.some.inj (atCache.symm.trans same)
  | none =>
    by_cases before : index < chosen
    · obtain ⟨rejected, fails⟩ := available index before atCache
      refine ⟨⟨rejected, ?_, fun _ => fails, ?_⟩⟩
      · intro cached same
        simp [atCache] at same
      · intro same
        subst index
        exact False.elim ((lt_irrefl chosen) before)
    · refine ⟨⟨value, ?_, fun before' => False.elim (before before'), fun _ => rfl⟩⟩
      intro cached same
      simp [atCache] at same

theorem family_nonempty (accept : Value → Option Result) (cache : Cache count Value)
    (chosen : Fin count) (value : Value) (compatible : Compatible accept cache chosen value)
    (available : MissingFailures accept cache chosen) :
    Nonempty (ResidualFamily accept cache chosen value) := by
  classical
  exact ⟨fun index => Classical.choice (cell_nonempty accept cache chosen value compatible available index)⟩

theorem compatible_of_allowed (accept : Value → Option Result) (cache : Cache count Value)
    (chosen : Fin count) (value : Value) (table : Fin count → Value)
    (allowed : ∀ index, CellAllowed accept cache chosen value index (table index)) :
    Compatible accept cache chosen value := by
  intro index cached atCache
  have same := (allowed index).1 cached atCache
  exact ⟨fun before => same ▸ (allowed index).2.1 before,
    fun selected => same ▸ (allowed index).2.2 selected⟩

theorem missingFailures_of_allowed (accept : Value → Option Result) (cache : Cache count Value)
    (chosen : Fin count) (value : Value) (table : Fin count → Value)
    (allowed : ∀ index, CellAllowed accept cache chosen value index (table index)) :
    MissingFailures accept cache chosen := by
  intro index before _
  exact ⟨table index, (allowed index).2.1 before⟩

theorem allowed_cached (accept : Value → Option Result) (cache : Cache count Value)
    (chosen : Fin count) (value : Value) (index : Fin count) (cached candidate : Value)
    (atCache : cache index = some cached) (compatible : Compatible accept cache chosen value) :
    CellAllowed accept cache chosen value index candidate ↔ candidate = cached := by
  constructor
  · exact fun allowed => allowed.1 cached atCache
  · intro same
    subst candidate
    exact ⟨fun other atOther => Option.some.inj (atCache.symm.trans atOther),
      (compatible index cached atCache).1, (compatible index cached atCache).2⟩

theorem allowed_prefix (accept : Value → Option Result) (cache : Cache count Value)
    (chosen : Fin count) (value : Value) (index : Fin count) (candidate : Value)
    (uncached : cache index = none) (before : index < chosen) :
    CellAllowed accept cache chosen value index candidate ↔ accept candidate = none := by
  simp [CellAllowed, uncached, before, ne_of_lt before]

theorem allowed_chosen (accept : Value → Option Result) (cache : Cache count Value)
    (chosen : Fin count) (value candidate : Value) (compatible : Compatible accept cache chosen value) :
    CellAllowed accept cache chosen value chosen candidate ↔ candidate = value := by
  constructor
  · exact fun allowed => allowed.2.2 rfl
  · intro same
    subst candidate
    refine ⟨?_, fun before => False.elim ((lt_irrefl chosen) before), fun _ => rfl⟩
    intro cached atCache
    exact ((compatible chosen cached atCache).2 rfl).symm

theorem allowed_suffix (accept : Value → Option Result) (cache : Cache count Value)
    (chosen : Fin count) (value : Value) (index : Fin count) (candidate : Value)
    (uncached : cache index = none) (after : chosen < index) :
    CellAllowed accept cache chosen value index candidate := by
  exact ⟨by simp [uncached], fun before => False.elim ((lt_asymm after before)),
    fun same => False.elim ((ne_of_gt after) same)⟩

section Probability
variable {Index : Type} [Fintype Index] [Fintype Value] [SampleableType Value]

/-- Conditioning a complete uniform finite table on coordinatewise
constraints gives a uniform dependent product of the allowed cell types.
The event may observe the entire original table, including its suffix. -/
theorem conditional_product (allowed : Index → Value → Prop)
    (tableSampler : SampleableType (Index → Value))
    (sampler : SampleableType ((index : Index) → {value : Value // allowed index value}))
    (event : (Index → Value) → Prop) :
    Pr{let table ← @uniformSample _ tableSampler}[(∀ index, allowed index (table index)) ∧ event table] /
        Pr{let table ← @uniformSample _ tableSampler}[∀ index, allowed index (table index)] =
      Pr{let family ← @uniformSample _ sampler}[event (fun index => (family index).val)] := by
  classical
  let equivalence : {table : Index → Value // ∀ index, allowed index (table index)} ≃
      ((index : Index) → {value : Value // allowed index value}) :=
    { toFun := fun table index => ⟨table.val index, table.property index⟩
      invFun := fun family => ⟨fun index => (family index).val, fun index => (family index).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have denominator :
      (Finset.univ.filter (fun table : Index → Value => ∀ index, allowed index (table index))).card =
      Fintype.card ((index : Index) → {value : Value // allowed index value}) := by
    simpa only [Fintype.card_subtype] using Fintype.card_congr equivalence
  let eventEquivalence :
      {table : Index → Value // (∀ index, allowed index (table index)) ∧ event table} ≃
      {family : (index : Index) → {value : Value // allowed index value} // event (fun index => (family index).val)} :=
    { toFun := fun table => ⟨fun index => ⟨table.val index, table.property.1 index⟩, table.property.2⟩
      invFun := fun family => ⟨fun index => (family.val index).val,
        (fun index => (family.val index).property), family.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have numerator :
      (Finset.univ.filter (fun table : Index → Value => (∀ index, allowed index (table index)) ∧ event table)).card =
      (Finset.univ.filter (fun family : (index : Index) → {value : Value // allowed index value} =>
        event (fun index => (family index).val))).card := by
    simpa only [Fintype.card_subtype] using Fintype.card_congr eventEquivalence
  rw [SampleableType.prEvent_uniformSample, SampleableType.prEvent_uniformSample,
    SampleableType.prEvent_uniformSample, numerator, denominator]
  simp only [div_eq_mul_inv]
  exact ENNReal.mul_div_mul_right _ _ (by simp) (by simp)

end Probability

/-- Any fixed partition of a uniform residual family splits into independent
uniform subfamilies. In particular the rejected prefix and untouched suffix
are separate factors; this is an all-event identity, not only a marginal. -/
theorem product_split {Index : Type} (Cell : Index → Type) (inside : Index → Prop)
    [DecidablePred inside]
    (wholeSampler : SampleableType ((index : Index) → Cell index))
    (insideSampler : SampleableType ((index : {index : Index // inside index}) → Cell index.val))
    (outsideSampler : SampleableType ((index : {index : Index // ¬inside index}) → Cell index.val))
    (event : ((index : Index) → Cell index) → Prop) :
    Pr{let family ← @uniformSample _ wholeSampler}[event family] =
      Pr{let first ← @uniformSample _ insideSampler; let second ← @uniformSample _ outsideSampler}[
        event ((Equiv.piEquivPiSubtypeProd inside Cell).symm (first, second))] := by
  let := wholeSampler
  let := insideSampler
  let := outsideSampler
  exact (SampleableType.prEvent_uniformSample_pair_of_bijective
    (g := fun first second => (Equiv.piEquivPiSubtypeProd inside Cell).symm (first, second))
    (Equiv.piEquivPiSubtypeProd inside Cell).symm.bijective event).symm

section Residual
variable [Fintype Value] [SampleableType Value]
  {X V K P N S : Type} {components : Nat}
  (construction : Construction X V K P N S components Value Result)

/-- A certified uniform sampler for the nonempty dependent residual
product, constructed from explicit cache compatibility and missing failures. -/
@[instance_reducible] noncomputable def residualSampler (accept : Value → Option Result)
    (cache : Cache count Value) (chosen : Fin count) (value : Value)
    (compatible : Compatible accept cache chosen value) (available : MissingFailures accept cache chosen) :
    SampleableType (ResidualFamily accept cache chosen value) := by
  classical
  letI := family_nonempty accept cache chosen value compatible available
  exact SampleableType.ofFintype _

omit [Fintype Value] [SampleableType Value] in
/-- The exact public first-success outcome plus the fixed cache is a
coordinatewise event. No internal rejected values are included in it. -/
theorem observed_iff_allowed (oracle : X → V) (key : K)
    (schedule : Fin count → Nonce) (distinct : Function.Injective schedule)
    (cache : Cache count Value) (chosen : Fin count) (value : Value) (payload : Result)
    (accepted : construction.search oracle key value = some payload) (table : Fin count → Value) :
    (CacheMatches cache table ∧
      construction.rounds oracle key (List.ofFn fun index => (schedule index, table index)) =
        some (schedule chosen, payload, value)) ↔
      ∀ index, CellAllowed (construction.search oracle key) cache chosen value index (table index) := by
  rw [rounds_eq_some_iff construction oracle key schedule distinct, allowed_iff]
  simp only [accepted, true_and]

omit [Fintype Value] [SampleableType Value] in
/-- Cache compatibility and missing rejection values are precisely the
feasibility conditions for the proposed outcome, not security assumptions. -/
theorem observed_possible_iff (oracle : X → V) (key : K)
    (schedule : Fin count → Nonce) (distinct : Function.Injective schedule)
    (cache : Cache count Value) (chosen : Fin count) (value : Value) (payload : Result)
    (accepted : construction.search oracle key value = some payload) :
    (∃ table, CacheMatches cache table ∧ construction.rounds oracle key
      (List.ofFn fun index => (schedule index, table index)) = some (schedule chosen, payload, value)) ↔
      Compatible (construction.search oracle key) cache chosen value ∧
        MissingFailures (construction.search oracle key) cache chosen := by
  constructor
  · rintro ⟨table, observed⟩
    have allowed := (observed_iff_allowed construction oracle key schedule distinct cache chosen value payload accepted table).mp observed
    exact ⟨compatible_of_allowed _ cache chosen value table allowed,
      missingFailures_of_allowed _ cache chosen value table allowed⟩
  · rintro ⟨compatible, available⟩
    obtain ⟨family⟩ := family_nonempty (construction.search oracle key) cache chosen value compatible available
    exact ⟨unpack family,
      (observed_iff_allowed construction oracle key schedule distinct cache chosen value payload accepted _).mpr
        (fun index => (family index).property)⟩

/-- Exact conditional law of the complete table after the actual fixed
schedule outcome, including every accepted, rejected, cached and suffix cell.
Any certified uniform sampler of the residual family has this same law. -/
theorem conditional_rounds (oracle : X → V) (key : K)
    (schedule : Fin count → Nonce) (distinct : Function.Injective schedule)
    (cache : Cache count Value) (chosen : Fin count) (value : Value) (payload : Result)
    (accepted : construction.search oracle key value = some payload)
    (sampler : SampleableType (ResidualFamily (construction.search oracle key) cache chosen value))
    (event : (Fin count → Value) → Prop) :
    Pr{let table ← $ᵗ (Fin count → Value)}[
        (CacheMatches cache table ∧
          construction.rounds oracle key (List.ofFn fun index => (schedule index, table index)) =
            some (schedule chosen, payload, value)) ∧ event table] /
      Pr{let table ← $ᵗ (Fin count → Value)}[
        CacheMatches cache table ∧
          construction.rounds oracle key (List.ofFn fun index => (schedule index, table index)) =
            some (schedule chosen, payload, value)] =
      Pr{let family ← @uniformSample _ sampler}[event (unpack family)] := by
  have numerator := prEvent_congr ($ᵗ (Fin count → Value))
    (fun table => (CacheMatches cache table ∧ construction.rounds oracle key
      (List.ofFn fun index => (schedule index, table index)) = some (schedule chosen, payload, value)) ∧ event table)
    (fun table => (∀ index, CellAllowed (construction.search oracle key) cache chosen value index (table index)) ∧ event table)
    (fun table => and_congr (observed_iff_allowed construction oracle key schedule distinct cache chosen value payload accepted table) Iff.rfl)
  have denominator := prEvent_congr ($ᵗ (Fin count → Value))
    (fun table => CacheMatches cache table ∧ construction.rounds oracle key
      (List.ofFn fun index => (schedule index, table index)) = some (schedule chosen, payload, value))
    (fun table => ∀ index, CellAllowed (construction.search oracle key) cache chosen value index (table index))
    (observed_iff_allowed construction oracle key schedule distinct cache chosen value payload accepted)
  rw [numerator, denominator]
  exact conditional_product (CellAllowed (construction.search oracle key) cache chosen value)
    (inferInstance : SampleableType (Fin count → Value)) sampler event

omit [Fintype Value] in
/-- Explicitly compatible observations have positive mass; the conditional
law is never an interpretation of division by a zero-probability outcome. -/
theorem observation_positive (oracle : X → V) (key : K)
    (schedule : Fin count → Nonce) (distinct : Function.Injective schedule)
    (cache : Cache count Value) (chosen : Fin count) (value : Value) (payload : Result)
    (accepted : construction.search oracle key value = some payload)
    (compatible : Compatible (construction.search oracle key) cache chosen value)
    (available : MissingFailures (construction.search oracle key) cache chosen) :
    0 < Pr{let table ← $ᵗ (Fin count → Value)}[
      CacheMatches cache table ∧ construction.rounds oracle key
        (List.ofFn fun index => (schedule index, table index)) = some (schedule chosen, payload, value)] := by
  apply (SampleableType.prEvent_uniformSample_pos_iff _).mpr
  obtain ⟨family⟩ := family_nonempty (construction.search oracle key) cache chosen value compatible available
  refine ⟨unpack family, (observed_iff_allowed construction oracle key schedule distinct cache chosen value payload accepted _).mpr ?_⟩
  exact fun index => (family index).property

/-- The residual sampler is derived from compatibility, rather than
postulated as a conditional distribution premise. -/
theorem conditional_residual (oracle : X → V) (key : K)
    (schedule : Fin count → Nonce) (distinct : Function.Injective schedule)
    (cache : Cache count Value) (chosen : Fin count) (value : Value) (payload : Result)
    (accepted : construction.search oracle key value = some payload)
    (compatible : Compatible (construction.search oracle key) cache chosen value)
    (available : MissingFailures (construction.search oracle key) cache chosen)
    (event : (Fin count → Value) → Prop) :
    Pr{let table ← $ᵗ (Fin count → Value)}[
        (CacheMatches cache table ∧
          construction.rounds oracle key (List.ofFn fun index => (schedule index, table index)) =
            some (schedule chosen, payload, value)) ∧ event table] /
      Pr{let table ← $ᵗ (Fin count → Value)}[
        CacheMatches cache table ∧
          construction.rounds oracle key (List.ofFn fun index => (schedule index, table index)) =
            some (schedule chosen, payload, value)] =
      Pr{let family ← @uniformSample _ (residualSampler (construction.search oracle key)
        cache chosen value compatible available)}[event (unpack family)] :=
  conditional_rounds construction oracle key schedule distinct cache chosen value payload accepted _ event

/-- Exhaustion conditions every attempted cell on failure and preserves
the cache exactly. It is retained as its own outcome, not discarded from
the original experiment. -/
theorem conditional_exhaustion (oracle : X → V) (key : K)
    (schedule : Fin count → Nonce) (cache : Cache count Value)
    (sampler : SampleableType ((index : Fin count) → {candidate : Value //
      (∀ cached, cache index = some cached → candidate = cached) ∧
        construction.search oracle key candidate = none}))
    (event : (Fin count → Value) → Prop) :
    Pr{let table ← $ᵗ (Fin count → Value)}[
        (CacheMatches cache table ∧
          construction.rounds oracle key (List.ofFn fun index => (schedule index, table index)) = none) ∧ event table] /
      Pr{let table ← $ᵗ (Fin count → Value)}[
        CacheMatches cache table ∧
          construction.rounds oracle key (List.ofFn fun index => (schedule index, table index)) = none] =
      Pr{let family ← @uniformSample _ sampler}[event (fun index => (family index).val)] := by
  let allowed := fun index candidate =>
    (∀ cached, cache index = some cached → candidate = cached) ∧ construction.search oracle key candidate = none
  have observed (table : Fin count → Value) :
      (CacheMatches cache table ∧ construction.rounds oracle key
        (List.ofFn fun index => (schedule index, table index)) = none) ↔
        ∀ index, allowed index (table index) := by
    rw [rounds_eq_none_iff]
    exact forall_and.symm
  have numerator := prEvent_congr ($ᵗ (Fin count → Value))
    (fun table => (CacheMatches cache table ∧ construction.rounds oracle key
      (List.ofFn fun index => (schedule index, table index)) = none) ∧ event table)
    (fun table => (∀ index, allowed index (table index)) ∧ event table)
    (fun table => and_congr (observed table) Iff.rfl)
  have denominator := prEvent_congr ($ᵗ (Fin count → Value))
    (fun table => CacheMatches cache table ∧ construction.rounds oracle key
      (List.ofFn fun index => (schedule index, table index)) = none)
    (fun table => ∀ index, allowed index (table index)) observed
  rw [numerator, denominator]
  exact conditional_product allowed (inferInstance : SampleableType (Fin count → Value)) sampler event

end Residual

end PQSBImprove.Security.FirstSuccessResidual
