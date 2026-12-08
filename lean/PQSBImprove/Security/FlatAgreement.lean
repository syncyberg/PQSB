/- Cached raw observations determine the queried flat digest cells.
The external flat table remains an independently sampled parameter of the
existing simulator. Agreement is proved from actual supported executions,
their completed logs and the explicit no-failure event. -/
import PQSBImprove.Security.WitnessLocality

namespace PQSBImprove.Security.FlatAgreement
open OracleComp OracleSpec LazyDoubleHash LazyDoubleHashFlat

section Cache
variable {Outer Middle : Type} [DecidableEq Outer] [DecidableEq Middle]

def Consistent (table : Outer → Middle) (cache : Cache Outer Middle) : Prop :=
  ∀ outer value, cache.flat outer = some value → table outer = value

def Extends (before after : Cache Outer Middle) : Prop :=
  ∀ query value, before.raw query = some value → after.raw query = some value

omit [DecidableEq Outer] [DecidableEq Middle] in
theorem extends_refl (cache : Cache Outer Middle) : Extends cache cache := fun _ _ known => known

omit [DecidableEq Outer] [DecidableEq Middle] in
theorem extends_trans {first middle last : Cache Outer Middle}
    (left : Extends first middle) (right : Extends middle last) : Extends first last :=
  fun query value known => right query value (left query value known)

theorem extends_first (cache : Cache Outer Middle) (outer : Outer) (middle : Middle)
    (fresh : cache.first outer = none) : Extends cache (recordFirst cache outer middle) := by
  intro query value known
  rw [raw_recordFirst]
  have different : query ≠ .inl outer := by
    intro same
    subst query
    change cache.first outer = some value at known
    rw [fresh] at known
    cases known
  rw [QueryCache.cacheQuery_of_ne _ _ different]
  exact known

theorem extends_second (cache : Cache Outer Middle) (middle value : Middle)
    (fresh : cache.second middle = none) : Extends cache (recordSecond cache middle value) := by
  intro query previous known
  rw [raw_recordSecond]
  have different : query ≠ .inr middle := by
    intro same
    subst query
    change cache.second middle = some previous at known
    rw [fresh] at known
    cases known
  rw [QueryCache.cacheQuery_of_ne _ _ different]
  exact known

omit [DecidableEq Outer] [DecidableEq Middle] in
theorem consistent_empty (table : Outer → Middle) : Consistent table (empty Outer Middle) := by
  intro outer value impossible
  cases impossible

theorem consistent_first {table : Outer → Middle} {cache : Cache Outer Middle}
    (valid : Consistent table cache) (outer : Outer) (middle : Middle) :
    Consistent table (recordFirst cache outer middle) := valid

theorem consistent_second {table : Outer → Middle} {cache : Cache Outer Middle}
    (valid : Consistent table cache) (middle value : Middle)
    (answer : ∀ outer, cache.owner middle = some outer → table outer = value) :
    Consistent table (recordSecond cache middle value) := by
  intro outer found known
  cases owner : cache.owner middle with
  | none => exact valid outer found (by simpa only [recordSecond, owner] using known)
  | some assigned =>
    by_cases same : outer = assigned
    · subst outer
      have equal : value = found := by
        simpa only [recordSecond, owner, Function.update_self, Option.some.injEq] using known
      exact (answer assigned owner).trans equal
    · exact valid outer found (by simpa only [recordSecond, owner, Function.update_of_ne same] using known)

variable [SampleableType Middle]

def fixed (table : Outer → Middle) : QueryImpl (spec Outer Middle) (StateT (Cache Outer Middle) ProbComp) :=
  (unifFwdAnswerImpl (QueryImpl.ofFn table)).mapStateTBase external

omit [DecidableEq Outer] [DecidableEq Middle] in
theorem forward_uniform (table : Outer → Middle) :
    simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn table))
      (liftM ($ᵗ Middle) : OracleComp (externalSpec Outer Middle) Middle) = $ᵗ Middle := by
  change simulateQ (QueryImpl.id' unifSpec + ((QueryImpl.ofFn table).liftTarget ProbComp))
    (OracleComp.liftComp ($ᵗ Middle) _) = _
  rw [QueryImpl.simulateQ_add_liftComp_left]
  simp

theorem fixed_first (table : Outer → Middle) (outer : Outer) (cache : Cache Outer Middle) :
    (fixed table (.inl outer)).run cache = firstStep outer cache := by
  change simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn table)) (externalFirst outer cache) = _
  cases found : cache.first outer <;>
    simp only [externalFirst, firstStep, found, simulateQ_pure, simulateQ_map, forward_uniform]

theorem fixed_second (table : Outer → Middle) (middle : Middle) (cache : Cache Outer Middle) :
    (fixed table (.inr middle)).run cache =
      match cache.owner middle with
      | none => realSecond middle cache
      | some outer => match cache.flat outer with
        | some value => pure (value, cache)
        | none => pure (table outer, recordSecond cache middle (table outer)) := by
  change simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn table)) (externalSecond middle cache) = _
  cases owner : cache.owner middle with
  | none =>
    cases found : cache.second middle <;>
      simp only [externalSecond, realSecond, owner, found, simulateQ_pure, simulateQ_map, forward_uniform]
  | some outer =>
    cases found : cache.flat outer <;>
      simp [externalSecond, owner, found, unifFwdAnswerImpl]
    rfl

theorem fixed_run {Result : Type} (table : Outer → Middle)
    (client : OracleComp (spec Outer Middle) Result) (cache : Cache Outer Middle) :
    simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn table)) ((simulateQ external client).run cache) =
      (simulateQ (fixed table) client).run cache :=
  QueryImpl.simulateQ_mapStateTBase_run _ _ _ _

/-- The flat table is consistent with the shadow cache unconditionally.
The actual raw cache extends past observations whenever failure has not
occurred, and then includes this query's returned value. -/
theorem step_facts (table : Outer → Middle) (query : Outer ⊕ Middle)
    (cache : Cache Outer Middle) (invariant : cache.Invariant) (consistent : Consistent table cache)
    (result : Middle × Cache Outer Middle) (member : result ∈ support ((fixed table query).run cache)) :
    result.2.Invariant ∧ Consistent table result.2 ∧
      (result.2.failed = false → cache.failed = false ∧ Extends cache result.2 ∧
        result.2.raw query = some result.1) := by
  cases query with
  | inl outer =>
    rw [fixed_first] at member
    cases found : cache.first outer with
    | some middle =>
      simp only [firstStep, found, mem_support_pure_iff] at member
      subst result
      exact ⟨invariant, consistent, fun good => ⟨good, extends_refl cache, found⟩⟩
    | none =>
      simp only [firstStep, found, support_map, Set.mem_image] at member
      obtain ⟨middle, _, rfl⟩ := member
      refine ⟨recordFirst_invariant invariant outer middle found,
        consistent_first consistent outer middle, fun good => ⟨?_, extends_first cache outer middle found, ?_⟩⟩
      · have parts : cache.failed = false ∧ (cache.owner middle).isSome = false ∧
            (cache.second middle).isSome = false := by
          simpa only [recordFirst, Bool.or_eq_false_iff, and_assoc] using good
        exact parts.1
      · rw [raw_recordFirst, QueryCache.cacheQuery_self]
  | inr middle =>
    rw [fixed_second] at member
    cases owner : cache.owner middle with
    | none =>
      cases found : cache.second middle with
      | some value =>
        simp only [owner, realSecond, found, mem_support_pure_iff] at member
        subst result
        exact ⟨invariant, consistent, fun good => ⟨good, extends_refl cache, found⟩⟩
      | none =>
        simp only [owner, realSecond, found, support_map, Set.mem_image] at member
        obtain ⟨value, _, rfl⟩ := member
        refine ⟨recordSecond_invariant invariant middle value,
          consistent_second consistent middle value (fun outer known => ?_), fun good =>
            ⟨good, extends_second cache middle value found, ?_⟩⟩
        · rw [owner] at known
          cases known
        · rw [raw_recordSecond, QueryCache.cacheQuery_self]

    | some outer =>
      cases found : cache.flat outer with
      | some value =>
        simp only [owner, found, mem_support_pure_iff] at member
        subst result
        refine ⟨invariant, consistent, fun good => ⟨good, extends_refl cache, ?_⟩⟩
        exact ((invariant good).mirror middle outer owner).symm.trans found
      | none =>
        simp only [owner, found, mem_support_pure_iff] at member
        subst result
        refine ⟨recordSecond_invariant invariant middle (table outer),
          consistent_second consistent middle (table outer) (fun assigned known => ?_), fun good =>
            ⟨good, extends_second cache middle (table outer) ?_, ?_⟩⟩
        · have equal : assigned = outer := Option.some.inj (known.symm.trans owner)
          exact congrArg table equal
        · exact ((invariant good).mirror middle outer owner).symm.trans found
        · rw [raw_recordSecond, QueryCache.cacheQuery_self]


theorem run_facts {Result : Type} (table : Outer → Middle)
    (client : OracleComp (spec Outer Middle) Result) (cache : Cache Outer Middle)
    (invariant : cache.Invariant) (consistent : Consistent table cache)
    (result : Result × Cache Outer Middle)
    (member : result ∈ support ((simulateQ (fixed table) client).run cache)) :
    result.2.Invariant ∧ Consistent table result.2 ∧
      (result.2.failed = false → cache.failed = false ∧ Extends cache result.2) := by
  induction client using OracleComp.inductionOn generalizing cache result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at member
    subst result
    exact ⟨invariant, consistent, fun good => ⟨good, extends_refl cache⟩⟩
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at member
    obtain ⟨intermediate, step, rest⟩ := member
    have head := step_facts table query cache invariant consistent intermediate step
    have tail := ih intermediate.1 intermediate.2 head.1 head.2.1 result rest
    refine ⟨tail.1, tail.2.1, fun good => ?_⟩
    have restGood := tail.2.2 good
    have headGood := head.2.2 restGood.1
    exact ⟨headGood.1, extends_trans headGood.2.1 restGood.2⟩

omit [DecidableEq Outer] [DecidableEq Middle] [SampleableType Middle] in
theorem logged_query {Result : Type} (query : Outer ⊕ Middle)
    (next : Middle → OracleComp (spec Outer Middle) Result) :
    (liftM ((spec Outer Middle).query query) >>= next).withQueryLog =
      (do let value ← (spec Outer Middle).query query
          (fun result => (result.1, ⟨query, value⟩ :: result.2)) <$> (next value).withQueryLog) := by
  simp only [withQueryLog_bind, withQueryLog_query, bind_assoc, pure_bind,
    List.singleton_append]
  rfl

/-- Every chronological raw response remains in the final cache on a good
run. This includes repeated and explicitly prequeried second-layer inputs. -/
theorem logged_cached {Result : Type} (table : Outer → Middle)
    (client : OracleComp (spec Outer Middle) Result) (cache : Cache Outer Middle)
    (invariant : cache.Invariant) (consistent : Consistent table cache)
    (result : (Result × QueryLog (spec Outer Middle)) × Cache Outer Middle)
    (member : result ∈ support ((simulateQ (fixed table) client.withQueryLog).run cache))
    (good : result.2.failed = false) :
    ∀ entry ∈ result.1.2, result.2.raw entry.1 = some entry.2 := by
  induction client using OracleComp.inductionOn generalizing cache result with
  | pure value =>
    simp only [withQueryLog_pure, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at member
    subst result
    simp
  | query_bind query next ih =>
    rw [logged_query] at member
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff,
      simulateQ_map, StateT.run_map, support_map, Set.mem_image] at member
    obtain ⟨intermediate, step, tail, tailMember, rfl⟩ := member
    have head := step_facts table query cache invariant consistent intermediate step
    have rest := run_facts table (next intermediate.1).withQueryLog intermediate.2
      head.1 head.2.1 tail tailMember
    have restGood := rest.2.2 good
    have headGood := head.2.2 restGood.1
    intro entry present
    simp only [List.mem_cons] at present
    rcases present with rfl | present
    · exact restGood.2 _ _ headGood.2.2
    · exact ih intermediate.1 intermediate.2 head.1 head.2.1 tail tailMember good entry present

omit [DecidableEq Outer] [DecidableEq Middle] [SampleableType Middle] in
/-- A queried complete two-step digest agrees with the external flat table
whenever both raw receipts are present in the final good cache. -/
theorem cached_digest (table : Outer → Middle) (cache : Cache Outer Middle)
    (invariant : cache.Invariant) (consistent : Consistent table cache)
    (good : cache.failed = false) (outer : Outer) (middle value : Middle)
    (first : cache.first outer = some middle) (second : cache.second middle = some value) :
    table outer = value := by
  have owner := ((invariant good).inverse outer middle).mp first
  exact consistent outer value (((invariant good).mirror middle outer owner).trans second)

theorem logged_digest {Result : Type} (table : Outer → Middle)
    (client : OracleComp (spec Outer Middle) Result)
    (result : (Result × QueryLog (spec Outer Middle)) × Cache Outer Middle)
    (member : result ∈ support (simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn table))
      (program client.withQueryLog))) (good : result.2.failed = false)
    (outer : Outer) (middle value : Middle)
    (first : ⟨Sum.inl outer, middle⟩ ∈ result.1.2)
    (second : ⟨Sum.inr middle, value⟩ ∈ result.1.2) : table outer = value := by
  rw [program, fixed_run] at member
  have facts := run_facts table client.withQueryLog (empty Outer Middle)
    (empty_invariant Outer Middle) (consistent_empty table) result member
  have cached := logged_cached table client (empty Outer Middle)
    (empty_invariant Outer Middle) (consistent_empty table) result member good
  exact cached_digest table result.2 facts.1 facts.2.1 good outer middle value
    (cached _ first) (cached _ second)

end Cache

section Bytes
open Selection ByteDoubleHash TypedHashChain WitnessLocality
open Transaction OracleDisclosure Segwit Encoding ECDSA FixedQueries Curve.DigestSampling
open scoped Classical

/-- The original byte log is relabeled by the proved byte-domain bijection.
The result and the chronological byte responses are still those of `source`;
the independent flat table is a separate simulator parameter. -/
def byteReceipts {bound : Nat} {Result : Type} (enough : 32 ≤ bound)
    (client : OracleComp (byteSpec bound) Result) (source : Input bound → Middle) :
    QueryLog (splitSpec bound) :=
  (tableQueryLog client source).map
    (fun entry => ⟨queryEquiv bound enough entry.1, source entry.1⟩)

theorem completed_digest_agreement {bound : Nat} {Result : Type} (enough : 32 ≤ bound)
    (client : OracleComp (byteSpec bound) Result) (requested : Result → List (Input bound))
    (source : Input bound → Middle) (table : Outside32 bound → Middle)
    (cache : Cache (Outside32 bound) Middle)
    (execution : ((evalWithAnswerFn (QueryImpl.ofFn source) client,
        byteReceipts enough (shaComplete enough requested client) source), cache) ∈
      support (simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn table))
        (program (compile bound enough (shaComplete enough requested client)).withQueryLog)))
    (good : cache.failed = false) (input : Outside32 bound)
    (selected : input.val ∈ requested (evalWithAnswerFn (QueryImpl.ofFn source) client)) :
    table input = source (encoded enough (source input.val)) := by
  apply logged_digest table (compile bound enough (shaComplete enough requested client))
    _ execution good input (source input.val) (source (encoded enough (source input.val)))
  · apply List.mem_map.mpr
    refine ⟨⟨input.val, source input.val⟩, ?_, ?_⟩
    · rw [sha_complete_log]
      apply List.mem_append_right
      exact List.mem_flatMap.mpr ⟨input.val, selected, by simp⟩
    · exact congrArg (fun query : Outside32 bound ⊕ Middle =>
        (⟨query, source input.val⟩ : Sigma (fun _ : Outside32 bound ⊕ Middle => Middle)))
        (ByteDoubleHash.queryEquiv_outside bound enough input)
  · apply List.mem_map.mpr
    refine ⟨⟨encoded enough (source input.val), source (encoded enough (source input.val))⟩, ?_, ?_⟩
    · rw [sha_complete_log]
      apply List.mem_append_right
      exact List.mem_flatMap.mpr ⟨input.val, selected, by simp⟩
    · exact congrArg (fun query : Outside32 bound ⊕ Middle =>
        (⟨query, source (encoded enough (source input.val))⟩ :
          Sigma (fun _ : Outside32 bound ⊕ Middle => Middle)))
        (ByteDoubleHash.queryEquiv_encoded bound enough (source input.val))

/-- Extend the finite independent table to bytes only for stating the exact
existing block event. All used BIP143 inputs are proved to select the first
branch. Values on other lengths are irrelevant to this application. -/
def flatWord {bound : Nat} (table : Outside32 bound → Middle) (input : Bytes) : Word :=
  if valid : input.length ≤ bound ∧ input.length ≠ 32 then
    DoubleHashCandidates.word (table ⟨ofBytes input valid.1, valid.2⟩)
  else 0

theorem flatWord_outer {bound : Nat} (table : Outside32 bound → Middle) (input : Outside32 bound) :
    flatWord table (bytes input.val) = DoubleHashCandidates.word (table input) := by
  have valid : (bytes input.val).length ≤ bound ∧ (bytes input.val).length ≠ 32 :=
    ⟨bytes_bound input.val, input.property⟩
  rw [flatWord, dite_eq_left valid]
  have same : (⟨ofBytes (bytes input.val) valid.1, valid.2⟩ : Outside32 bound) = input :=
    Subtype.ext (bytes_injective bound rfl)
  exact congrArg (fun outer => DoubleHashCandidates.word (table outer)) same

def actualInput {bound : Nat} (algorithms : OracleSoundness.Algorithms) (context : Sighash.Context)
    (references : Fin 113 → ReferenceOpening) (first : Nat) (pub : Bytes)
    (query : Query)
    (bounded : (queryBytes algorithms.hash256 context
      (referencePool algorithms.scriptHash references) first pub query).length ≤ bound) : Outside32 bound :=
  bip143Outer algorithms.hash256 context
    (Sighash.actualGateContext (referencePool algorithms.scriptHash references) first pub query.1) query.2 bounded

theorem actualInput_bytes {bound : Nat} (algorithms : OracleSoundness.Algorithms) (context : Sighash.Context)
    (references : Fin 113 → ReferenceOpening) (first : Nat) (pub : Bytes)
    (query : Query) (bounded : (queryBytes algorithms.hash256 context
      (referencePool algorithms.scriptHash references) first pub query).length ≤ bound) :
    bytes (actualInput algorithms context references first pub query bounded).val =
      queryBytes algorithms.hash256 context (referencePool algorithms.scriptHash references) first pub query := rfl

/-- The source algorithm is only a deterministic interpretation of the same
raw byte answers. No uniformity or independence conclusion is attached to it.
The executable completion list must actually contain the witness's queries;
its construction and any component-hash computations remain charged to the
original client or the explicit completion budget. -/
theorem completed_byte_agreement {bound : Nat} {Result : Type} (enough : 32 ≤ bound)
    (client : OracleComp (byteSpec bound) Result) (requested : Result → List (Input bound))
    (source : Input bound → Middle) (table : Outside32 bound → Middle)
    (cache : Cache (Outside32 bound) Middle)
    (execution : ((evalWithAnswerFn (QueryImpl.ofFn source) client,
        byteReceipts enough (shaComplete enough requested client) source), cache) ∈
      support (simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn table))
        (program (compile bound enough (shaComplete enough requested client)).withQueryLog)))
    (good : cache.failed = false) (algorithms : OracleSoundness.Algorithms)
    (sameSource : ∀ input, source input = algorithms.sha256 (bytes input))
    (context : Sighash.Context) (references : Fin 113 → ReferenceOpening)
    (first : Nat) (pub : Bytes) (trace : WitnessTrace)
    (bounded : ∀ query, (queryBytes algorithms.hash256 context
      (referencePool algorithms.scriptHash references) first pub query).length ≤ bound)
    (included : ∀ query ∈ queries (traceTypes trace),
      (actualInput algorithms context references first pub query (bounded query)).val ∈
        requested (evalWithAnswerFn (QueryImpl.ofFn source) client)) :
    ∀ input ∈ byteQueries algorithms context references first pub trace,
      digestWord algorithms input = flatWord table input := by
  intro input member
  obtain ⟨query, present, rfl⟩ := List.mem_map.mp member
  let outer := actualInput algorithms context references first pub query (bounded query)
  have agree := completed_digest_agreement enough client requested source table cache execution good
    outer (included query present)
  have digest : source (encoded enough (source outer.val)) = algorithms.hash256 (bytes outer.val) := by
    rw [sameSource, bytes_encoded, sameSource]
    rfl
  change digestWord algorithms (bytes outer.val) = flatWord table (bytes outer.val)
  rw [flatWord_outer, agree, digest]
  rfl

/-- The receipt package is exactly the completed raw client's deterministic
observation, retaining the original full result rather than a success bit. -/
theorem completed_observations {bound : Nat} {Result : Type} (enough : 32 ≤ bound)
    (client : OracleComp (byteSpec bound) Result) (requested : Result → List (Input bound))
    (source : Input bound → Middle) :
    evalWithAnswerFn (QueryImpl.ofFn (splitTable bound enough source))
      (compile bound enough (shaComplete enough requested client)).withQueryLog =
      (evalWithAnswerFn (QueryImpl.ofFn source) client,
        byteReceipts enough (shaComplete enough requested client) source) := by
  rw [evalWithAnswerFn_withQueryLog, compile_eval, sha_complete_eval]
  exact congrArg (Prod.mk _) (compile_log bound enough (shaComplete enough requested client) source)

theorem completed_raw_budget {bound : Nat} {Result : Type} (enough : 32 ≤ bound)
    (client : OracleComp (byteSpec bound) Result) (requested : Result → List (Input bound))
    (queries : Nat) (bounded : IsTotalQueryBound client queries)
    (length : ∀ result, (requested result).length ≤ 25) :
    IsTotalQueryBound (compile bound enough (shaComplete enough requested client)).withQueryLog
      (queries + 50) := by
  rw [isTotalQueryBound_withQueryLog_iff]
  exact compile_budget bound enough _ _ (sha_complete_bound enough requested client queries bounded length)

/-- Private simulator draws are excluded from the flat-oracle charge; there
are at most Q+50 actual flat queries after the real raw completion. -/
theorem completed_flat_budget {bound : Nat} {Result : Type} (enough : 32 ≤ bound)
    (client : OracleComp (byteSpec bound) Result) (requested : Result → List (Input bound))
    (queries : Nat) (bounded : IsTotalQueryBound client queries)
    (length : ∀ result, (requested result).length ≤ 25) :
    IsQueryBoundP (program (compile bound enough (shaComplete enough requested client)).withQueryLog)
      (fun query => query.isRight) (queries + 50) :=
  program_query_bound _ _ (completed_raw_budget enough client requested queries bounded length)

open scoped ENNReal in
/-- The no-failure qualification in the agreement theorems has the already
proved adaptive hazard, charged to the completed actual raw query budget. -/
theorem completed_failure_bound {bound : Nat} {Result : Type} (enough : 32 ≤ bound)
    (client : OracleComp (byteSpec bound) Result) (requested : Result → List (Input bound))
    (queries : Nat) (bounded : IsTotalQueryBound client queries)
    (length : ∀ result, (requested result).length ≤ 25) :
    Pr{let table ← $ᵗ (Outside32 bound → Middle);
       let result ← simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn table))
         (program (compile bound enough (shaComplete enough requested client)).withQueryLog)}[
      result.2.failed = true] ≤
      (((queries + 50) * (queries + 49) : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞)) := by
  have hazard := LazyDoubleHashBounds.ideal_failure_bound
      (compile bound enough (shaComplete enough requested client)).withQueryLog
      (queries + 50) (completed_raw_budget enough client requested queries bounded length)
  rw [(uniform_flat_law (compile bound enough (shaComplete enough requested client)).withQueryLog).prEvent_eq
    (fun result => result.2.failed = true)] at hazard
  simpa only [prEvent_norm, middle_card, Nat.cast_pow, Nat.cast_ofNat,
    show queries + 50 - 1 = queries + 49 by omega] using hazard

attribute [local irreducible] PQSB.pairsD Curve.affineFiber Curve.reducedFiber Curve.curveData
  PQSB.tagArrangementCount PQSB.arrNum PQSB.IsTagArrangement PQSB.RelaxedAccepts

/-- Completed actual byte observations in a good supported simulator run
reach the same counted block event. This proves the required local agreement
instead of assuming it. Fixed-prior, representative preservation and same
source-byte interpretation remain explicit; adaptive-family probability
composition is a separate obligation. -/
theorem completed_block_hit {bound : Nat} {Result Index : Type} (enough : 32 ≤ bound)
    (client : OracleComp (byteSpec bound) Result) (requested : Result → List (Input bound))
    (source : Input bound → Middle) (table : Outside32 bound → Middle)
    (cache : Cache (Outside32 bound) Middle)
    (execution : ((evalWithAnswerFn (QueryImpl.ofFn source) client,
        byteReceipts enough (shaComplete enough requested client) source), cache) ∈
      support (simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn table))
        (program (compile bound enough (shaComplete enough requested client)).withQueryLog)))
    (good : cache.failed = false) (algorithms : OracleSoundness.Algorithms)
    (sameSource : ∀ input, source input = algorithms.sha256 (bytes input))
    (contexts : Index → Sighash.Context) (references : Fin 113 → ReferenceOpening)
    {first : Nat} (supported : first ∈ [55, 56, 57, 58]) (pub : Bytes) (index : Index)
    (trace : WitnessTrace) (openingIndices : Fin 8 → Fin 113) (tagIndices : Fin 3 → Fin 113)
    (openings tags : Finset (Fin 113))
    (accepted : PQSB.TagAccepts 113 openingIndices tagIndices)
    (checks : ECVGates (algorithms.environment (contexts index)) (encode (finalCode pub))
      (limits first) (fullBytes (referencePool algorithms.scriptHash references) first pub) trace.frames)
    (origins : OpeningReferencesAt references trace.frames openingIndices)
    (disclosed : DisclosedIndices openings tags openingIndices tagIndices)
    (bounded : ∀ query, (queryBytes algorithms.hash256 (contexts index)
      (referencePool algorithms.scriptHash references) first pub query).length ≤ bound)
    (included : ∀ query ∈ WitnessLocality.queries (traceTypes trace),
      (actualInput algorithms (contexts index) references first pub query (bounded query)).val ∈
        requested (evalWithAnswerFn (QueryImpl.ofFn source) client))
    (preserved : ∀ gate hashType, (oracleFamily algorithms contexts references first pub).query index gate hashType =
      (oracleFamily algorithms contexts references first pub).query
        (TransactionBlocks.representative
          (TransactionBlocks.keyOf (oracleFamily algorithms contexts references first pub) index)) gate hashType) :
    AdaptiveBlocks.Hit (fun _ => countingParameters references supported openings tags)
      (TransactionBlocks.alternatives (oracleFamily algorithms contexts references first pub) (flatWord table))
      (TransactionBlocks.keyOf (oracleFamily algorithms contexts references first pub) index)
      (TransactionBlocks.allAnswers (oracleFamily algorithms contexts references first pub) (flatWord table)) := by
  apply block_hit_of_local_agreement algorithms contexts references supported pub index trace
    openingIndices tagIndices openings tags (flatWord table) accepted checks origins disclosed
  · exact completed_byte_agreement enough client requested source table cache execution good algorithms
      sameSource (contexts index) references first pub trace bounded included
  · exact preserved

end Bytes
end PQSBImprove.Security.FlatAgreement
