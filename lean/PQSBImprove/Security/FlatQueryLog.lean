/- Every populated shadow-flat cache cell has an actual external query
receipt in the same execution. Private uniform queries are logged separately
and cannot populate a flat cell. Completion receipts then locate their
corresponding flat query without assuming that a candidate was queried.

These statements retain the independent flat table and the exact raw input
partition. A 32-byte component input is not silently treated as an outer
double-hash input; such aliases need their separate raw-query semantics. -/
import PQSBImprove.Security.FlatAgreement

namespace PQSBImprove.Security.FlatQueryLog
open OracleComp OracleSpec LazyDoubleHash LazyDoubleHashFlat

section Logging
variable {Index : Type} {oracle : OracleSpec Index} {Value Result : Type}

theorem logged_map (transform : Value → Result) (client : OracleComp oracle Value) :
    (transform <$> client).withQueryLog =
      (Prod.map transform id) <$> client.withQueryLog := by
  simp only [map_eq_bind_pure_comp, withQueryLog_bind, Function.comp_def, withQueryLog_pure,
    pure_bind, Prod.map_apply, id_eq, List.append_nil]
  rfl

theorem forget_log (client : OracleComp oracle Result) :
    Prod.fst <$> client.withQueryLog = client := by
  simp only [withQueryLog, QueryImpl.fst_map_run_withLogging, simulateQ_id']

theorem logged_projection (client : OracleComp oracle Result) (result : Result × QueryLog oracle)
    (present : result ∈ support client.withQueryLog) : result.1 ∈ support client := by
  have mapped : result.1 ∈ support (Prod.fst <$> client.withQueryLog) := by
    rw [support_map]
    exact ⟨result, present, rfl⟩
  simpa only [withQueryLog, QueryImpl.fst_map_run_withLogging, simulateQ_id'] using mapped

theorem simulated_projection {Target : Type} {target : OracleSpec Target}
    (handler : QueryImpl oracle (OracleComp target)) (client : OracleComp oracle Result)
    (result : Result × QueryLog oracle)
    (present : result ∈ support (simulateQ handler client.withQueryLog)) :
    result.1 ∈ support (simulateQ handler client) := by
  have mapped : result.1 ∈ support (Prod.fst <$> simulateQ handler client.withQueryLog) := by
    rw [support_map]
    exact ⟨result, present, rfl⟩
  rw [← simulateQ_map, forget_log] at mapped
  exact mapped

/-- Retaining the log loses no supported result. It records the same
execution rather than requiring a newly assumed query history. -/
theorem simulated_log_exists {Target : Type} {target : OracleSpec Target}
    (handler : QueryImpl oracle (OracleComp target)) (client : OracleComp oracle Result)
    (result : Result) (present : result ∈ support (simulateQ handler client)) :
    ∃ log, (result, log) ∈ support (simulateQ handler client.withQueryLog) := by
  have equality : Prod.fst <$> simulateQ handler client.withQueryLog = simulateQ handler client := by
    rw [← simulateQ_map, forget_log]
  rw [← equality, support_map] at present
  obtain ⟨⟨output, log⟩, member, same⟩ := present
  subst result
  exact ⟨log, member⟩

end Logging

section Cache
variable {Outer Middle : Type} [DecidableEq Outer] [DecidableEq Middle] [SampleableType Middle]

def Queried (outer : Outer) (log : QueryLog (externalSpec Outer Middle)) : Prop :=
  ∃ value : Middle, (⟨Sum.inr outer, value⟩ : Sigma (externalSpec Outer Middle)) ∈ log

omit [DecidableEq Outer] [DecidableEq Middle] [SampleableType Middle] in
theorem queried_append_left {outer : Outer} {left right : QueryLog (externalSpec Outer Middle)}
    (present : Queried outer left) : Queried outer (left ++ right) := by
  obtain ⟨value, present⟩ := present
  exact ⟨value, List.mem_append_left _ present⟩

omit [DecidableEq Outer] [DecidableEq Middle] [SampleableType Middle] in
theorem queried_append_right {outer : Outer} {left right : QueryLog (externalSpec Outer Middle)}
    (present : Queried outer right) : Queried outer (left ++ right) := by
  obtain ⟨value, present⟩ := present
  exact ⟨value, List.mem_append_right _ present⟩

/-- A single raw step either preserves an old flat cell or executes the
actual external flat query that populates it. This needs no good-cache or
distribution hypothesis and includes every private sampling path. -/
theorem step_origin (query : Outer ⊕ Middle) (cache : Cache Outer Middle)
    (result : (Middle × Cache Outer Middle) × QueryLog (externalSpec Outer Middle))
    (present : result ∈ support ((external query).run cache).withQueryLog)
    (outer : Outer) (value : Middle) (known : result.1.2.flat outer = some value) :
    cache.flat outer = some value ∨ Queried outer result.2 := by
  have projection := logged_projection ((external query).run cache) result present
  cases query with
  | inl input =>
    change result.1 ∈ support (externalFirst input cache) at projection
    cases found : cache.first input with
    | some middle =>
      simp only [externalFirst, found, mem_support_pure_iff] at projection
      exact Or.inl (by simpa only [projection] using known)
    | none =>
      simp only [externalFirst, found, support_map, Set.mem_image] at projection
      obtain ⟨middle, _, same⟩ := projection
      exact Or.inl (by simpa only [← same, recordFirst] using known)
  | inr middle =>
    change result.1 ∈ support (externalSecond middle cache) at projection
    change result ∈ support (externalSecond middle cache).withQueryLog at present
    cases owner : cache.owner middle with
    | none =>
      cases found : cache.second middle with
      | some answer =>
        simp only [externalSecond, owner, found, mem_support_pure_iff] at projection
        exact Or.inl (by simpa only [projection] using known)
      | none =>
        simp only [externalSecond, owner, found, support_map, Set.mem_image] at projection
        obtain ⟨answer, _, same⟩ := projection
        exact Or.inl (by simpa only [← same, recordSecond, owner] using known)
    | some assigned =>
      cases found : cache.flat assigned with
      | some answer =>
        simp only [externalSecond, owner, found, mem_support_pure_iff] at projection
        exact Or.inl (by simpa only [projection] using known)
      | none =>
        simp only [externalSecond, owner, found, logged_map, withQueryLog_query,
          support_map, Set.mem_image, mem_support_bind_iff, mem_support_pure_iff] at present
        obtain ⟨answerLog, ⟨answer, _, sameLog⟩, same⟩ := present
        subst answerLog
        subst result
        by_cases equal : outer = assigned
        · subst outer
          exact Or.inr ⟨answer, by simp⟩
        · exact Or.inl (by simpa only [Prod.map_apply, recordSecond, owner, Function.update_of_ne equal] using known)

/-- Origin accounting for the entire raw client. Logs compose in actual
execution order, and a pre-existing cell remains explicitly distinguished. -/
theorem run_origin {Result : Type} (client : OracleComp (spec Outer Middle) Result)
    (cache : Cache Outer Middle)
    (result : (Result × Cache Outer Middle) × QueryLog (externalSpec Outer Middle))
    (present : result ∈ support ((simulateQ external client).run cache).withQueryLog)
    (outer : Outer) (value : Middle) (known : result.1.2.flat outer = some value) :
    cache.flat outer = some value ∨ Queried outer result.2 := by
  induction client using OracleComp.inductionOn generalizing cache result with
  | pure returned =>
    simp only [simulateQ_pure, StateT.run_pure, withQueryLog_pure, mem_support_pure_iff] at present
    subst result
    exact Or.inl known
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, withQueryLog_bind,
      mem_support_bind_iff, support_map, Set.mem_image] at present
    obtain ⟨head, headMember, tail, tailMember, rfl⟩ := present
    rcases ih head.1.1 head.1.2 tail tailMember known with old | queried
    · rcases step_origin query cache head headMember outer value old with old | queried
      · exact Or.inl old
      · exact Or.inr (queried_append_left queried)
    · exact Or.inr (queried_append_right queried)

/-- From the actual empty initial cache, every populated final flat cell
has a query in this execution's external log, even if the run later fails. -/
theorem cached_queried {Result : Type} (client : OracleComp (spec Outer Middle) Result)
    (result : (Result × Cache Outer Middle) × QueryLog (externalSpec Outer Middle))
    (present : result ∈ support (program client).withQueryLog)
    (outer : Outer) (value : Middle) (known : result.1.2.flat outer = some value) :
    Queried outer result.2 := by
  rcases run_origin client (empty Outer Middle) result present outer value known with absent | queried
  · cases absent
  · exact queried

/-- Fixing the independent flat table and sampling private coins can only
restrict the structural execution support. The external log is retained. -/
theorem supported_cached_queried {Result : Type} (table : Outer → Middle)
    (client : OracleComp (spec Outer Middle) Result)
    (result : (Result × Cache Outer Middle) × QueryLog (externalSpec Outer Middle))
    (present : result ∈ support (simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn table))
      (program client).withQueryLog))
    (outer : Outer) (value : Middle) (known : result.1.2.flat outer = some value) :
    Queried outer result.2 :=
  cached_queried client result (support_simulateQ_subset _ _ present) outer value known

/-- Two actual raw receipts identify a flat cell in the same good final
cache, and therefore an actual external flat query in the same logged run.
The original result and chronological raw receipts are left untouched. -/
theorem receipts_queried {Result : Type} (table : Outer → Middle)
    (client : OracleComp (spec Outer Middle) Result)
    (result : ((Result × QueryLog (spec Outer Middle)) × Cache Outer Middle) ×
      QueryLog (externalSpec Outer Middle))
    (present : result ∈ support (simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn table))
      (program client.withQueryLog).withQueryLog))
    (good : result.1.2.failed = false) (outer : Outer) (middle value : Middle)
    (first : (⟨Sum.inl outer, middle⟩ : Sigma (spec Outer Middle)) ∈ result.1.1.2)
    (second : (⟨Sum.inr middle, value⟩ : Sigma (spec Outer Middle)) ∈ result.1.1.2) :
    Queried outer result.2 ∧ table outer = value := by
  have projected := simulated_projection (unifFwdAnswerImpl (QueryImpl.ofFn table))
    (program client.withQueryLog) result present
  have agreement := FlatAgreement.logged_digest table client result.1 projected good outer middle value first second
  rw [program, FlatAgreement.fixed_run] at projected
  have facts := FlatAgreement.run_facts table client.withQueryLog (empty Outer Middle)
    (empty_invariant Outer Middle) (FlatAgreement.consistent_empty table) result.1 projected
  have cached := FlatAgreement.logged_cached table client (empty Outer Middle)
    (empty_invariant Outer Middle) (FlatAgreement.consistent_empty table) result.1 projected good
  have owner := ((facts.1 good).inverse outer middle).mp (cached _ first)
  have known := ((facts.1 good).mirror middle outer owner).trans (cached _ second)
  exact ⟨supported_cached_queried table client.withQueryLog result present outer value known, agreement⟩

/-- Recording every external query is budget-transparent. Private uniform
queries remain excluded from the original predicated flat-query cost. -/
theorem program_logged_bound {Result : Type} (client : OracleComp (spec Outer Middle) Result)
    (queries : Nat) (bounded : IsTotalQueryBound client queries) :
    IsQueryBoundP (program client).withQueryLog (fun query => query.isRight) queries := by
  rw [isQueryBoundP_withQueryLog_iff]
  exact program_query_bound client queries bounded

end Cache

section Bytes
open Selection ByteDoubleHash TypedHashChain WitnessLocality

/-- Exact relabeling of a selected completion's two actual raw receipts.
The second query uses this execution's returned first-layer value. -/
theorem completed_receipts {bound : Nat} {Result : Type} (enough : 32 ≤ bound)
    (client : OracleComp (byteSpec bound) Result) (requested : Result → List (Input bound))
    (source : Input bound → Middle) (input : Outside32 bound)
    (selected : input.val ∈ requested (evalWithAnswerFn (QueryImpl.ofFn source) client)) :
    (⟨Sum.inl input, source input.val⟩ : Sigma (splitSpec bound)) ∈
        FlatAgreement.byteReceipts enough (shaComplete enough requested client) source ∧
      (⟨Sum.inr (source input.val), source (encoded enough (source input.val))⟩ : Sigma (splitSpec bound)) ∈
        FlatAgreement.byteReceipts enough (shaComplete enough requested client) source := by
  constructor
  · apply List.mem_map.mpr
    refine ⟨⟨input.val, source input.val⟩, ?_, ?_⟩
    · rw [sha_complete_log]
      apply List.mem_append_right
      exact List.mem_flatMap.mpr ⟨input.val, selected, by simp⟩
    · exact congrArg (fun query : Outside32 bound ⊕ Middle =>
        (⟨query, source input.val⟩ : Sigma (splitSpec bound))) (queryEquiv_outside bound enough input)
  · apply List.mem_map.mpr
    refine ⟨⟨encoded enough (source input.val), source (encoded enough (source input.val))⟩, ?_, ?_⟩
    · rw [sha_complete_log]
      apply List.mem_append_right
      exact List.mem_flatMap.mpr ⟨input.val, selected, by simp⟩
    · exact congrArg (fun query : Outside32 bound ⊕ Middle =>
        (⟨query, source (encoded enough (source input.val))⟩ : Sigma (splitSpec bound)))
        (queryEquiv_encoded bound enough (source input.val))

/-- A selected completed outer digest has an actual external flat query in
this same supported run, not merely a raw SHA receipt or requested-list
entry. Arbitrary completion lists and repeated input bytes are allowed. -/
theorem completed_queried {bound : Nat} {Result : Type} (enough : 32 ≤ bound)
    (client : OracleComp (byteSpec bound) Result) (requested : Result → List (Input bound))
    (source : Input bound → Middle) (table : Outside32 bound → Middle)
    (cache : Cache (Outside32 bound) Middle) (log : QueryLog (externalSpec (Outside32 bound) Middle))
    (execution : (((evalWithAnswerFn (QueryImpl.ofFn source) client,
        FlatAgreement.byteReceipts enough (shaComplete enough requested client) source), cache), log) ∈
      support (simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn table))
        (program (compile bound enough (shaComplete enough requested client)).withQueryLog).withQueryLog))
    (good : cache.failed = false) (input : Outside32 bound)
    (selected : input.val ∈ requested (evalWithAnswerFn (QueryImpl.ofFn source) client)) :
    Queried input log ∧ table input = source (encoded enough (source input.val)) := by
  have receipts := completed_receipts enough client requested source input selected
  exact receipts_queried table (compile bound enough (shaComplete enough requested client))
    _ execution good input (source input.val) (source (encoded enough (source input.val))) receipts.1 receipts.2

end Bytes
end PQSBImprove.Security.FlatQueryLog
