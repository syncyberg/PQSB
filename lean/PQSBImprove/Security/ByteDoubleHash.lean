/- Full finite raw SHA byte-domain refinement. Exactly 32-byte inputs are
the intermediate domain; every other bounded byte string remains an outer
input. Script openings, component serializations and malformed messages are
retained under their exact bytes and lengths.
Relabeling preserves actual bytes, adaptive results, transcripts and budgets.
This does not yet identify adaptive transaction counting with an independent
flat-candidate game, nor assert concrete or quantum SHA security. -/
import PQSBImprove.Security.LazyDoubleHashFlat

namespace PQSBImprove.Security.ByteDoubleHash
open Selection Sighash OracleComp OracleSpec TypedHashChain
open scoped ENNReal

abbrev Input (bound : Nat) := BoundedBytes bound
abbrev Outside32 (bound : Nat) := {input : Input bound // (bytes input).length ≠ 32}
abbrev byteSpec (bound : Nat) : OracleSpec (Input bound) := OracleSpec.ofFn (fun _ => Middle)
abbrev splitSpec (bound : Nat) := LazyDoubleHash.spec (Outside32 bound) Middle

instance byteRangeSampleable (bound : Nat) : ∀ input, SampleableType (byteSpec bound input) :=
  fun _ => inferInstanceAs (SampleableType Middle)

instance splitRangeSampleable (bound : Nat) : ∀ input, SampleableType (splitSpec bound input) :=
  fun _ => inferInstanceAs (SampleableType Middle)

def encoded {bound : Nat} (enough : 32 ≤ bound) (middle : Middle) : Input bound :=
  ofBytes (List.ofFn middle) (by simpa only [List.length_ofFn] using enough)

@[simp] theorem bytes_encoded {bound : Nat} (enough : 32 ≤ bound) (middle : Middle) :
    bytes (encoded enough middle) = List.ofFn middle := rfl

def decode32 {bound : Nat} (input : Input bound) (length : (bytes input).length = 32) : Middle :=
  fun index => (bytes input)[index.val]'(by omega)

theorem encode_decode32 {bound : Nat} (input : Input bound) (length : (bytes input).length = 32) :
    List.ofFn (decode32 input length) = bytes input := by
  apply List.ext_getElem
  · simpa only [List.length_ofFn] using length.symm
  · intro index leftBound rightBound
    simp only [List.getElem_ofFn, decode32]

theorem decode32_encoded {bound : Nat} (enough : 32 ≤ bound) (middle : Middle) :
    decode32 (encoded enough middle) (by simp) = middle := by
  funext index
  simp only [decode32, bytes_encoded, List.getElem_ofFn]

/-- The exact partition is a bijection, retaining every byte and length. -/
def queryEquiv (bound : Nat) (enough : 32 ≤ bound) : Input bound ≃ Outside32 bound ⊕ Middle where
  toFun input := if length : (bytes input).length = 32 then
    .inr (decode32 input length) else .inl ⟨input, length⟩
  invFun := Sum.elim Subtype.val (encoded enough)
  left_inv input := by
    dsimp only
    split
    next length => exact bytes_injective bound (encode_decode32 input length)
    next => rfl
  right_inv query := by
    cases query with
    | inl outside => simp only [Sum.elim_inl, outside.property, ↓reduceDIte]
    | inr middle => simp only [Sum.elim_inr, bytes_encoded, List.length_ofFn,
        ↓reduceDIte, decode32_encoded]

@[simp] theorem queryEquiv_encoded (bound : Nat) (enough : 32 ≤ bound) (middle : Middle) :
    queryEquiv bound enough (encoded enough middle) = .inr middle :=
  (queryEquiv bound enough).apply_symm_apply (.inr middle)

@[simp] theorem queryEquiv_outside (bound : Nat) (enough : 32 ≤ bound) (outside : Outside32 bound) :
    queryEquiv bound enough outside.val = .inl outside :=
  (queryEquiv bound enough).apply_symm_apply (.inl outside)

def route (bound : Nat) (enough : 32 ≤ bound) :
    QueryImpl (byteSpec bound) (OracleComp (splitSpec bound)) :=
  ⟨fun input => (splitSpec bound).query (queryEquiv bound enough input)⟩

def compile {Result : Type} (bound : Nat) (enough : 32 ≤ bound)
    (client : OracleComp (byteSpec bound) Result) : OracleComp (splitSpec bound) Result :=
  simulateQ (route bound enough) client

def splitTable (bound : Nat) (enough : 32 ≤ bound) (table : Input bound → Middle) :
    Outside32 bound ⊕ Middle → Middle := table ∘ (queryEquiv bound enough).symm

@[simp] theorem route_eval (bound : Nat) (enough : 32 ≤ bound) (table : Input bound → Middle)
    (input : Input bound) :
    evalWithAnswerFn (QueryImpl.ofFn (splitTable bound enough table)) (route bound enough input) =
      table input := by
  simp [route, splitTable]

theorem compile_eval {Result : Type} (bound : Nat) (enough : 32 ≤ bound)
    (client : OracleComp (byteSpec bound) Result) (table : Input bound → Middle) :
    evalWithAnswerFn (QueryImpl.ofFn (splitTable bound enough table)) (compile bound enough client) =
      evalWithAnswerFn (QueryImpl.ofFn table) client := by
  rw [compile, evalWithAnswerFn_simulateQ]
  congr 1
  apply QueryImpl.ext
  intro input
  exact route_eval bound enough table input

theorem compile_log {Result : Type} (bound : Nat) (enough : 32 ≤ bound)
    (client : OracleComp (byteSpec bound) Result) (table : Input bound → Middle) :
    tableQueryLog (compile bound enough client) (splitTable bound enough table) =
      (tableQueryLog client table).map (fun entry => ⟨queryEquiv bound enough entry.1, table entry.1⟩) := by
  rw [compile, tableQueryLog_simulateQ]
  rw [show (fun input => evalWithAnswerFn (QueryImpl.ofFn (splitTable bound enough table))
    (route bound enough input)) = table from funext (route_eval bound enough table)]
  simp only [route, tableQueryLog_query, List.map_eq_flatMap, splitTable,
    Function.comp_apply, Equiv.symm_apply_apply]

theorem compile_budget {Result : Type} (bound : Nat) (enough : 32 ≤ bound)
    (client : OracleComp (byteSpec bound) Result) (queries : Nat)
    (bounded : IsTotalQueryBound client queries) :
    IsTotalQueryBound (compile bound enough client) queries := by
  apply bounded.simulateQ_of_step
  intro input
  simp [route, IsTotalQueryBound]

section RandomOracle
open scoped Classical
variable (bound : Nat) (enough : 32 ≤ bound)

def cacheProjection (cache : (splitSpec bound).QueryCache) : (byteSpec bound).QueryCache :=
  ⟨fun input => cache (queryEquiv bound enough input)⟩

@[simp] theorem cacheProjection_empty :
    cacheProjection bound enough ∅ = ∅ := by
  apply QueryCache.ext; intro input; rfl

theorem cacheProjection_insert (cache : (splitSpec bound).QueryCache)
    (input : Input bound) (value : Middle) :
    cacheProjection bound enough (cache.cacheQuery (queryEquiv bound enough input) value) =
      (cacheProjection bound enough cache).cacheQuery input value := by
  apply QueryCache.ext
  intro other
  by_cases same : other = input
  · subst other
    change cache.cacheQuery (queryEquiv bound enough input) value (queryEquiv bound enough input) = _
    rw [QueryCache.cacheQuery_self, QueryCache.cacheQuery_self]
  · have different := (queryEquiv bound enough).injective.ne same
    change cache.cacheQuery (queryEquiv bound enough input) value (queryEquiv bound enough other) = _
    rw [QueryCache.cacheQuery_of_ne _ _ different, QueryCache.cacheQuery_of_ne _ _ same]
    rfl

noncomputable def renamedOracle : QueryImpl (byteSpec bound) (StateT (splitSpec bound).QueryCache ProbComp) :=
  ⟨fun input => randomOracle (queryEquiv bound enough input)⟩

/-- The cache bijection is respected one raw SHA query at a time. The same
uniform 32-byte answer is stored under its exact original byte label. -/
theorem random_step_projection (input : Input bound) (cache : (splitSpec bound).QueryCache) :
    Prod.map id (cacheProjection bound enough) <$> (renamedOracle bound enough input).run cache =
      (randomOracle input).run (cacheProjection bound enough cache) := by
  change Prod.map id (cacheProjection bound enough) <$>
    (randomOracle (queryEquiv bound enough input)).run cache = _
  rw [randomOracle.run_eq, randomOracle.run_eq]
  rw [show (cacheProjection bound enough cache) input =
    cache (queryEquiv bound enough input) from rfl]
  cases found : cache (queryEquiv bound enough input) with
  | some value => simp only [map_pure, Prod.map_apply, id_eq]
  | none =>
    simp only [map_bind, map_pure, Prod.map_apply, id_eq, cacheProjection_insert]

theorem compile_random_simulation {Result : Type} (client : OracleComp (byteSpec bound) Result) :
    simulateQ randomOracle (compile bound enough client) =
      simulateQ (renamedOracle bound enough) client := by
  apply QueryImpl.simulateQ_simulateQ_eq_of_apply
  intro input
  simp only [route, simulateQ_spec_query]
  rfl

/-- Exact lazy sampling correspondence, including nonempty initial caches.
No table-cardinality computation or restriction to a transaction family is used. -/
theorem random_run_projection {Result : Type} (client : OracleComp (byteSpec bound) Result)
    (cache : (splitSpec bound).QueryCache) :
    Prod.map id (cacheProjection bound enough) <$>
        (simulateQ randomOracle (compile bound enough client)).run cache =
      (simulateQ randomOracle client).run (cacheProjection bound enough cache) := by
  rw [compile_random_simulation]
  exact map_run_simulateQ_eq_of_query_map_eq (renamedOracle bound enough) randomOracle
    (cacheProjection bound enough) (random_step_projection bound enough) client cache

theorem random_return_eq {Result : Type} (client : OracleComp (byteSpec bound) Result) :
    (simulateQ randomOracle (compile bound enough client)).run' ∅ =
      (simulateQ randomOracle client).run' ∅ := by
  rw [compile_random_simulation]
  simpa only [cacheProjection_empty] using run'_simulateQ_eq_of_query_map_eq
    (renamedOracle bound enough) randomOracle (cacheProjection bound enough)
    (random_step_projection bound enough) client ∅

/-- Applying the return equality to the logged client retains the original
raw byte queries and responses as an exact result, including repeated queries. -/
theorem random_observations_eq {Result : Type} (client : OracleComp (byteSpec bound) Result) :
    (simulateQ randomOracle (compile bound enough client.withQueryLog)).run' ∅ =
      (simulateQ randomOracle client.withQueryLog).run' ∅ :=
  random_return_eq bound enough client.withQueryLog

theorem random_oracle_event_bound {Result : Type} (client : OracleComp (byteSpec bound) Result)
    (queries : Nat) (bounded : IsTotalQueryBound client queries) (event : Result → Prop) :
    Pr{let result ← (simulateQ randomOracle client).run' ∅}[event result] ≤
      Pr{let result ← ((simulateQ LazyDoubleHash.ideal (compile bound enough client)).run'
        (LazyDoubleHash.empty (Outside32 bound) Middle))}[event result] +
      ((queries * (queries - 1) : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞)) := by
  rw [← random_return_eq bound enough client]
  simpa only [middle_card, Nat.cast_pow, Nat.cast_ofNat] using
    LazyDoubleHashBounds.random_oracle_event_bound (compile bound enough client) queries
      (compile_budget bound enough client queries bounded) event

end RandomOracle

/-- Actual double hashing: the first response determines the second query's
32 bytes. The initial query may be any byte string within the chosen bound. -/
def digest {bound : Nat} (enough : 32 ≤ bound) (input : Input bound) :
    OracleComp (byteSpec bound) Middle := do
  let middle ← (byteSpec bound).query input
  (byteSpec bound).query (encoded enough middle)

theorem digest_eval {bound : Nat} (enough : 32 ≤ bound) (input : Input bound)
    (table : Input bound → Middle) :
    evalWithAnswerFn (QueryImpl.ofFn table) (digest enough input) =
      table (encoded enough (table input)) := by
  simp [digest]

theorem digest_log {bound : Nat} (enough : 32 ≤ bound) (input : Input bound)
    (table : Input bound → Middle) :
    tableQueryLog (digest enough input) table =
      [⟨input, table input⟩, ⟨encoded enough (table input), table (encoded enough (table input))⟩] := by
  simp only [digest, tableQueryLog_query_bind, tableQueryLog_query]

theorem digest_budget {bound : Nat} (enough : 32 ≤ bound) (input : Input bound) :
    IsTotalQueryBound (digest enough input) 2 := by simp [digest, IsTotalQueryBound]

/-- Every non-32-byte initial digest call is precisely one first-layer
access followed by the second-layer address returned by that same access. -/
theorem compile_digest_outside {bound : Nat} (enough : 32 ≤ bound) (input : Outside32 bound) :
    compile bound enough (digest enough input.val) =
      (do let middle ← (splitSpec bound).query (.inl input)
          (splitSpec bound).query (.inr middle)) := by
  simp only [compile, digest, simulateQ_bind, simulateQ_spec_query, route]
  rw [queryEquiv_outside bound enough input]
  congr 1
  funext middle
  rw [queryEquiv_encoded bound enough middle]

theorem digest_algorithms {bound : Nat} (enough : 32 ≤ bound) (input : Input bound)
    (algorithms : Transaction.OracleSoundness.Algorithms) :
    evalWithAnswerFn (QueryImpl.ofFn (fun query => algorithms.sha256 (bytes query)))
      (digest enough input) = algorithms.hash256 (bytes input) := by
  rw [digest_eval]
  rfl

theorem digest_concrete {bound : Nat} (enough : 32 ≤ bound) (input : Input bound) :
    evalWithAnswerFn (QueryImpl.ofFn (fun query => Hash.sha256 (bytes query)))
      (digest enough input) = Hash.hash256 (bytes input) := by
  rw [digest_eval]
  exact IteratedHash.concrete_double (bytes input)

/-- BIP143 supplies an actual outer byte string for every context and script.
Only the finite maximum input length is assumed; the context is not fixed. -/
def bip143Outer {bound : Nat} (hash : Hash256) (context : Context) (script : Bytes)
    (hashType : UInt8) (bounded : (preimage hash context script hashType).length ≤ bound) :
    Outside32 bound :=
  ⟨ofBytes (preimage hash context script hashType) bounded, by
    have minimum := IteratedHash.preimage_min_length hash context script hashType
    change (preimage hash context script hashType).length ≠ 32
    omega⟩

@[simp] theorem bip143Outer_bytes {bound : Nat} (hash : Hash256) (context : Context) (script : Bytes)
    (hashType : UInt8) (bounded : (preimage hash context script hashType).length ≤ bound) :
    bytes (bip143Outer hash context script hashType bounded).val =
      preimage hash context script hashType := rfl

theorem bip143_compile {bound : Nat} (enough : 32 ≤ bound) (hash : Hash256)
    (context : Context) (script : Bytes) (hashType : UInt8)
    (bounded : (preimage hash context script hashType).length ≤ bound) :
    compile bound enough (digest enough (ofBytes (preimage hash context script hashType) bounded)) =
      (do let middle ← (splitSpec bound).query (.inl (bip143Outer hash context script hashType bounded))
          (splitSpec bound).query (.inr middle)) :=
  compile_digest_outside enough (bip143Outer hash context script hashType bounded)

/-- A client may interleave arbitrary raw SHA accesses and composed digest
calls. Both use the same byte oracle, rather than independent algorithm tags. -/
abbrev mixedSpec (bound : Nat) : OracleSpec (Input bound ⊕ Input bound) :=
  OracleSpec.ofFn (fun _ => Middle)

def mixedRoute {bound : Nat} (enough : 32 ≤ bound) :
    QueryImpl (mixedSpec bound) (OracleComp (byteSpec bound)) :=
  ⟨fun query => match query with
    | .inl input => (byteSpec bound).query input
    | .inr input => digest enough input⟩

def mixedClient {bound : Nat} {Result : Type} (enough : 32 ≤ bound)
    (client : OracleComp (mixedSpec bound) Result) : OracleComp (byteSpec bound) Result :=
  simulateQ (mixedRoute enough) client

def mixedTable {bound : Nat} (enough : 32 ≤ bound) (table : Input bound → Middle) :
    Input bound ⊕ Input bound → Middle :=
  Sum.elim table (fun input => table (encoded enough (table input)))

theorem mixed_eval {bound : Nat} {Result : Type} (enough : 32 ≤ bound)
    (client : OracleComp (mixedSpec bound) Result) (table : Input bound → Middle) :
    evalWithAnswerFn (QueryImpl.ofFn table) (mixedClient enough client) =
      evalWithAnswerFn (QueryImpl.ofFn (mixedTable enough table)) client := by
  rw [mixedClient, evalWithAnswerFn_simulateQ]
  congr 1
  apply QueryImpl.ext
  intro query
  cases query with
  | inl input => simp [mixedRoute, mixedTable]
  | inr input => exact digest_eval enough input table

theorem mixed_observations {bound : Nat} {Result : Type} (enough : 32 ≤ bound)
    (client : OracleComp (mixedSpec bound) Result) (table : Input bound → Middle) :
    evalWithAnswerFn (QueryImpl.ofFn table) (mixedClient enough client.withQueryLog) =
      (evalWithAnswerFn (QueryImpl.ofFn (mixedTable enough table)) client,
        tableQueryLog client (mixedTable enough table)) := by
  rw [mixed_eval, evalWithAnswerFn_withQueryLog]
  rfl

/-- Each mixed operation costs at most two raw accesses. Raw SHA operations
actually cost one; the uniform upper bound also covers every digest call. -/
theorem mixed_budget {bound : Nat} {Result : Type} (enough : 32 ≤ bound)
    (client : OracleComp (mixedSpec bound) Result) (queries : Nat)
    (bounded : IsTotalQueryBound client queries) :
    IsTotalQueryBound (mixedClient enough client) (queries * 2) := by
  apply bounded.simulateQ_of_step_le
  intro query
  cases query with
  | inl input => simp [mixedRoute, IsTotalQueryBound]
  | inr input => exact digest_budget enough input

open scoped Classical in
theorem mixed_event_bound {bound : Nat} {Result : Type} (enough : 32 ≤ bound)
    (client : OracleComp (mixedSpec bound) Result) (queries : Nat)
    (bounded : IsTotalQueryBound client queries) (event : Result → Prop) :
    Pr{let result ← (simulateQ randomOracle (mixedClient enough client)).run' ∅}[event result] ≤
      Pr{let result ← ((simulateQ LazyDoubleHash.ideal
        (compile bound enough (mixedClient enough client))).run'
          (LazyDoubleHash.empty (Outside32 bound) Middle))}[event result] +
      (((queries * 2) * (queries * 2 - 1) : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞)) :=
  random_oracle_event_bound bound enough (mixedClient enough client) (queries * 2)
    (mixed_budget enough client queries bounded) event

section FlatReduction
open scoped Classical

/-- The actual-byte adversary is simulated using private uniform coins and
one independent flat oracle on every non-32-byte input. No raw inputs are
removed, and the simulator returns the entire original result and its cache. -/
noncomputable def flatProgram {bound : Nat} {Result : Type} (enough : 32 ≤ bound)
    (client : OracleComp (byteSpec bound) Result) :
    OracleComp (LazyDoubleHashFlat.externalSpec (Outside32 bound) Middle)
      (Result × LazyDoubleHash.Cache (Outside32 bound) Middle) :=
  LazyDoubleHashFlat.program (compile bound enough client)

theorem flatProgram_query_bound {bound : Nat} {Result : Type} (enough : 32 ≤ bound)
    (client : OracleComp (byteSpec bound) Result) (queries : Nat)
    (bounded : IsTotalQueryBound client queries) :
    IsQueryBoundP (flatProgram enough client) (fun query => query.isRight) queries :=
  LazyDoubleHashFlat.program_query_bound (compile bound enough client) queries
    (compile_budget bound enough client queries bounded)

/-- Full finite SHA-byte reduction with a proved numeric coupling loss.
The probability event is unchanged. Connecting an accepted transaction to a
flat curve-counting game still requires its same-execution context and probe
accounting; this theorem does not assume that implication. -/
theorem random_oracle_flat_bound {bound : Nat} {Result : Type} (enough : 32 ≤ bound)
    (client : OracleComp (byteSpec bound) Result) (queries : Nat)
    (bounded : IsTotalQueryBound client queries) (event : Result → Prop) :
    Pr{let result ← (simulateQ randomOracle client).run' ∅}[event result] ≤
      Pr{let table ← $ᵗ (Outside32 bound → Middle);
         let result ← simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn table)) (flatProgram enough client)}[
        event result.1] +
      ((queries * (queries - 1) : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞)) := by
  rw [← random_return_eq bound enough client]
  simpa only [flatProgram, middle_card, Nat.cast_pow, Nat.cast_ofNat] using
    LazyDoubleHashFlat.random_oracle_flat_bound (compile bound enough client) queries
      (compile_budget bound enough client queries bounded) event

theorem mixed_flat_bound {bound : Nat} {Result : Type} (enough : 32 ≤ bound)
    (client : OracleComp (mixedSpec bound) Result) (queries : Nat)
    (bounded : IsTotalQueryBound client queries) (event : Result → Prop) :
    Pr{let result ← (simulateQ randomOracle (mixedClient enough client)).run' ∅}[event result] ≤
      Pr{let table ← $ᵗ (Outside32 bound → Middle);
         let result ← simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn table))
           (flatProgram enough (mixedClient enough client))}[
        event result.1] +
      (((queries * 2) * (queries * 2 - 1) : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞)) :=
  random_oracle_flat_bound enough (mixedClient enough client) (queries * 2)
    (mixed_budget enough client queries bounded) event

end FlatReduction

end PQSBImprove.Security.ByteDoubleHash
