/- A universal finite canonical-block partition of the flat byte domain.
The script and commitment pool are fixed, but no transaction family or
component hash function is fixed. Every remaining byte input is retained.
The exact routing and sampler laws do not identify actual alternative-mode
messages with functions of the outside table: that dependency is separate. -/
import PQSBImprove.Sighash.CanonicalFields
import PQSBImprove.Security.ByteDoubleHash
import PQSBImprove.Security.OrderedTable

namespace PQSBImprove.Security.CanonicalBlocks
open Selection Segwit Sighash CanonicalFields TypedHashChain ByteDoubleHash
open OracleComp OracleSpec Curve.DigestSampling AdaptiveBlocks
open scoped ENNReal

noncomputable instance fieldsFintype : Fintype Fields := Fintype.ofFinite Fields

variable (bound : Nat) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
  (enough : blockBound pool first pub ≤ bound)

/-- The canonical input is an actual byte value, not an abstract digest cell.
Its length excludes the 32-byte inner SHA domain. -/
def input (coordinate : Fields × Fin 9) : Outside32 bound :=
  ⟨ofBytes (block pool first pub coordinate.1 coordinate.2)
    ((block_bounded pool first pub coordinate.1 coordinate.2).trans enough), by
      simp only [bytes_ofBytes]
      have length := block_min_length pool first pub coordinate.1 coordinate.2
      omega⟩

@[simp] theorem input_bytes (coordinate : Fields × Fin 9) :
    bytes (input bound pool first pub enough coordinate).val =
      block pool first pub coordinate.1 coordinate.2 := rfl

theorem input_injective : Function.Injective (input bound pool first pub enough) := by
  intro left right same
  exact coordinate_injective pool first pub
    (congrArg (fun value : Outside32 bound => bytes value.val) same)

abbrev Other := OrderedTable.Outside (input bound pool first pub enough)

/-- Every flat-byte input is either one unique canonical coordinate or an
unchanged outside byte input. No noncanonical cell is discarded. -/
noncomputable def labels : (Fields × Fin 9) ⊕ Other bound pool first pub enough ≃ Outside32 bound :=
  OrderedTable.labels (input bound pool first pub enough) (input_injective bound pool first pub enough)

@[simp] theorem labels_canonical (coordinate : Fields × Fin 9) :
    labels bound pool first pub enough (.inl coordinate) =
      input bound pool first pub enough coordinate := rfl

@[simp] theorem labels_other (other : Other bound pool first pub enough) :
    labels bound pool first pub enough (.inr other) = other.val := rfl

noncomputable def splitTable {Value : Type} :
    (Outside32 bound → Value) ≃
      (Other bound pool first pub enough → Value) × (Fields → Fin 9 → Value) :=
  (OrderedTable.splitTable (input bound pool first pub enough)
    (input_injective bound pool first pub enough)).trans
      ((Equiv.prodCongr (Equiv.curry Fields (Fin 9) Value) (Equiv.refl _)).trans
        (Equiv.prodComm _ _))

@[simp] theorem split_inside {Value : Type} (table : Outside32 bound → Value)
    (fields : Fields) (gate : Fin 9) :
    (splitTable bound pool first pub enough table).2 fields gate =
      table (input bound pool first pub enough (fields, gate)) := rfl

@[simp] theorem split_other {Value : Type} (table : Outside32 bound → Value)
    (other : Other bound pool first pub enough) :
    (splitTable bound pool first pub enough table).1 other = table other.val := rfl

/-- Every actual canonical query uses its own extracted ALL fields. This
remains pointwise true if the hash or context was selected adaptively. -/
theorem input_ofContext (hash : Hash256) (context : Context) (gate : Fin 9) :
    bytes (input bound pool first pub enough (ofContext hash context, gate)).val =
      canonicalGatePreimages hash context pool first pub gate := rfl

/-- Non-ALL preimages are outside the entire canonical domain, not merely
outside one fixed family's image. Their construction may still depend on
canonical answers; this is byte separation only. -/
def otherInput (hash : Hash256) (context : Context) (script : Bytes) (hashType : UInt8)
    (notAll : hashType ≠ 1) (bounded : (preimage hash context script hashType).length ≤ bound) :
    Other bound pool first pub enough :=
  ⟨bip143Outer hash context script hashType bounded, by
    rintro ⟨coordinate, same⟩
    apply block_ne_actual_other pool first pub coordinate.1 coordinate.2 hash context script notAll
    exact congrArg (fun value : Outside32 bound => bytes value.val) same⟩

@[simp] theorem otherInput_bytes (hash : Hash256) (context : Context) (script : Bytes)
    (hashType : UInt8) (notAll : hashType ≠ 1)
    (bounded : (preimage hash context script hashType).length ≤ bound) :
    bytes (otherInput bound pool first pub enough hash context script hashType notAll bounded).val.val =
      preimage hash context script hashType := rfl

abbrev fullSpec : OracleSpec (Outside32 bound) := OracleSpec.ofFn (fun _ => Word)

/-- The outside table is exposed before the independent canonical table is
drawn. Routing performs one canonical block access or one pure outside read. -/
noncomputable def route (outside : Other bound pool first pub enough → Word) :
    QueryImpl (fullSpec bound) (OracleComp (spec Fields)) :=
  ⟨fun query => match (labels bound pool first pub enough).symm query with
    | .inl coordinate => do
        let words ← (spec Fields).query coordinate.1
        pure (words coordinate.2)
    | .inr other => pure (outside other)⟩

noncomputable def translate {Result : Type}
    (outside : Other bound pool first pub enough → Word)
    (client : OracleComp (fullSpec bound) Result) : OracleComp (spec Fields) Result :=
  simulateQ (route bound pool first pub enough outside) client

theorem route_answer (outside : Other bound pool first pub enough → Word)
    (answers : Answers Fields) (query : Outside32 bound) :
    evalWithAnswerFn (QueryImpl.ofFn answers) (route bound pool first pub enough outside query) =
      (splitTable bound pool first pub enough).symm (outside, answers) query := by
  change _ = Sum.elim (Function.uncurry answers) outside
    ((labels bound pool first pub enough).symm query)
  cases branch : (labels bound pool first pub enough).symm query <;>
    simp [route, branch, Function.uncurry]

/-- Exact return behavior for every adaptive client and every full table. -/
theorem return_eq {Result : Type} (outside : Other bound pool first pub enough → Word)
    (answers : Answers Fields) (client : OracleComp (fullSpec bound) Result) :
    evalWithAnswerFn (QueryImpl.ofFn answers) (translate bound pool first pub enough outside client) =
      evalWithAnswerFn (QueryImpl.ofFn ((splitTable bound pool first pub enough).symm
        (outside, answers))) client := by
  rw [translate, evalWithAnswerFn_simulateQ]
  congr 1
  apply QueryImpl.ext
  exact route_answer bound pool first pub enough outside answers

/-- Logging stays in the original byte client, preserving every raw flat
query/answer and its order, including repeats and outside queries. -/
theorem observations_eq {Result : Type} (outside : Other bound pool first pub enough → Word)
    (answers : Answers Fields) (client : OracleComp (fullSpec bound) Result) :
    evalWithAnswerFn (QueryImpl.ofFn answers)
      (translate bound pool first pub enough outside client.withQueryLog) =
      (evalWithAnswerFn (QueryImpl.ofFn ((splitTable bound pool first pub enough).symm
        (outside, answers))) client,
       tableQueryLog client ((splitTable bound pool first pub enough).symm (outside, answers))) := by
  rw [return_eq, evalWithAnswerFn_withQueryLog]
  rfl

theorem translated_query_bound {Result : Type}
    (outside : Other bound pool first pub enough → Word)
    (client : OracleComp (fullSpec bound) Result) (queries : Nat)
    (bounded : IsTotalQueryBound client queries) :
    IsTotalQueryBound (translate bound pool first pub enough outside client) queries := by
  apply bounded.simulateQ_of_step
  intro query
  cases branch : (labels bound pool first pub enough).symm query <;>
    simp [route, branch, IsTotalQueryBound]

/-- The same router retains private uniform queries, which are not charged
to the canonical-oracle budget. -/
noncomputable def externalRoute (outside : Other bound pool first pub enough → Word) :
    QueryImpl (unifSpec + fullSpec bound) (OracleComp (unifSpec + spec Fields)) :=
  ⟨fun query => match query with
    | .inl coin => (unifSpec + spec Fields).query (.inl coin)
    | .inr input => match (labels bound pool first pub enough).symm input with
      | .inl coordinate => do
          let words ← (unifSpec + spec Fields).query (.inr coordinate.1)
          pure (words coordinate.2)
      | .inr other => pure (outside other)⟩

noncomputable def externalTranslate {Result : Type}
    (outside : Other bound pool first pub enough → Word)
    (client : OracleComp (unifSpec + fullSpec bound) Result) :
    OracleComp (unifSpec + spec Fields) Result :=
  simulateQ (externalRoute bound pool first pub enough outside) client

theorem external_answer (outside : Other bound pool first pub enough → Word)
    (answers : Answers Fields) (query : (unifSpec + fullSpec bound).Domain) :
    simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn answers))
      (externalRoute bound pool first pub enough outside query) =
      unifFwdAnswerImpl (QueryImpl.ofFn ((splitTable bound pool first pub enough).symm
        (outside, answers))) query := by
  cases query with
  | inl coin => rfl
  | inr input =>
    change _ = pure (Sum.elim (Function.uncurry answers) outside
      ((labels bound pool first pub enough).symm input))
    cases branch : (labels bound pool first pub enough).symm input <;>
      simp [externalRoute, branch, Function.uncurry, unifFwdAnswerImpl]
    rfl

theorem external_run {Result : Type} (outside : Other bound pool first pub enough → Word)
    (answers : Answers Fields) (client : OracleComp (unifSpec + fullSpec bound) Result) :
    simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn answers))
      (externalTranslate bound pool first pub enough outside client) =
      simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn
        ((splitTable bound pool first pub enough).symm (outside, answers)))) client :=
  QueryImpl.simulateQ_simulateQ_eq_of_apply
    (external_answer bound pool first pub enough outside answers) client

/-- Private draws are preserved exactly while each original flat-oracle
access induces at most one canonical block query. -/
theorem external_query_bound {Result : Type}
    (outside : Other bound pool first pub enough → Word)
    (client : OracleComp (unifSpec + fullSpec bound) Result) (queries : Nat)
    (bounded : IsQueryBoundP client (fun query => query.isRight) queries) :
    IsQueryBoundP (externalTranslate bound pool first pub enough outside client)
      (fun query => query.isRight) queries := by
  have transported := bounded.simulateQ_of_step_le
    (impl := externalRoute bound pool first pub enough outside)
    (q := fun query => query.isRight) (cost := 1) ?_ ?_
  · simpa only [externalTranslate, Nat.mul_one] using transported
  · intro query counted
    cases query with
    | inl coin => cases counted
    | inr input =>
      cases branch : (labels bound pool first pub enough).symm input <;>
        simp [externalRoute, branch, IsQueryBoundP]
  · intro query free
    cases query with
    | inl coin => simp [externalRoute, IsQueryBoundP]
    | inr input => exact False.elim (free rfl)

/-- Exact 32-byte/unsigned-word correspondence, with no reduction modulo
the curve order and no distributional approximation. -/
noncomputable def responseEquiv : Middle ≃ Word :=
  Equiv.ofBijective DoubleHashCandidates.word DoubleHashCandidates.word_bijective

noncomputable def wordTable : (Outside32 bound → Middle) ≃ (Outside32 bound → Word) :=
  Equiv.arrowCongr (Equiv.refl _) responseEquiv

@[simp] theorem wordTable_apply (table : Outside32 bound → Middle) (query : Outside32 bound) :
    wordTable bound table query = DoubleHashCandidates.word (table query) := rfl

/-- Convert only the flat response representation. Private coins and all
original Middle-valued outputs or logs are retained by the source client. -/
noncomputable def wordRoute :
    QueryImpl (LazyDoubleHashFlat.externalSpec (Outside32 bound) Middle)
      (OracleComp (unifSpec + fullSpec bound)) :=
  ⟨fun query => match query with
    | .inl coin => (unifSpec + fullSpec bound).query (.inl coin)
    | .inr input => do
        let value ← (unifSpec + fullSpec bound).query (.inr input)
        pure (responseEquiv.symm value)⟩

noncomputable def wordClient {Result : Type}
    (client : OracleComp (LazyDoubleHashFlat.externalSpec (Outside32 bound) Middle) Result) :
    OracleComp (unifSpec + fullSpec bound) Result := simulateQ (wordRoute bound) client

theorem word_answer (table : Outside32 bound → Word)
    (query : (LazyDoubleHashFlat.externalSpec (Outside32 bound) Middle).Domain) :
    simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn table)) (wordRoute bound query) =
      unifFwdAnswerImpl (QueryImpl.ofFn ((wordTable bound).symm table)) query := by
  cases query with
  | inl coin => rfl
  | inr input =>
    simp [wordRoute, unifFwdAnswerImpl]
    rfl

theorem word_run {Result : Type} (table : Outside32 bound → Word)
    (client : OracleComp (LazyDoubleHashFlat.externalSpec (Outside32 bound) Middle) Result) :
    simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn table)) (wordClient bound client) =
      simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn ((wordTable bound).symm table))) client :=
  QueryImpl.simulateQ_simulateQ_eq_of_apply (word_answer bound table) client

theorem word_query_bound {Result : Type}
    (client : OracleComp (LazyDoubleHashFlat.externalSpec (Outside32 bound) Middle) Result)
    (queries : Nat) (bounded : IsQueryBoundP client (fun query => query.isRight) queries) :
    IsQueryBoundP (wordClient bound client) (fun query => query.isRight) queries := by
  have transported := bounded.simulateQ_of_step_le (impl := wordRoute bound)
    (q := fun query => query.isRight) (cost := 1) ?_ ?_
  · simpa only [wordClient, Nat.mul_one] using transported
  · intro query counted
    cases query with
    | inl coin => cases counted
    | inr input => simp [wordRoute, IsQueryBoundP]
  · intro query free
    cases query with
    | inl coin => simp [wordRoute, IsQueryBoundP]
    | inr input => exact False.elim (free rfl)

/-- Direct adapter for the existing independent-flat simulator. -/
noncomputable def middleTranslate {Result : Type}
    (outside : Other bound pool first pub enough → Word)
    (client : OracleComp (LazyDoubleHashFlat.externalSpec (Outside32 bound) Middle) Result) :
    OracleComp (unifSpec + spec Fields) Result :=
  externalTranslate bound pool first pub enough outside (wordClient bound client)

theorem middle_query_bound {Result : Type}
    (outside : Other bound pool first pub enough → Word)
    (client : OracleComp (LazyDoubleHashFlat.externalSpec (Outside32 bound) Middle) Result)
    (queries : Nat) (bounded : IsQueryBoundP client (fun query => query.isRight) queries) :
    IsQueryBoundP (middleTranslate bound pool first pub enough outside client)
      (fun query => query.isRight) queries :=
  external_query_bound bound pool first pub enough outside (wordClient bound client) queries
    (word_query_bound bound client queries bounded)

section Uniform

theorem full_table_law {Value : Type} [SampleableType Value] :
    splitTable bound pool first pub enough <$> ($ᵗ (Outside32 bound → Value)) =ᵈ
      (do let outside ← $ᵗ (Other bound pool first pub enough → Value)
          let answers ← $ᵗ (Fields → Fin 9 → Value)
          pure (outside, answers)) := by
  classical
  exact (SampleableType.map_uniformSample_evalDistEq_of_bijective
    (splitTable bound pool first pub enough).bijective).trans
      (SampleableType.evalDistEq_uniformSample_pair_of_bijective
        (f := fun outside answers => (outside, answers)) Function.bijective_id).symm

/-- The fixed universal partition gives an exact independent product law.
Unlike a transaction-family partition, it has no component-hash parameter. -/
theorem full_table_factorization {Value : Type} [SampleableType Value]
    (event : (Other bound pool first pub enough → Value) × (Fields → Fin 9 → Value) → Prop) :
    Pr{let table ← $ᵗ (Outside32 bound → Value)}[
      event (splitTable bound pool first pub enough table)] =
      Pr{let outside ← $ᵗ (Other bound pool first pub enough → Value);
         let answers ← $ᵗ (Fields → Fin 9 → Value)}[event (outside, answers)] := by
  classical
  rw [SampleableType.prEvent_uniformSample_equiv (splitTable bound pool first pub enough) event]
  exact (SampleableType.prEvent_uniformSample_pair_of_bijective
    (g := fun outside answers => (outside, answers))
    (show Function.Bijective (fun pair : (Other bound pool first pub enough → Value) ×
      (Fields → Fin 9 → Value) => pair) from Function.bijective_id) event).symm

theorem uniform_return_event {Result : Type} (client : OracleComp (fullSpec bound) Result)
    (event : Result → Prop) :
    Pr{let table ← $ᵗ (Outside32 bound → Word)}[
      event (evalWithAnswerFn (QueryImpl.ofFn table) client)] =
      Pr{let outside ← $ᵗ (Other bound pool first pub enough → Word);
         let answers ← $ᵗ (Answers Fields)}[
          event (evalWithAnswerFn (QueryImpl.ofFn answers)
            (translate bound pool first pub enough outside client))] := by
  have factor := full_table_factorization bound pool first pub enough
    (fun pair => event (evalWithAnswerFn (QueryImpl.ofFn pair.2)
      (translate bound pool first pub enough pair.1 client)))
  simpa only [return_eq, Prod.mk.eta, Equiv.symm_apply_apply] using factor

/-- Full distributional equality also retains arbitrary private randomness
and any result or source log stored in the client's output. -/
theorem external_uniform_run {Result : Type}
    (client : OracleComp (unifSpec + fullSpec bound) Result) :
    (do let table ← $ᵗ (Outside32 bound → Word)
        simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn table)) client) =ᵈ
      (do let outside ← $ᵗ (Other bound pool first pub enough → Word)
          let answers ← $ᵗ (Answers Fields)
          simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn answers))
            (externalTranslate bound pool first pub enough outside client)) := by
  have law := (full_table_law (Value := Word) bound pool first pub enough).bind_left
    (fun pair => simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn pair.2))
      (externalTranslate bound pool first pub enough pair.1 client))
  simpa only [bind_map_left, Function.comp_def, external_run, Prod.mk.eta,
    Equiv.symm_apply_apply, bind_assoc, pure_bind] using law

theorem word_table_law :
    wordTable bound <$> ($ᵗ (Outside32 bound → Middle)) =ᵈ ($ᵗ (Outside32 bound → Word)) :=
  SampleableType.map_uniformSample_evalDistEq_of_bijective (wordTable bound).bijective

/-- The independent flat Middle table from the actual raw-hash simulator
has exactly this outside-first/universal-block execution law. This covers
the entire simulator result and source receipts, including private draws. -/
theorem middle_uniform_run {Result : Type}
    (client : OracleComp (LazyDoubleHashFlat.externalSpec (Outside32 bound) Middle) Result) :
    (do let table ← $ᵗ (Outside32 bound → Middle)
        simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn table)) client) =ᵈ
      (do let outside ← $ᵗ (Other bound pool first pub enough → Word)
          let answers ← $ᵗ (Answers Fields)
          simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn answers))
            (middleTranslate bound pool first pub enough outside client)) := by
  have transport := (word_table_law bound).bind_left
    (fun table => simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn table)) (wordClient bound client))
  have converted :
      (do let table ← $ᵗ (Outside32 bound → Middle)
          simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn table)) client) =ᵈ
        (do let table ← $ᵗ (Outside32 bound → Word)
            simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn table)) (wordClient bound client)) := by
    simpa only [bind_map_left, Function.comp_def, word_run, Equiv.symm_apply_apply] using transport
  exact converted.trans (external_uniform_run bound pool first pub enough (wordClient bound client))

end Uniform
end PQSBImprove.Security.CanonicalBlocks
