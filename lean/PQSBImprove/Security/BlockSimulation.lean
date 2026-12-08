/- Exact individual-coordinate simulation by a classical ideal block oracle.
Keys name abstract disjoint nine-coordinate blocks. The handler returns only
the requested word; the block oracle keeps all nine words consistent across
repeated coordinates and repeated blocks. Fixed alternative tables and prior
counting data remain independent of the sampled ALL table.

This module does not identify arbitrary BIP143 contexts with those block keys,
prove adaptive prior-disclosure security, or model component hashes using the
same SHA oracle. Cache transport covers coherent whole-block caches, including
the empty cache; partially disclosed blocks are not declared fresh. -/
module
public import PQSBImprove.Security.AdaptiveBlocks
public import VCVio.OracleComp.QueryTracking.CostModel.Simulation

@[expose] public section
namespace PQSBImprove.Security.BlockSimulation
open OracleComp OracleSpec Curve.DigestSampling AdaptiveBlocks
open scoped ENNReal

abbrev Coordinate (Key : Type) := Key × Fin 9
abbrev CoordinateAnswers (Key : Type) := Coordinate Key → Word
abbrev coordinateSpec (Key : Type) : OracleSpec (Coordinate Key) :=
  OracleSpec.ofFn (fun _ => Word)

/-- Currying is a bijection, so no coordinates are discarded or duplicated
when the individual-answer table is represented as a table of blocks. -/
def tableEquiv (Key : Type) : CoordinateAnswers Key ≃ Answers Key where
  toFun table key index := table (key, index)
  invFun table coordinate := table coordinate.1 coordinate.2
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem tableEquiv_apply {Key : Type} (table : CoordinateAnswers Key)
    (key : Key) (index : Fin 9) : tableEquiv Key table key index = table (key, index) := rfl

@[simp] theorem tableEquiv_symm_apply {Key : Type} (table : Answers Key)
    (coordinate : Coordinate Key) :
    (tableEquiv Key).symm table coordinate = table coordinate.1 coordinate.2 := rfl

/-- Each source query reads one block and returns just its requested entry.
The other eight words are internal to the handler, not client observations. -/
def route (Key : Type) : QueryImpl (coordinateSpec Key) (OracleComp (spec Key)) :=
  ⟨fun coordinate => do
    let words ← (spec Key).query coordinate.1
    pure (words coordinate.2)⟩

def translate {Key Result : Type} (client : OracleComp (coordinateSpec Key) Result) :
    OracleComp (spec Key) Result := simulateQ (route Key) client

theorem route_answer {Key : Type} (answers : Answers Key) (coordinate : Coordinate Key) :
    evalWithAnswerFn (QueryImpl.ofFn answers) (route Key coordinate) =
      (tableEquiv Key).symm answers coordinate := by
  simp [route, evalWithAnswerFn_liftM_query, QueryImpl.ofFn_apply]

/-- Every adaptive continuation receives exactly the same word under the
curried table. This is a pointwise result for arbitrary tables and clients. -/
theorem return_eq {Key Result : Type} (client : OracleComp (coordinateSpec Key) Result)
    (answers : Answers Key) :
    evalWithAnswerFn (QueryImpl.ofFn answers) (translate client) =
      evalWithAnswerFn (QueryImpl.ofFn ((tableEquiv Key).symm answers)) client := by
  rw [translate, evalWithAnswerFn_simulateQ]
  congr 1

/-- Inserting observation logging into the original client preserves its
exact individual-query transcript as well as its final return value. -/
theorem observations_eq {Key Result : Type}
    (client : OracleComp (coordinateSpec Key) Result) (answers : Answers Key) :
    evalWithAnswerFn (QueryImpl.ofFn answers) (translate client.withQueryLog) =
      (evalWithAnswerFn (QueryImpl.ofFn ((tableEquiv Key).symm answers)) client,
        tableQueryLog client ((tableEquiv Key).symm answers)) := by
  rw [return_eq, evalWithAnswerFn_withQueryLog]
  rfl

/-- Exactly one block access is made for each original coordinate access,
including repeats, in the order chosen by the actual adaptive execution. -/
theorem translated_log {Key Result : Type}
    (client : OracleComp (coordinateSpec Key) Result) (answers : Answers Key) :
    tableQueryLog (translate client) answers =
      (tableQueryLog client ((tableEquiv Key).symm answers)).map
        (fun query => ⟨query.1.1, answers query.1.1⟩) := by
  rw [translate, tableQueryLog_simulateQ]
  simp only [route_answer]
  simp only [route, tableQueryLog, runLog_bind, runLog_query, runLog_pure,
    List.append_nil, QueryImpl.ofFn_apply]
  exact List.map_eq_flatMap.symm

theorem translated_query_bound {Key Result : Type}
    (client : OracleComp (coordinateSpec Key) Result) (queries : Nat)
    (bounded : IsTotalQueryBound client queries) :
    IsTotalQueryBound (translate client) queries := by
  apply bounded.simulateQ_of_step
  intro coordinate
  simp [route, IsTotalQueryBound]

/-- Weighted query charges transfer with the original coordinate charged at
its block's rate. Repeated queries are still charged, as in the VCV theorem. -/
theorem translated_cost_bound {Key Result : Type}
    (client : OracleComp (coordinateSpec Key) Result) (cost : Key → ℝ≥0∞)
    (budget : ℝ≥0∞)
    (bounded : WorstCaseCostBound client ⟨fun coordinate => cost coordinate.1⟩ budget) :
    WorstCaseCostBound (translate client) ⟨cost⟩ budget := by
  apply bounded.simulateQ (route Key)
  intro coordinate
  change WorstCaseCostBound
    ((fun words : Block => words coordinate.2) <$>
      (liftM ((spec Key).query coordinate.1) : OracleComp (spec Key) Block)) ⟨cost⟩
        (cost coordinate.1)
  rw [worstCaseCostBound_map_iff]
  exact worstCaseCostBound_query coordinate.1 ⟨cost⟩

/-- Transport only a coherent whole-block cache: either all nine coordinates
are already fixed or none are. No arbitrary partial cache is silently completed. -/
def coordinateCache {Key : Type} (cache : (spec Key).QueryCache) :
    (coordinateSpec Key).QueryCache :=
  ⟨fun coordinate => (cache coordinate.1).map (fun words => words coordinate.2)⟩

theorem complete_coordinate_cache {Key : Type} (cache : (spec Key).QueryCache)
    (answers : Answers Key) :
    completeTable (coordinateCache cache) ((tableEquiv Key).symm answers) =
      (tableEquiv Key).symm (completeTable cache answers) := by
  funext coordinate
  cases value : cache coordinate.1 <;>
    simp [completeTable, coordinateCache, tableEquiv, value]

theorem cached_return_eq {Key Result : Type}
    (client : OracleComp (coordinateSpec Key) Result) (cache : (spec Key).QueryCache)
    (answers : Answers Key) :
    evalWithAnswerFn (QueryImpl.ofFn (completeTable cache answers)) (translate client) =
      evalWithAnswerFn (QueryImpl.ofFn
        (completeTable (coordinateCache cache) ((tableEquiv Key).symm answers))) client := by
  rw [complete_coordinate_cache, return_eq]

section Uniform
variable {Key Result : Type} [Fintype Key] [DecidableEq Key]

omit [DecidableEq Key] in
/-- Exact equality of uniform table distributions under currying. -/
theorem uniform_tables :
    (tableEquiv Key) <$> ($ᵗ (CoordinateAnswers Key)) =ᵈ ($ᵗ (Answers Key)) :=
  SampleableType.map_uniformSample_evalDistEq_of_bijective (tableEquiv Key).bijective

omit [DecidableEq Key] in
theorem uniform_table_event (accepted : Answers Key → Prop) :
    Pr{let table ← $ᵗ (CoordinateAnswers Key)}[accepted (tableEquiv Key table)] =
      Pr{let answers ← $ᵗ (Answers Key)}[accepted answers] :=
  SampleableType.prEvent_uniformSample_equiv (tableEquiv Key) accepted

omit [DecidableEq Key] in
/-- All return events, and hence the entire return distribution, agree.
The theorem also applies to `client.withQueryLog`, retaining observations. -/
theorem uniform_return_event (client : OracleComp (coordinateSpec Key) Result)
    (cache : (spec Key).QueryCache) (accepted : Result → Prop) :
    Pr{let table ← $ᵗ (CoordinateAnswers Key)}[
      accepted (evalWithAnswerFn (QueryImpl.ofFn
        (completeTable (coordinateCache cache) table)) client)] =
      Pr{let answers ← $ᵗ (Answers Key)}[
        accepted (evalWithAnswerFn (QueryImpl.ofFn (completeTable cache answers))
          (translate client))] := by
  have same := uniform_table_event (Key := Key)
    (fun answers => accepted (evalWithAnswerFn
      (QueryImpl.ofFn (completeTable cache answers)) (translate client)))
  simpa only [cached_return_eq, Equiv.symm_apply_apply] using same

/-- The actual lazy cached random-oracle executions have identical return
distributions. Both sides use the same coherent initial information. -/
theorem random_oracle_return (client : OracleComp (coordinateSpec Key) Result)
    (cache : (spec Key).QueryCache) :
    (simulateQ randomOracle client).run' (coordinateCache cache) =ᵈ
      (simulateQ randomOracle (translate client)).run' cache := by
  apply evalDistEq_of_forall_prEvent_eq_output
  intro result
  let : MeasurableSpace Result := ⊤
  rw [(EvalDistEq.of_evalDist_eq
      (evalDist_simulateQ_randomOracle_run'_eq_completeTable client
        (coordinateCache cache))).prEvent_eq (· = result)]
  rw [(EvalDistEq.of_evalDist_eq
      (evalDist_simulateQ_randomOracle_run'_eq_completeTable (translate client)
        cache)).prEvent_eq (· = result)]
  simpa only [prEvent_norm] using uniform_return_event client cache (· = result)

/-- The observed coordinate query/answer transcript and return value also
have identical distributions in the actual cached executions. -/
theorem random_oracle_observations (client : OracleComp (coordinateSpec Key) Result)
    (cache : (spec Key).QueryCache) :
    (simulateQ randomOracle client.withQueryLog).run' (coordinateCache cache) =ᵈ
      (simulateQ randomOracle (translate client.withQueryLog)).run' cache :=
  random_oracle_return client.withQueryLog cache

variable {n : Nat}

/-- A successful whole-block predicate reached by an individual query. The
success predicate may read the eight coordinates not yet seen by the client,
but a block present in the initial whole-block cache is excluded explicitly. -/
def FreshBlockHit (parameters : Key → Parameters n) (alternatives : Alternatives Key)
    (client : OracleComp (coordinateSpec Key) Result) (cache : (spec Key).QueryCache)
    (table : CoordinateAnswers Key) : Prop :=
  ∃ query ∈ tableQueryLog client (completeTable (coordinateCache cache) table),
    cache query.1.1 = none ∧ Hit parameters alternatives query.1.1
      (tableEquiv Key (completeTable (coordinateCache cache) table))

omit [Fintype Key] [DecidableEq Key] in
theorem freshBlockHit_iff (parameters : Key → Parameters n)
    (alternatives : Alternatives Key) (client : OracleComp (coordinateSpec Key) Result)
    (cache : (spec Key).QueryCache) (answers : Answers Key) :
    FreshBlockHit parameters alternatives client cache ((tableEquiv Key).symm answers) ↔
      freshBadQuery (translate client) cache answers (Hit parameters alternatives) := by
  simp only [FreshBlockHit, complete_coordinate_cache, Equiv.apply_symm_apply,
    freshBadQuery, translated_log, List.mem_map]
  constructor
  · rintro ⟨query, member, fresh, hit⟩
    exact ⟨⟨query.1.1, completeTable cache answers query.1.1⟩,
      ⟨query, member, rfl⟩, fresh, hit⟩
  · rintro ⟨_, ⟨query, member, rfl⟩, fresh, hit⟩
    exact ⟨query, member, fresh, hit⟩

/-- The actual individual-query client inherits the derived weighted fresh
block bound, with no assumption of the target probability inequality. -/
theorem fresh_blocks_weighted (parameters : Key → Parameters n)
    (alternatives : Alternatives Key) (client : OracleComp (coordinateSpec Key) Result)
    (cache : (spec Key).QueryCache) (budget : ℝ≥0∞)
    (bounded : WorstCaseCostBound client
      ⟨fun coordinate => charge (parameters coordinate.1)⟩ budget) :
    Pr{let table ← $ᵗ (CoordinateAnswers Key)}[
      FreshBlockHit parameters alternatives client cache table] ≤ budget := by
  have transport := uniform_table_event (Key := Key)
    (fun answers => freshBadQuery (translate client) cache answers (Hit parameters alternatives))
  simp only [← freshBlockHit_iff, Equiv.symm_apply_apply] at transport
  rw [transport]
  simpa only [freshBlockHit_iff] using
    AdaptiveBlocks.fresh_blocks_weighted parameters alternatives (translate client) budget
      (translated_cost_bound client (fun key => charge (parameters key)) budget bounded) cache

theorem fresh_blocks_query_bound (parameters : Parameters n)
    (alternatives : Alternatives Key) (client : OracleComp (coordinateSpec Key) Result)
    (cache : (spec Key).QueryCache) (queries : Nat)
    (bounded : IsTotalQueryBound client queries) :
    Pr{let table ← $ᵗ (CoordinateAnswers Key)}[
      FreshBlockHit (fun _ => parameters) alternatives client cache table] ≤
        queries * charge parameters := by
  have transport := uniform_table_event (Key := Key)
    (fun answers => freshBadQuery (translate client) cache answers
      (Hit (fun _ => parameters) alternatives))
  simp only [← freshBlockHit_iff, Equiv.symm_apply_apply] at transport
  rw [transport]
  simpa only [freshBlockHit_iff] using
    AdaptiveBlocks.fresh_blocks_query_bound parameters alternatives (translate client)
      queries (translated_query_bound client queries bounded) cache

end Uniform
end PQSBImprove.Security.BlockSimulation
