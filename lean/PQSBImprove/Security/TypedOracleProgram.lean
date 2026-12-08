/- Compile the pinned homogeneous HashChain oracle programs into the actual
two-output typed oracle interface. Every source query becomes one typed query
and receives its exact bounded-byte embedding. This is a deterministic program
and log correspondence, not a claim that embedded tables are homogeneous-uniform. -/
import PQSBImprove.Security.HeterogeneousBounds

namespace PQSBImprove.Security.TypedOracleProgram
open OracleComp OracleSpec Introspection.Malleable
open TypedHashChain
open scoped ENNReal

abbrev SourceSpec := UpstreamInput →ₒ Item
abbrev Answers := HeterogeneousBounds.Answers

/-- The single intermediate level has one index, so its index is retained
uniquely when converting between the two query types. -/
def queryEquiv : UpstreamInput ≃ Input where
  toFun
    | .inl item => .inl item
    | .inr (_, item) => .inr item
  invFun
    | .inl item => .inl item
    | .inr item => .inr (0, item)
  left_inv query := by
    cases query with
    | inl item => rfl
    | inr pair =>
      rcases pair with ⟨level, item⟩
      have unique : level = 0 := Subsingleton.elim _ _
      subst level
      rfl
  right_inv query := by cases query <;> rfl

def typedOfSource (query : UpstreamInput) : Input := queryEquiv query
def sourceOfTyped (query : Input) : UpstreamInput := queryEquiv.symm query

@[simp] theorem typedOfSource_sourceOfTyped (query : Input) :
    typedOfSource (sourceOfTyped query) = query := queryEquiv.apply_symm_apply query
@[simp] theorem sourceOfTyped_typedOfSource (query : UpstreamInput) :
    sourceOfTyped (typedOfSource query) = query := queryEquiv.symm_apply_apply query
@[simp] theorem typedOfSource_inl (item : Item) : typedOfSource (.inl item) = .inl item := rfl
@[simp] theorem typedOfSource_inr (level : Fin 1) (item : Item) :
    typedOfSource (.inr (level, item)) = .inr item := rfl
@[simp] theorem sourceOfTyped_inl (item : Item) : sourceOfTyped (.inl item) = .inl item := rfl
@[simp] theorem sourceOfTyped_inr (item : Item) : sourceOfTyped (.inr item) = .inr (0, item) := rfl

def embedAnswer : (query : Input) → spec query → Item
  | .inl _, value => embedMiddle value
  | .inr _, value => embedTerminal value

theorem embedAnswer_injective (query : Input) : Function.Injective (embedAnswer query) := by
  cases query with
  | inl item => exact embedMiddle_injective
  | inr item => exact embedTerminal_injective

def liftAnswers (answers : Answers) : UpstreamTable :=
  fun query => embedAnswer (typedOfSource query) (answers (typedOfSource query))

@[simp] theorem liftAnswers_typed (answers : Answers) (query : Input) :
    liftAnswers answers (sourceOfTyped query) = embedAnswer query (answers query) := by
  cases query <;> rfl

@[simp] theorem liftAnswers_answer (tables : Tables) : liftAnswers (answer tables) = liftTable tables := by
  funext query
  cases query <;> rfl

/-- Exact equivalence of two independent table components with the dependent
answer-table representation. No answer width is identified with another. -/
def tablesEquivAnswers : Tables ≃ Answers where
  toFun := answer
  invFun answers := (fun item => answers (.inl item), fun item => answers (.inr item))
  left_inv tables := rfl
  right_inv answers := by funext query; cases query <;> rfl

/-- Transport is proved with abstract explicit samplers, avoiding any need
to reduce the cardinality of the concrete finite table space. -/
theorem mapped_selected {A B : Type} (left : SampleableType A) (right : SampleableType B)
    (equiv : A ≃ B) : equiv <$> left.selectElem =ᵈ right.selectElem := by
  let := left
  let := right
  simpa only [uniformSample] using
    SampleableType.map_uniformSample_evalDistEq_of_bijective equiv.bijective

/-- The selected dependent sampler is explicit: different uniform sampler
implementations have equal laws but need not be definitionally equal. -/
theorem answer_uniform :
    (answer <$> idealTables) =ᵈ HeterogeneousBounds.answerSampler.selectElem :=
  mapped_selected tableSampler HeterogeneousBounds.answerSampler tablesEquivAnswers

theorem answer_uniform_event (event : Answers → Prop) :
    Pr{let tables ← idealTables}[event (answer tables)] =
      Pr{let answers ← HeterogeneousBounds.answerSampler.selectElem}[event answers] := by
  simpa only [prEvent_map] using answer_uniform.prEvent_eq event

/-- One typed query, followed by the deterministic source answer embedding. -/
def handler : QueryImpl SourceSpec (OracleComp spec) :=
  ⟨fun query => do
    let value ← spec.query (typedOfSource query)
    pure (embedAnswer (typedOfSource query) value)⟩

def compile {α : Type} (program : OracleComp SourceSpec α) : OracleComp spec α :=
  simulateQ handler program

@[simp] theorem handler_eval (answers : Answers) (query : UpstreamInput) :
    evalWithAnswerFn (QueryImpl.ofFn answers) (handler query) = liftAnswers answers query := by
  simp [handler, liftAnswers]

@[simp] theorem handler_log (answers : Answers) (query : UpstreamInput) :
    tableQueryLog (handler query) answers = [⟨typedOfSource query, answers (typedOfSource query)⟩] := by
  simp only [handler, tableQueryLog_query_bind, tableQueryLog_pure]

theorem compile_eval {α : Type} (program : OracleComp SourceSpec α) (answers : Answers) :
    evalWithAnswerFn (QueryImpl.ofFn answers) (compile program) =
      evalWithAnswerFn (QueryImpl.ofFn (liftAnswers answers)) program := by
  rw [compile, evalWithAnswerFn_simulateQ]
  rfl

theorem compile_log {α : Type} (program : OracleComp SourceSpec α) (answers : Answers) :
    tableQueryLog (compile program) answers =
      (tableQueryLog program (liftAnswers answers)).map
        (fun entry => ⟨typedOfSource entry.1, answers (typedOfSource entry.1)⟩) := by
  rw [compile, tableQueryLog_simulateQ]
  simp only [handler_eval, handler_log, List.map_eq_flatMap]

theorem source_log_mem {α : Type} (program : OracleComp SourceSpec α) (answers : Answers)
    (query : UpstreamInput)
    (present : ⟨query, liftAnswers answers query⟩ ∈ tableQueryLog program (liftAnswers answers)) :
    ⟨typedOfSource query, answers (typedOfSource query)⟩ ∈ tableQueryLog (compile program) answers := by
  rw [compile_log]
  exact List.mem_map.mpr ⟨⟨query, liftAnswers answers query⟩, present, rfl⟩

theorem handler_budget (query : UpstreamInput) : IsTotalQueryBound (handler query) 1 := by
  simp only [handler, isTotalQueryBound_query_bind_iff]
  exact ⟨by decide, fun _ => trivial⟩

theorem compile_budget {α : Type} (program : OracleComp SourceSpec α) (bound : Nat)
    (bounded : IsTotalQueryBound program bound) : IsTotalQueryBound (compile program) bound :=
  bounded.simulateQ_of_step handler_budget

/-- The actual deterministic logged run preserves both the result and every
query in order, including repeats and malformed-length RIPEMD160 inputs. -/
theorem compile_run {α : Type} (program : OracleComp SourceSpec α) (answers : Answers) :
    (simulateQ (QueryImpl.ofFn answers).withLogging (compile program)).run =
      (evalWithAnswerFn (QueryImpl.ofFn (liftAnswers answers)) program,
        (tableQueryLog program (liftAnswers answers)).map
          (fun entry => ⟨typedOfSource entry.1, answers (typedOfSource entry.1)⟩)) := by
  rw [run_simulateQ_withLogging_eq_runLog, compile_eval]
  change (_, tableQueryLog (compile program) answers) = _
  rw [compile_log]

/-- The literal pinned per-level probe program, compiled without changing its
fixed table, honest secrets, request state, or adversary tree. -/
def progLevel {N t : Nat}
    (allowed : (Fin t → Option (HashChain.Sel N 1)) → Fin t → HashChain.Sel N 1 → Bool)
    (fixed : UpstreamTable) (secrets : Fin N → Item) (level : Fin 2)
    (tree : Tree UpstreamInput Item (HashChain.Sel N 1) (HashChain.Val Item Item) t)
    (requests : Requests (HashChain.Sel N 1) (HashChain.Val Item Item) t) : OracleComp spec Unit :=
  compile (HashChain.progLevel allowed fixed secrets level tree requests)

theorem progLevel_budget {N t : Nat}
    (allowed : (Fin t → Option (HashChain.Sel N 1)) → Fin t → HashChain.Sel N 1 → Bool)
    (fixed : UpstreamTable) (secrets : Fin N → Item) (level : Fin 2)
    (tree : Tree UpstreamInput Item (HashChain.Sel N 1) (HashChain.Val Item Item) t)
    (requests : Requests (HashChain.Sel N 1) (HashChain.Val Item Item) t)
    (bound : Nat) (bounded : tree.Within bound) :
    IsTotalQueryBound (progLevel allowed fixed secrets level tree requests) (bound + 1) :=
  compile_budget _ _ (HashChain.progLevel_budget allowed fixed secrets level tree requests bound bounded)

end PQSBImprove.Security.TypedOracleProgram
