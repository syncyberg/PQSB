/- Private uniform draws may be moved to an independent distribution of
deterministic oracle trees. A fresh family is sampled at every syntax node;
repeated uniform queries are not identified with a shared table cell.
This is a finite semantic construction, not an efficient sampler claim. -/
import PQSBImprove.Security.SelfEmbedding
import PQSBImprove.Security.FlatQueryLog
import VCVio.EvalDist.IndepProduct

namespace PQSBImprove.Security.PrivateQueryBound
open OracleComp OracleSpec LazyDoubleHashFlat
open scoped ENNReal

section Compile
variable {Input Value Result : Type} [Fintype Value]

/-- Only the coordinate eventually selected by the oracle is observed. The
output type of a continuation need not itself be finite. -/
theorem family_read {Index Draw : Type} [Fintype Index]
    (draw : Index → ProbComp Draw) (index : Index) :
    ((fun family => family index) <$> Fintype.mPi draw) =ᵈ draw index := by
  intro event
  simp only [prEvent_map]
  exact prEvent_coord_mPi draw index event (fun _ _ => by simp)

noncomputable def trees (client : OracleComp (externalSpec Input Value) Result) :
    ProbComp (OracleComp (flatSpec Input Value) Result) :=
  OracleComp.construct (C := fun _ => ProbComp (OracleComp (flatSpec Input Value) Result))
    (fun result => pure (pure result))
    (fun query _ rest => match query with
      | .inl coin => do
          let answer ← unifSpec.query coin
          rest answer
      | .inr input => do
          let family ← Fintype.mPi rest
          pure (do let answer ← (flatSpec Input Value).query input
                   family answer)) client

@[simp] theorem trees_pure (result : Result) :
    trees (Input := Input) (Value := Value) (pure result) = pure (pure result) := rfl

@[simp] theorem trees_coin (coin : unifSpec.Domain)
    (next : unifSpec coin → OracleComp (externalSpec Input Value) Result) :
    trees (liftM ((externalSpec Input Value).query (.inl coin)) >>= next) =
      (do let answer ← unifSpec.query coin; trees (next answer)) := rfl

@[simp] theorem trees_flat (input : Input)
    (next : Value → OracleComp (externalSpec Input Value) Result) :
    trees (liftM ((externalSpec Input Value).query (.inr input)) >>= next) =
      (do let family ← Fintype.mPi (fun answer => trees (next answer))
          pure (do let answer ← (flatSpec Input Value).query input; family answer)) := rfl

/-- The full return distribution is preserved for every fixed oracle table,
including when the return value itself contains an execution transcript. -/
theorem run_law (client : OracleComp (externalSpec Input Value) Result) (table : Input → Value) :
    (evalWithAnswerFn (QueryImpl.ofFn table) <$> trees client) =ᵈ
      simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn table)) client := by
  induction client using OracleComp.inductionOn with
  | pure result => simp
  | query_bind query next ih =>
    cases query with
    | inl coin =>
      simp only [trees_coin, map_bind, simulateQ_bind, simulateQ_spec_query,
        unifFwdAnswerImpl]
      apply EvalDistEq.bind_right
      exact ih
    | inr input =>
      simp only [trees_flat, map_bind, map_pure, evalWithAnswerFn_bind,
        evalWithAnswerFn_liftM_query, QueryImpl.ofFn_apply, simulateQ_bind,
        simulateQ_spec_query]
      change _ =ᵈ simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn table)) (next (table input))
      have law := (family_read (fun answer : Value => trees (next answer)) (table input)).map
        (evalWithAnswerFn (QueryImpl.ofFn table))
      simpa only [Functor.map_map, Function.comp_def, map_eq_bind_pure_comp,
        bind_assoc, pure_bind] using
        law.trans (ih (table input))

/-- Moving coins does not charge them as hash queries. Every sampled tree
retains the original worst-case budget on actual flat-oracle calls. -/
theorem trees_bound (client : OracleComp (externalSpec Input Value) Result)
    (queries : Nat) (bounded : IsQueryBoundP client (fun query => query.isRight) queries)
    (tree : OracleComp (flatSpec Input Value) Result) (member : tree ∈ support (trees client)) :
    IsTotalQueryBound tree queries := by
  induction client using OracleComp.inductionOn generalizing queries tree with
  | pure result =>
    simp only [trees_pure, mem_support_pure_iff] at member
    subst tree
    trivial
  | query_bind query next ih =>
    rw [isQueryBoundP_query_bind_iff] at bounded
    cases query with
    | inl coin =>
      rw [trees_coin] at member
      obtain ⟨answer, _, member⟩ := mem_support_bind_peel _ _ member
      exact ih answer queries (by simpa using bounded.2 answer) tree member
    | inr input =>
      rw [trees_flat] at member
      obtain ⟨family, sampled, member⟩ := mem_support_bind_peel _ _ member
      simp only [mem_support_pure_iff] at member
      subst tree
      refine ⟨?_, fun answer => ih answer (queries - 1) ?_ (family answer)
        (mem_support_mPi _ _ sampled answer)⟩
      · simpa using bounded.1
      · simpa using bounded.2 answer

def flatEntry : Sigma (externalSpec Input Value) → Option (Sigma (flatSpec Input Value))
  | ⟨.inl _, _⟩ => none
  | ⟨.inr input, value⟩ => some ⟨input, value⟩

def flatLog (log : QueryLog (externalSpec Input Value)) : QueryLog (flatSpec Input Value) :=
  log.filterMap flatEntry

def observe (table : Input → Value) (tree : OracleComp (flatSpec Input Value) Result) :
    Result × QueryLog (flatSpec Input Value) :=
  (evalWithAnswerFn (QueryImpl.ofFn table) tree, tableQueryLog tree table)

omit [Fintype Value] in
@[simp] theorem observe_query (table : Input → Value) (input : Input)
    (next : Value → OracleComp (flatSpec Input Value) Result) :
    observe table (liftM ((flatSpec Input Value).query input) >>= next) =
      ((observe table (next (table input))).1,
        ⟨input, table input⟩ :: (observe table (next (table input))).2) := by
  simp only [observe, evalWithAnswerFn_bind, evalWithAnswerFn_liftM_query,
    QueryImpl.ofFn_apply, tableQueryLog_query_bind]

omit [Fintype Value] in
@[simp] theorem forward_coin (table : Input → Value) (coin : unifSpec.Domain) :
    unifFwdAnswerImpl (QueryImpl.ofFn table) (.inl coin) =
      (liftM (unifSpec.query coin) : ProbComp _) := rfl

omit [Fintype Value] in
@[simp] theorem forward_flat (table : Input → Value) (input : Input) :
    unifFwdAnswerImpl (QueryImpl.ofFn table) (.inr input) = pure (table input) := rfl

/-- Both the return value and the ordered flat-query transcript are retained.
The only erased log entries are the private uniform draws. -/
theorem logged_law (client : OracleComp (externalSpec Input Value) Result) (table : Input → Value) :
    (observe table <$> trees client) =ᵈ
      ((fun result => (result.1, flatLog result.2)) <$>
        simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn table)) client.withQueryLog) := by
  induction client using OracleComp.inductionOn with
  | pure result => simp [observe, flatLog]
  | query_bind query next ih =>
    cases query with
    | inl coin =>
      simp only [trees_coin, map_bind, withQueryLog_bind, withQueryLog_query,
        simulateQ_bind, simulateQ_spec_query, simulateQ_map,
        forward_coin, bind_assoc, pure_bind, map_bind, Functor.map_map]
      change (do let answer ← (liftM (unifSpec.query coin) : ProbComp _)
                 observe table <$> trees (next answer)) =ᵈ _
      apply EvalDistEq.bind_right
      intro answer
      simpa only [Function.comp_def, Prod.map, id_eq, List.singleton_append,
        flatLog, List.filterMap_cons, flatEntry] using ih answer
    | inr input =>
      simp only [trees_flat, map_bind, map_pure, withQueryLog_bind, withQueryLog_query,
        simulateQ_bind, simulateQ_spec_query, simulateQ_map,
        forward_flat, bind_assoc, pure_bind, map_bind, Functor.map_map]
      change (do let family ← Fintype.mPi (fun answer : Value => trees (next answer))
                 pure (observe table (do let answer ← (flatSpec Input Value).query input
                                         family answer))) =ᵈ _
      let prepend : Result × QueryLog (flatSpec Input Value) →
          Result × QueryLog (flatSpec Input Value) :=
        fun result => (result.1, ⟨input, table input⟩ :: result.2)
      have marginal := (family_read (fun answer : Value => trees (next answer))
        (table input)).map (fun tree => prepend (observe table tree))
      have continued := (ih (table input)).map prepend
      simp only [Functor.map_map] at continued
      have law := marginal.trans continued
      simpa only [observe_query, prepend, flatLog, flatEntry, Function.comp_def,
        Prod.map, id_eq, List.singleton_append, List.filterMap_cons,
        Functor.map_map, map_eq_bind_pure_comp, bind_assoc, pure_bind] using law

end Compile

section Probability
variable {Input Value Result : Type} [Fintype Input] [DecidableEq Input]
  [Fintype Value] [SampleableType Value] [SampleableType (Input → Value)]

/-- A bound quantified over every background table remains valid for a
client with private random coins. Only its actual flat queries are charged. -/
theorem queried_bound (client : OracleComp (externalSpec Input Value) Result)
    (queries : Nat) (bounded : IsQueryBoundP client (fun query => query.isRight) queries)
    (bad : Input → (Input → Value) → Prop) (error : ℝ≥0∞)
    (resample : ∀ input table,
      Pr{let value ← $ᵗ Value}[bad input (Function.update table input value)] ≤ error) :
    Pr{let table ← $ᵗ (Input → Value)
       let result ← simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn table)) client.withQueryLog}[
      ∃ query ∈ flatLog result.2, bad query.1 table] ≤ queries * error := by
  let event := fun (table : Input → Value) (result : Result × QueryLog (flatSpec Input Value)) =>
    ∃ query ∈ result.2, bad query.1 table
  have replaced :
      (do let table ← $ᵗ (Input → Value)
          let result ← simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn table)) client.withQueryLog
          pure (event table (result.1, flatLog result.2))) =ᵈ
      (do let table ← $ᵗ (Input → Value)
          let tree ← trees client
          pure (event table (observe table tree))) := by
    apply EvalDistEq.bind_right
    intro table
    have law := (logged_law client table).symm.map (event table)
    simpa only [Functor.map_map, Function.comp_def, map_eq_bind_pure_comp,
      bind_assoc, pure_bind] using law
  have swapped := OracleComp.EvalDistEq.bind_bind_swap ($ᵗ (Input → Value)) (trees client)
    (fun table tree => pure (event table (observe table tree)))
  have equality := (replaced.trans swapped).prEvent_eq id
  simp only [prEvent_norm, id_eq] at equality
  simp only [map_eq_bind_pure_comp, Function.comp_def]
  change prEvent (do let table ← $ᵗ (Input → Value)
                     let result ← simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn table)) client.withQueryLog
                     pure (event table (result.1, flatLog result.2))) ≤ queries * error
  simp only [map_eq_bind_pure_comp, Function.comp_def] at equality
  rw [equality]
  have estimate := prEvent_bind_le_of_forall_le_of_support (trees client)
    (fun tree => (fun table => event table (observe table tree)) <$> ($ᵗ (Input → Value))) id
    (ε := queries * error) (fun tree member => by
      simpa only [prEvent_norm, id_eq, event, observe] using
        prEvent_tableQueryLog_bad_le tree queries (trees_bound client queries bounded tree member)
          bad error resample)
  simpa only [prEvent_norm, id_eq] using estimate

end Probability

/-- Filtering private draws retains exactly the original flat-query
occurrences, including their response values and repetitions. -/
theorem queried_iff {Input Value : Type} (input : Input)
    (log : QueryLog (externalSpec Input Value)) :
    (∃ query ∈ flatLog log, query.1 = input) ↔ FlatQueryLog.Queried input log := by
  constructor
  · rintro ⟨query, member, rfl⟩
    obtain ⟨⟨address, value⟩, present, equal⟩ := List.mem_filterMap.mp member
    cases address with
    | inl coin => cases equal
    | inr outer =>
      change some (⟨outer, value⟩ : Sigma (flatSpec Input Value)) = some query at equal
      cases Option.some.inj equal
      exact ⟨value, present⟩
  · rintro ⟨value, present⟩
    exact ⟨⟨input, value⟩, List.mem_filterMap.mpr ⟨⟨.inr input, value⟩, present, rfl⟩, rfl⟩

/-- Equivalent bound stated directly in terms of occurrences in the
original external log, without replacing that log by an assumed trace. -/
theorem occurrence_bound {Input Value Result : Type} [Fintype Input] [DecidableEq Input]
    [Fintype Value] [SampleableType Value] [SampleableType (Input → Value)]
    (client : OracleComp (externalSpec Input Value) Result)
    (queries : Nat) (bounded : IsQueryBoundP client (fun query => query.isRight) queries)
    (bad : Input → (Input → Value) → Prop) (error : ℝ≥0∞)
    (resample : ∀ input table,
      Pr{let value ← $ᵗ Value}[bad input (Function.update table input value)] ≤ error) :
    Pr{let table ← $ᵗ (Input → Value)
       let result ← simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn table)) client.withQueryLog}[
      ∃ input, FlatQueryLog.Queried input result.2 ∧ bad input table] ≤ queries * error := by
  apply le_trans ?_ (queried_bound client queries bounded bad error resample)
  let experiment : ProbComp ((Input → Value) × (Result × QueryLog (externalSpec Input Value))) := do
    let table ← $ᵗ (Input → Value)
    let result ← simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn table)) client.withQueryLog
    pure (table, result)
  have comparison := prEvent_mono experiment
    (fun pair => ∃ input, FlatQueryLog.Queried input pair.2.2 ∧ bad input pair.1)
    (fun pair => ∃ query ∈ flatLog pair.2.2, bad query.1 pair.1) (by
      intro pair ⟨input, queried, embedded⟩
      obtain ⟨query, member, same⟩ := (queried_iff input pair.2.2).mpr queried
      exact ⟨query, member, same.symm ▸ embedded⟩)
  simpa only [experiment, prEvent_norm] using comparison

/-- Actual self-embedding query bound for the bounded byte domain, with
private uniform randomness fully included and no determinism assumption. -/
theorem outside_queried_bound {bound : Nat} {Result : Type}
    (client : OracleComp (externalSpec (ByteDoubleHash.Outside32 bound) TypedHashChain.Middle) Result)
    (queries : Nat) (bounded : IsQueryBoundP client (fun query => query.isRight) queries) :
    Pr{let table ← $ᵗ (ByteDoubleHash.Outside32 bound → TypedHashChain.Middle)
       let result ← simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn table)) client.withQueryLog}[
      ∃ input, FlatQueryLog.Queried input result.2 ∧
        SelfEmbedding.Embedded (fun outer : ByteDoubleHash.Outside32 bound =>
          TypedHashChain.bytes outer.val) input table] ≤ queries * SelfEmbedding.charge bound := by
  exact occurrence_bound client queries bounded
    (SelfEmbedding.Embedded (fun outer : ByteDoubleHash.Outside32 bound => TypedHashChain.bytes outer.val))
    (SelfEmbedding.charge bound)
    (SelfEmbedding.resample_le _ bound (fun outer => TypedHashChain.bytes_bound outer.val))

end PQSBImprove.Security.PrivateQueryBound
