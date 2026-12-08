/- A fresh raw hash answer cannot often be a contiguous window of an
earlier or current input. The prefix through a target's first query is
invariant under resampling that target's answer. This turns arbitrary
adaptive query histories into a finite window count; no causal-order or
independence premise is imposed on the client.
The ideal raw oracle and finite query/input-length bounds remain explicit. -/
import PQSBImprove.Security.PrivateQueryBound

namespace PQSBImprove.Security.PastInputPrediction
open OracleComp OracleSpec TypedHashChain LazyDoubleHashFlat Selection
open scoped ENNReal

section Prefix
variable {Input Value Result : Type} [DecidableEq Input]

/-- Input labels through and including the first occurrence of target.
If target never occurs, retain the entire input log. -/
def through (target : Input) : QueryLog (flatSpec Input Value) → List Input
  | [] => []
  | query :: rest => query.1 :: if query.1 = target then [] else through target rest

theorem through_length (target : Input) (log : QueryLog (flatSpec Input Value)) :
    (through target log).length ≤ log.length := by
  induction log with
  | nil => rfl
  | cons query rest ih =>
    simp only [through, List.length_cons]
    split_ifs <;> simp_all

theorem through_resample (client : OracleComp (flatSpec Input Value) Result)
    (target : Input) (table : Input → Value) (value : Value) :
    through target (tableQueryLog client (Function.update table target value)) =
      through target (tableQueryLog client table) := by
  induction client using OracleComp.inductionOn with
  | pure result => rfl
  | query_bind input next ih =>
    simp only [tableQueryLog_query_bind, through]
    by_cases same : input = target
    · simp only [same, ite_true]
    · simp only [same, ite_false, Function.update_of_ne same]
      exact congrArg (List.cons input) (ih (table input))

theorem through_eq_of_first (target : Input) (value : Value)
    (before after : QueryLog (flatSpec Input Value))
    (fresh : ∀ query ∈ before, query.1 ≠ target) :
    through target (before ++ ⟨target, value⟩ :: after) = before.map Sigma.fst ++ [target] := by
  induction before with
  | nil => simp only [List.nil_append, through, ite_true, List.map_nil]
  | cons query rest ih =>
    simp only [List.cons_append, through, ite_eq_right (fresh query (by simp)),
      List.map_cons, List.cons.injEq, true_and]
    exact ih (fun entry member => fresh entry (List.mem_cons_of_mem _ member))

omit [DecidableEq Input] in
theorem log_length (client : OracleComp (flatSpec Input Value) Result) (table : Input → Value)
    (queries : Nat) (bounded : IsTotalQueryBound client queries) :
    (tableQueryLog client table).length ≤ queries := by
  induction client using OracleComp.inductionOn generalizing queries with
  | pure result => simp
  | query_bind input next ih =>
    rw [isTotalQueryBound_query_bind_iff] at bounded
    have tail := ih (table input) (queries - 1) (bounded.2 (table input))
    simp only [tableQueryLog_query_bind, List.length_cons]
    omega

omit [DecidableEq Input] in
theorem log_answer (client : OracleComp (flatSpec Input Value) Result) (table : Input → Value)
    (query : Sigma (flatSpec Input Value)) (member : query ∈ tableQueryLog client table) :
    query.2 = table query.1 := by
  induction client using OracleComp.inductionOn with
  | pure result => cases member
  | query_bind input next ih =>
    simp only [tableQueryLog_query_bind, List.mem_cons] at member
    rcases member with same | member
    · cases same; rfl
    · exact ih (table input) member

end Prefix

section Windows
variable {Input : Type}

theorem windows_list_le (inputBytes : Input → Bytes) (bound : Nat)
    (bounded : ∀ input, (inputBytes input).length ≤ bound) (inputs : List Input) :
    Pr{let value ← $ᵗ Middle}[∃ input ∈ inputs, (List.ofFn value).IsInfix (inputBytes input)] ≤
      inputs.length * SelfEmbedding.charge bound := by
  induction inputs with
  | nil => simp only [List.not_mem_nil, false_and, exists_false, prEvent_false,
      List.length_nil, Nat.cast_zero, zero_mul, le_refl]
  | cons first rest ih =>
    simp only [List.mem_cons, exists_eq_or_imp, List.length_cons]
    refine (prEvent_or_le _ _ _).trans ?_
    calc
      _ ≤ SelfEmbedding.charge bound + rest.length * SelfEmbedding.charge bound :=
        add_le_add (SelfEmbedding.uniform_middle_le bound (inputBytes first) (bounded first)) ih
      _ = (rest.length + 1 : Nat) * SelfEmbedding.charge bound := by
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]

end Windows

section Prediction
variable {Input Result : Type} [Fintype Input] [DecidableEq Input]

def Prediction (inputBytes : Input → Bytes) (log : QueryLog (flatSpec Input Middle)) : Prop :=
  ∃ query ∈ log, ∃ prior ∈ through query.1 log, (List.ofFn query.2).IsInfix (inputBytes prior)

def Bad (inputBytes : Input → Bytes) (client : OracleComp (flatSpec Input Middle) Result)
    (target : Input) (table : Input → Middle) : Prop :=
  ∃ prior ∈ through target (tableQueryLog client table),
    (List.ofFn (table target)).IsInfix (inputBytes prior)

omit [Fintype Input] in
theorem resample_le (inputBytes : Input → Bytes) (bound : Nat)
    (lengthBound : ∀ input, (inputBytes input).length ≤ bound)
    (client : OracleComp (flatSpec Input Middle) Result)
    (queries : Nat) (bounded : IsTotalQueryBound client queries) (target : Input) (table : Input → Middle) :
    Pr{let value ← $ᵗ Middle}[Bad inputBytes client target (Function.update table target value)] ≤
      queries * SelfEmbedding.charge bound := by
  simp only [Bad, through_resample, Function.update_self]
  refine (windows_list_le inputBytes bound lengthBound _).trans ?_
  apply mul_le_mul_of_nonneg_right _ zero_le
  exact_mod_cast (through_length target (tableQueryLog client table)).trans
    (log_length client table queries bounded)

omit [Fintype Input] in
/-- Any repeated receipt can be charged at its first occurrence: a fixed
table returns the same answer and through stops at the first input. -/
theorem prediction_iff (inputBytes : Input → Bytes)
    (client : OracleComp (flatSpec Input Middle) Result) (table : Input → Middle) :
    Prediction inputBytes (tableQueryLog client table) ↔
      ∃ query ∈ tableQueryLog client table, Bad inputBytes client query.1 table := by
  constructor <;> rintro ⟨query, member, prior, previous, embedded⟩
  · exact ⟨query, member, prior, previous, by simpa only [log_answer client table query member] using embedded⟩
  · exact ⟨query, member, prior, previous, by simpa only [log_answer client table query member] using embedded⟩

theorem deterministic_bound (inputBytes : Input → Bytes) (bound : Nat)
    (lengthBound : ∀ input, (inputBytes input).length ≤ bound)
    (client : OracleComp (flatSpec Input Middle) Result)
    (queries : Nat) (bounded : IsTotalQueryBound client queries) :
    Pr{let table ← $ᵗ (Input → Middle)}[Prediction inputBytes (tableQueryLog client table)] ≤
      queries * (queries * SelfEmbedding.charge bound) := by
  simp_rw [prediction_iff]
  exact prEvent_tableQueryLog_bad_le client queries bounded (Bad inputBytes client)
    (queries * SelfEmbedding.charge bound) (resample_le inputBytes bound lengthBound client queries bounded)

end Prediction

/-- Private coins are included through the exact full-result/flat-log law.
The same Q-square window charge applies without fixing an adversary's coins. -/
theorem private_bound {Input Result : Type} [Fintype Input] [DecidableEq Input]
    (inputBytes : Input → Bytes) (bound : Nat)
    (lengthBound : ∀ input, (inputBytes input).length ≤ bound)
    (client : OracleComp (externalSpec Input Middle) Result)
    (queries : Nat) (bounded : IsQueryBoundP client (fun query => query.isRight) queries) :
    Pr{let table ← $ᵗ (Input → Middle)
       let result ← simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn table)) client.withQueryLog}[
      Prediction inputBytes (PrivateQueryBound.flatLog result.2)] ≤
        queries * (queries * SelfEmbedding.charge bound) := by
  let event : Result × QueryLog (flatSpec Input Middle) → Prop :=
    fun result => Prediction inputBytes result.2
  have replaced :
      (do let table ← $ᵗ (Input → Middle)
          let result ← simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn table)) client.withQueryLog
          pure (event (result.1, PrivateQueryBound.flatLog result.2))) =ᵈ
      (do let table ← $ᵗ (Input → Middle)
          let tree ← PrivateQueryBound.trees client
          pure (event (PrivateQueryBound.observe table tree))) := by
    apply EvalDistEq.bind_right
    intro table
    have law := (PrivateQueryBound.logged_law client table).symm.map event
    simpa only [Functor.map_map, Function.comp_def, map_eq_bind_pure_comp,
      bind_assoc, pure_bind] using law
  have swapped := OracleComp.EvalDistEq.bind_bind_swap ($ᵗ (Input → Middle))
    (PrivateQueryBound.trees client)
    (fun table tree => pure (event (PrivateQueryBound.observe table tree)))
  have equality := (replaced.trans swapped).prEvent_eq id
  simp only [prEvent_norm, id_eq] at equality
  simp only [map_eq_bind_pure_comp, Function.comp_def] at equality
  simp only [map_eq_bind_pure_comp, Function.comp_def]
  change prEvent (do let table ← $ᵗ (Input → Middle)
                     let result ← simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn table)) client.withQueryLog
                     pure (event (result.1, PrivateQueryBound.flatLog result.2))) ≤ _
  rw [equality]
  have estimate := prEvent_bind_le_of_forall_le_of_support (PrivateQueryBound.trees client)
    (fun tree => (fun table => event (PrivateQueryBound.observe table tree)) <$> ($ᵗ (Input → Middle))) id
    (ε := queries * (queries * SelfEmbedding.charge bound)) (fun tree member => by
      simpa only [prEvent_norm, id_eq, event, PrivateQueryBound.observe] using
        deterministic_bound inputBytes bound lengthBound tree queries
          (PrivateQueryBound.trees_bound client queries bounded tree member))
  simpa only [prEvent_norm, id_eq] using estimate

/-- The byte domain includes exactly32-byte inputs as ordinary raw SHA
queries; no outer/inner independence is assumed by this specialization. -/
theorem raw_private_bound {bound : Nat} {Result : Type}
    (client : OracleComp (unifSpec + ByteDoubleHash.byteSpec bound) Result)
    (queries : Nat) (bounded : IsQueryBoundP client (fun query => query.isRight) queries) :
    Pr{let table ← $ᵗ (ByteDoubleHash.Input bound → Middle)
       let result ← simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn table)) client.withQueryLog}[
      Prediction bytes (PrivateQueryBound.flatLog result.2)] ≤
        queries * (queries * SelfEmbedding.charge bound) :=
  private_bound bytes bound bytes_bound client queries bounded

end PQSBImprove.Security.PastInputPrediction
