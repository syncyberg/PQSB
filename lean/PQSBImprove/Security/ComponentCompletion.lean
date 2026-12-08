/- Complete the actual witness digest requests with the three ALL component
serializations. The 28 requests preserve the original output and cost at
most 56 raw SHA calls. Supported good flat-simulation receipts transfer an
actual self-embedded component digest to the same outer-table cell.

This module retains raw query membership and requested-cell identity. It
does not equate a raw receipt with an external flat-program query-log entry;
that cache/log bridge is separate. Completing all four mode-dependent
components for a stronger table-consistency claim is also separate. -/
import PQSBImprove.Security.FlatAgreement
import PQSBImprove.Security.SelfEmbedding
import PQSBImprove.Sighash.StableAlternatives

namespace PQSBImprove.Security.ComponentCompletion
open Selection Segwit Transaction OracleDisclosure TypedHashChain ByteDoubleHash
open WitnessLocality FlatAgreement Sighash.ComponentDependencies
open OracleComp OracleSpec

/-- Preserve the actual list, including repeated byte inputs. -/
def boundedInputs {bound : Nat} (inputs : List Bytes)
    (bounded : ∀ input ∈ inputs, input.length ≤ bound) : List (Input bound) :=
  inputs.attach.map fun input => ofBytes input.val (bounded input.val input.property)

@[simp] theorem boundedInputs_length {bound : Nat} (inputs : List Bytes)
    (bounded : ∀ input ∈ inputs, input.length ≤ bound) :
    (boundedInputs inputs bounded).length = inputs.length := by simp [boundedInputs]

theorem boundedInputs_mem {bound : Nat} (inputs : List Bytes)
    (bounded : ∀ input ∈ inputs, input.length ≤ bound) (input : Bytes) (member : input ∈ inputs)
    (fits : input.length ≤ bound) : ofBytes input fits ∈ boundedInputs inputs bounded := by
  apply List.mem_map.mpr
  exact ⟨⟨input, member⟩, by simp, rfl⟩

@[simp] theorem boundedInputs_bytes {bound : Nat} (inputs : List Bytes)
    (bounded : ∀ input ∈ inputs, input.length ≤ bound) :
    (boundedInputs inputs bounded).map bytes = inputs := by
  simp only [boundedInputs, List.map_map, Function.comp_def, bytes_ofBytes]
  exact List.attach_map_subtype_val _

/-- The original 25 witness requests precede the three ALL inputs. Their
addresses use the same algorithms, context, reference pool and trace. -/
def requests {bound : Nat} (algorithms : OracleSoundness.Algorithms) (context : Sighash.Context)
    (references : Fin 113 → ReferenceOpening) (first : Nat) (pub : Bytes) (trace : WitnessTrace)
    (witnessBound : ∀ input ∈ byteQueries algorithms context references first pub trace, input.length ≤ bound)
    (componentBound : ∀ input ∈ allInputs context.tx, input.length ≤ bound) : List (Input bound) :=
  boundedInputs (byteQueries algorithms context references first pub trace) witnessBound ++
    boundedInputs (allInputs context.tx) componentBound

theorem requests_length {bound : Nat} (algorithms : OracleSoundness.Algorithms) (context : Sighash.Context)
    (references : Fin 113 → ReferenceOpening) (first : Nat) (pub : Bytes) (trace : WitnessTrace)
    (witnessBound : ∀ input ∈ byteQueries algorithms context references first pub trace, input.length ≤ bound)
    (componentBound : ∀ input ∈ allInputs context.tx, input.length ≤ bound) :
    (requests algorithms context references first pub trace witnessBound componentBound).length = 28 := by
  simp [requests, allInputs]

theorem requests_component {bound : Nat} (algorithms : OracleSoundness.Algorithms) (context : Sighash.Context)
    (references : Fin 113 → ReferenceOpening) (first : Nat) (pub : Bytes) (trace : WitnessTrace)
    (witnessBound : ∀ input ∈ byteQueries algorithms context references first pub trace, input.length ≤ bound)
    (componentBound : ∀ input ∈ allInputs context.tx, input.length ≤ bound)
    (input : Bytes) (member : input ∈ allInputs context.tx) :
    ofBytes input (componentBound input member) ∈
      requests algorithms context references first pub trace witnessBound componentBound :=
  List.mem_append_right _ (boundedInputs_mem _ componentBound input member _)

theorem requests_witness {bound : Nat} (algorithms : OracleSoundness.Algorithms) (context : Sighash.Context)
    (references : Fin 113 → ReferenceOpening) (first : Nat) (pub : Bytes) (trace : WitnessTrace)
    (witnessBound : ∀ input ∈ byteQueries algorithms context references first pub trace, input.length ≤ bound)
    (componentBound : ∀ input ∈ allInputs context.tx, input.length ≤ bound)
    (input : Bytes) (member : input ∈ byteQueries algorithms context references first pub trace) :
    ofBytes input (witnessBound input member) ∈
      requests algorithms context references first pub trace witnessBound componentBound :=
  List.mem_append_left _ (boundedInputs_mem _ witnessBound input member _)

/-- A general completion bound, specialized below to the exact 28 requests.
Every requested digest issues its two raw accesses even if addresses repeat. -/
theorem completion_bound {bound : Nat} {Result : Type} (enough : 32 ≤ bound)
    (requested : Result → List (Input bound)) (client : OracleComp (byteSpec bound) Result)
    (queries count : Nat) (bounded : IsTotalQueryBound client queries)
    (length : ∀ result, (requested result).length ≤ count) :
    IsTotalQueryBound (shaComplete enough requested client) (queries + 2 * count) := by
  apply isTotalQueryBound_bind bounded
  intro result
  have probeBound : IsTotalQueryBound (simulateQ (shaRoute enough) (probeList (requested result))) (2 * count) := by
    have localBound := (probeList_bound (Value := Middle) (requested result)).simulateQ_of_step_le
      (impl := shaRoute enough) (fun item => digest_budget enough item)
    exact localBound.mono (by have := length result; omega)
  have remaining : IsTotalQueryBound
      (simulateQ (shaRoute enough) (probeList (requested result)) >>= fun _ => pure result) (2 * count + 0) :=
    isTotalQueryBound_bind probeBound (fun _ => trivial)
  exact remaining

theorem raw_budget {bound : Nat} {Result : Type} (enough : 32 ≤ bound)
    (requested : Result → List (Input bound)) (client : OracleComp (byteSpec bound) Result)
    (queries : Nat) (bounded : IsTotalQueryBound client queries)
    (length : ∀ result, (requested result).length ≤ 28) :
    IsTotalQueryBound (compile bound enough (shaComplete enough requested client)).withQueryLog
      (queries + 56) := by
  rw [isTotalQueryBound_withQueryLog_iff]
  exact compile_budget bound enough _ _ (completion_bound enough requested client queries 28 bounded length)

theorem flat_budget {bound : Nat} {Result : Type} (enough : 32 ≤ bound)
    (requested : Result → List (Input bound)) (client : OracleComp (byteSpec bound) Result)
    (queries : Nat) (bounded : IsTotalQueryBound client queries)
    (length : ∀ result, (requested result).length ≤ 28) :
    IsQueryBoundP (LazyDoubleHashFlat.program
      (compile bound enough (shaComplete enough requested client)).withQueryLog)
      (fun query => query.isRight) (queries + 56) :=
  LazyDoubleHashFlat.program_query_bound _ _ (raw_budget enough requested client queries bounded length)

/-- Both raw calls in a completed digest are retained in the exact source
transcript; the second address uses this run's actual first response. -/
theorem completed_receipts {bound : Nat} {Result : Type} (enough : 32 ≤ bound)
    (requested : Result → List (Input bound)) (client : OracleComp (byteSpec bound) Result)
    (source : Input bound → Middle) (input : Input bound)
    (selected : input ∈ requested (evalWithAnswerFn (QueryImpl.ofFn source) client)) :
    ⟨input, source input⟩ ∈ tableQueryLog (shaComplete enough requested client) source ∧
      ⟨encoded enough (source input), source (encoded enough (source input))⟩ ∈
        tableQueryLog (shaComplete enough requested client) source := by
  rw [sha_complete_log]
  constructor <;> apply List.mem_append_right <;>
    exact List.mem_flatMap.mpr ⟨input, selected, by simp⟩

/-- Exact actual-algorithm to flat-table transfer at a completed outer input.
No equality on unqueried component or alternative cells is asserted. -/
theorem completed_hash256 {bound : Nat} {Result : Type} (enough : 32 ≤ bound)
    (client : OracleComp (byteSpec bound) Result) (requested : Result → List (Input bound))
    (source : Input bound → Middle) (table : Outside32 bound → Middle)
    (cache : LazyDoubleHash.Cache (Outside32 bound) Middle)
    (execution : ((evalWithAnswerFn (QueryImpl.ofFn source) client,
        byteReceipts enough (shaComplete enough requested client) source), cache) ∈
      support (simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn table))
        (LazyDoubleHashFlat.program (compile bound enough (shaComplete enough requested client)).withQueryLog)))
    (good : cache.failed = false) (algorithms : OracleSoundness.Algorithms)
    (sameSource : ∀ input, source input = algorithms.sha256 (bytes input))
    (input : Outside32 bound)
    (selected : input.val ∈ requested (evalWithAnswerFn (QueryImpl.ofFn source) client)) :
    table input = algorithms.hash256 (bytes input.val) := by
  rw [completed_digest_agreement enough client requested source table cache execution good input selected,
    sameSource, bytes_encoded, sameSource]
  rfl

/-- The explicit self-embedded component witness becomes the same flat-table
event, with its original byte identity and both actual raw receipts. The
statement does not replace those receipts by a flat query-log assumption. -/
theorem selfEmbedding_receipts {bound : Nat} {Result : Type} (enough : 32 ≤ bound)
    (client : OracleComp (byteSpec bound) Result) (requested : Result → List (Input bound))
    (source : Input bound → Middle) (table : Outside32 bound → Middle)
    (cache : LazyDoubleHash.Cache (Outside32 bound) Middle)
    (execution : ((evalWithAnswerFn (QueryImpl.ofFn source) client,
        byteReceipts enough (shaComplete enough requested client) source), cache) ∈
      support (simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn table))
        (LazyDoubleHashFlat.program (compile bound enough (shaComplete enough requested client)).withQueryLog)))
    (good : cache.failed = false) (algorithms : OracleSoundness.Algorithms)
    (sameSource : ∀ input, source input = algorithms.sha256 (bytes input))
    (context : Sighash.Context)
    (bounded : ∀ input ∈ allInputs context.tx, input.length ≤ bound)
    (included : ∀ input (member : input ∈ allInputs context.tx), ofBytes input (bounded input member) ∈
      requested (evalWithAnswerFn (QueryImpl.ofFn source) client))
    (bad : Sighash.StableAlternatives.SelfEmbedding algorithms.hash256 context) :
    ∃ input : Outside32 bound,
      bytes input.val ∈ allInputs context.tx ∧
      input.val ∈ requested (evalWithAnswerFn (QueryImpl.ofFn source) client) ∧
      SelfEmbedding.Embedded (fun outer : Outside32 bound => bytes outer.val) input table ∧
      ⟨input.val, source input.val⟩ ∈ tableQueryLog (shaComplete enough requested client) source ∧
      ⟨encoded enough (source input.val), source (encoded enough (source input.val))⟩ ∈
        tableQueryLog (shaComplete enough requested client) source := by
  obtain ⟨input, member, embedded, minimum⟩ := bad
  let outer : Outside32 bound := ⟨ofBytes input (bounded input member), by simp only [bytes_ofBytes]; omega⟩
  have selected : outer.val ∈ requested (evalWithAnswerFn (QueryImpl.ofFn source) client) := included input member
  refine ⟨outer, member, selected, ?_, completed_receipts enough requested client source outer.val selected⟩
  have same := completed_hash256 enough client requested source table cache execution good algorithms sameSource outer selected
  change List.ofFn (table outer) <:+: bytes outer.val
  rw [same]
  exact embedded

end PQSBImprove.Security.ComponentCompletion
