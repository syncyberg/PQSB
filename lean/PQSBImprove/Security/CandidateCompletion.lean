/- Account for a returned candidate even when the client never queried it.
After the original mixed-query client returns, one canonical coordinate of
its selected block is queried and discarded. The returned value is unchanged.

The Q+1 bound is a proof-probe bound for encountering a successful block:
VCV's fresh-query event may inspect all nine block coordinates, including
coordinates not observed by the client. It does not say that a real verifier
computes all nine digest values with one hash query. Queries required by an
actual verification implementation must be accounted for separately.

The family, component hash and prior counting data remain fixed. The empty
initial cache is explicit in the probability bound. Candidate decoding and
accepted-spend-to-Hit linkage, including collision branches, are separate. -/
module
public import PQSBImprove.Security.TransactionBlocks

@[expose] public section
namespace PQSBImprove.Security.CandidateCompletion
open OracleComp OracleSpec Curve.DigestSampling AdaptiveBlocks TransactionBlocks
open scoped ENNReal

def probe {Index : Type} (family : Family Index) (index : Index) :
    OracleComp (fullSpec family) Unit := do
  let _ ← (fullSpec family).query (fullInput family index 0 1)
  pure ()

/-- An optional candidate permits failure outputs without inventing a block
label. The original result, including any witness or raw-spend payload, is
returned unchanged. -/
def complete {Index Result : Type} (family : Family Index) (candidate : Result → Option Index)
    (client : OracleComp (fullSpec family) Result) : OracleComp (fullSpec family) Result := do
  let result ← client
  match candidate result with
  | none => pure result
  | some index => do
      let _ ← probe family index
      pure result

theorem output_preserved {Index Result : Type} (family : Family Index)
    (candidate : Result → Option Index) (client : OracleComp (fullSpec family) Result)
    (table : FullInput family → Word) :
    evalWithAnswerFn (QueryImpl.ofFn table) (complete family candidate client) =
      evalWithAnswerFn (QueryImpl.ofFn table) client := by
  simp only [complete, evalWithAnswerFn_bind]
  cases candidate (evalWithAnswerFn (QueryImpl.ofFn table) client) <;>
    simp [probe]

theorem completed_query_bound {Index Result : Type} (family : Family Index)
    (candidate : Result → Option Index) (client : OracleComp (fullSpec family) Result)
    (queries : Nat) (bounded : IsTotalQueryBound client queries) :
    IsTotalQueryBound (complete family candidate client) (queries + 1) := by
  apply isTotalQueryBound_bind bounded
  intro result
  cases candidate result <;> simp [probe, IsTotalQueryBound]

theorem fullInput_decode_all {Index : Type} (family : Family Index) (index : Index) (gate : Fin 9) :
    (fullInputEquiv family).symm (fullInput family index gate 1) =
      Sum.inl (canonicalInput family index gate) :=
  (fullInputEquiv family).symm_apply_apply (.inl (canonicalInput family index gate))

theorem mixed_bind {Index A B : Type} (family : Family Index) (alternative : AlternativeTable family)
    (client : OracleComp (fullSpec family) A) (next : A → OracleComp (fullSpec family) B) :
    mixedTranslate family alternative (client >>= next) =
      (mixedTranslate family alternative client >>= fun result => mixedTranslate family alternative (next result)) := by
  simp only [mixedTranslate, translate, revealClient, coordinateClient, BlockSimulation.translate, simulateQ_bind]

theorem mixed_pure {Index Result : Type} (family : Family Index)
    (alternative : AlternativeTable family) (result : Result) :
    mixedTranslate family alternative (pure result : OracleComp (fullSpec family) Result) = pure result := by
  simp only [mixedTranslate, translate, revealClient, coordinateClient, BlockSimulation.translate, simulateQ_pure]

/-- The single discarded coordinate query becomes one internal block query.
No successful-candidate or prior-query premise occurs in this equality. -/
theorem mixed_probe {Index : Type} (family : Family Index) (alternative : AlternativeTable family)
    (index : Index) :
    mixedTranslate family alternative (probe family index) =
      (do let _ ← (spec (BlockKey family)).query (keyOf family index)
          pure ()) := by
  simp [probe, mixedTranslate, translate, revealClient, coordinateClient, BlockSimulation.translate,
    revealRoute, fullInput_decode_all, coordinateRoute, canonicalInput_decode, BlockSimulation.route]
  rw [canonicalInput_decode]

/-- The completed client's actual block-query log contains the selected
block, whether or not any earlier query mentioned that block. -/
theorem completed_log_contains {Index Result : Type} (family : Family Index)
    (alternative : AlternativeTable family) (candidate : Result → Option Index)
    (client : OracleComp (fullSpec family) Result) (answers : Answers (BlockKey family))
    (index : Index)
    (selected : candidate (evalWithAnswerFn (QueryImpl.ofFn answers)
      (mixedTranslate family alternative client)) = some index) :
    ⟨keyOf family index, answers (keyOf family index)⟩ ∈
      tableQueryLog (mixedTranslate family alternative (complete family candidate client)) answers := by
  rw [complete, mixed_bind, tableQueryLog_bind]
  apply List.mem_append.mpr
  right
  simp only [selected, mixed_bind, mixed_probe, mixed_pure, tableQueryLog_bind,
    tableQueryLog_query, tableQueryLog_pure, List.append_nil, List.mem_singleton]

def ReturnedHit {Index Result : Type} {n : Nat} (family : Family Index)
    (parameters : Parameters n) (candidate : Result → Option Index)
    (client : OracleComp (fullSpec family) Result) (table : FullInput family → Word) : Prop :=
  ∃ index, candidate (evalWithAnswerFn (QueryImpl.ofFn table) client) = some index ∧
    Hit (fun _ => parameters) (alternativesFromTable family (fullTableEquiv family table).1)
      (keyOf family index) (fullTableEquiv family table).2

/-- A returned successful block is an initially uncached queried bad block
of the completed client. The added probe need not itself be a cache miss:
freshBadQuery excludes only keys in the initial cache, which here is empty. -/
theorem returned_hit_implies_fresh {Index Result : Type} {n : Nat} (family : Family Index)
    (parameters : Parameters n) (candidate : Result → Option Index)
    (client : OracleComp (fullSpec family) Result) (table : FullInput family → Word)
    (success : ReturnedHit family parameters candidate client table) :
    freshBadQuery (mixedTranslate family (fullTableEquiv family table).1
      (complete family candidate client)) ∅ (fullTableEquiv family table).2
      (Hit (fun _ => parameters) (alternativesFromTable family (fullTableEquiv family table).1)) := by
  obtain ⟨index, selected, hit⟩ := success
  have output : evalWithAnswerFn (QueryImpl.ofFn (fullTableEquiv family table).2)
      (mixedTranslate family (fullTableEquiv family table).1 client) =
      evalWithAnswerFn (QueryImpl.ofFn table) client := by
    simpa only [Prod.mk.eta, Equiv.symm_apply_apply] using
      mixed_return_eq family (fullTableEquiv family table).1 (fullTableEquiv family table).2 client
  have member := completed_log_contains family (fullTableEquiv family table).1 candidate client
    (fullTableEquiv family table).2 index (output ▸ selected)
  simp only [freshBadQuery, completeTable_empty]
  exact ⟨⟨keyOf family index, (fullTableEquiv family table).2 (keyOf family index)⟩,
    member, rfl, hit⟩

section Probability
variable {Index Result : Type} [Fintype Index] (family : Family Index)

/-- Even with a nonempty initial byte cache, the extra discarded probe does
not change the output distribution. This lemma does not assign a fresh-block
security bound to that nonempty cache. -/
theorem output_distribution (candidate : Result → Option Index)
    (client : OracleComp (fullSpec family) Result) (cache : (fullSpec family).QueryCache) :
    (simulateQ randomOracle (complete family candidate client)).run' cache =ᵈ
      (simulateQ randomOracle client).run' cache := by
  apply evalDistEq_of_forall_prEvent_eq_output
  intro result
  let : MeasurableSpace Result := ⊤
  rw [(EvalDistEq.of_evalDist_eq
      (evalDist_simulateQ_randomOracle_run'_eq_completeTable
        (complete family candidate client) cache)).prEvent_eq (· = result)]
  rw [(EvalDistEq.of_evalDist_eq
      (evalDist_simulateQ_randomOracle_run'_eq_completeTable client cache)).prEvent_eq (· = result)]
  simp only [prEvent_norm, output_preserved]

/-- Q+1 bounds the original client's returned whole-block counting event,
without assuming the candidate was previously queried. The extra unit is a
single canonical-coordinate proof probe, not a claim about real verifier cost. -/
theorem returned_hit_bound {n : Nat} (parameters : Parameters n)
    (candidate : Result → Option Index) (client : OracleComp (fullSpec family) Result)
    (queries : Nat) (bounded : IsTotalQueryBound client queries) :
    Pr{let table ← $ᵗ (FullInput family → Word)}[
      ReturnedHit family parameters candidate client table] ≤
      (queries + 1) * charge parameters := by
  refine (prEvent_mono ($ᵗ (FullInput family → Word)) _ _
    (returned_hit_implies_fresh family parameters candidate client)).trans ?_
  simpa only [Nat.cast_add, Nat.cast_one] using
    mixed_fresh_query_bound family parameters (complete family candidate client)
      (queries + 1) (completed_query_bound family candidate client queries bounded)

end Probability
end PQSBImprove.Security.CandidateCompletion
