/- Birthday bounds for actual raw SHA receipt collisions. A repeated
query uses its cached answer and never constitutes a collision by itself.
The literal VCV cached-oracle birthday theorem is transported to the exact
uniform finite byte-table experiment, retaining the full client return and
chronological raw transcript. Private coins are handled by the proved
independent-tree compiler, not by fixing an adversary's randomness.

This is a classical finite random-oracle statement. It does not claim
concrete SHA collision resistance or quantum-query security. -/
import PQSBImprove.Security.ObservedCompletion
import PQSBImprove.Security.PrivateQueryBound
import VCVio.OracleComp.QueryTracking.Birthday
import VCVio.OracleComp.QueryTracking.RandomOracle.EagerTable

namespace PQSBImprove.Security.RawCollisionBound
open OracleComp OracleSpec TypedHashChain LazyDoubleHashFlat ByteDoubleHash
open scoped ENNReal

section Generic
variable {Input Value Result : Type} [DecidableEq Input] [Fintype Value] [SampleableType Value]

noncomputable local instance : UniformAnswerMeasure (flatSpec Input Value) :=
  UniformAnswerMeasure.ofFiniteNonempty _

def Collision (log : QueryLog (flatSpec Input Value)) : Prop :=
  ∃ left right value,
    (⟨left, value⟩ : Sigma (flatSpec Input Value)) ∈ log ∧
    (⟨right, value⟩ : Sigma (flatSpec Input Value)) ∈ log ∧ left ≠ right

omit [Fintype Value] in
/-- Uniform interpretation of the ordinary caching handler is the
literal randomOracle handler, including its complete cache state. -/
theorem cached_uniform_run (client : OracleComp (flatSpec Input Value) Result)
    (cache : (flatSpec Input Value).QueryCache) :
    simulateQ uniformSampleImpl ((simulateQ cachingOracle client).run cache) =
      (simulateQ randomOracle client).run cache := by
  rw [QueryImpl.simulateQ_mapStateTBase_run]
  congr 2
  apply QueryImpl.ext
  intro input
  funext current
  change simulateQ uniformSampleImpl ((cachingOracle input).run current) =
    (randomOracle input).run current
  cases found : current input with
  | none =>
    rw [cachingOracle.run_none found, randomOracle.run_eq, found]
    simp only [simulateQ_map, simulateQ_spec_query]
    simp only [uniformSampleImpl_apply, map_eq_bind_pure_comp, Function.comp_def]
  | some value =>
    rw [cachingOracle.run_some found, randomOracle.run_eq, found, simulateQ_pure]

variable [Fintype Input] [SampleableType (Input → Value)]

/-- Full observed return law, not merely an equality of collision bits. -/
theorem cached_table_law (client : OracleComp (flatSpec Input Value) Result) :
    ((simulateQ cachingOracle client).run' ∅) =ᵈ
      (do let table ← $ᵗ (Input → Value)
          pure (evalWithAnswerFn (QueryImpl.ofFn table) client)) := by
  let : MeasurableSpace Result := ⊤
  have interpreted := (uniformSampleImpl.evalDistEq_simulateQ
    ((simulateQ cachingOracle client).run' ∅)).symm
  have same : simulateQ uniformSampleImpl ((simulateQ cachingOracle client).run' ∅) =
      (simulateQ randomOracle client).run' ∅ := by
    simp only [StateT.run'_eq, simulateQ_map, cached_uniform_run]
  rw [same] at interpreted
  exact interpreted.trans (EvalDistEq.of_evalDist_eq
    (evalDist_simulateQ_randomOracle_run'_empty_eq_uniformTable client))

omit [SampleableType Value] [Fintype Value] [Fintype Input] [SampleableType (Input → Value)] in
/-- Every actual logged collision is present in the final same-run cache.
This step supplies query membership rather than postulating it. -/
theorem logged_collision_cached (client : OracleComp (flatSpec Input Value) Result)
    (result : (Result × QueryLog (flatSpec Input Value)) × (flatSpec Input Value).QueryCache)
    (present : result ∈ support ((simulateQ cachingOracle client.withQueryLog).run ∅))
    (collision : Collision result.1.2) : CacheHasCollision result.2 := by
  obtain ⟨left, right, value, first, second, different⟩ := collision
  have stored := (log_entry_in_cache_and_mono client ∅ result present).1
  exact ⟨left, right, value, value, different, stored _ first, stored _ second, HEq.rfl⟩

variable [Inhabited Input]

/-- The tight cached birthday bound applies to collisions in the same
actual full-table execution log, including all repeated query occurrences. -/
theorem deterministic_bound (client : OracleComp (flatSpec Input Value) Result)
    (queries : Nat) (bounded : IsTotalQueryBound client queries) :
    Pr{let table ← $ᵗ (Input → Value)}[Collision (tableQueryLog client table)] ≤
      ((queries * (queries - 1) : Nat) : ℝ≥0∞) / (2 * Fintype.card Value) := by
  have law := (cached_table_law client.withQueryLog).prEvent_eq
    (fun result => Collision result.2)
  simp only [StateT.run'_eq, prEvent_norm, evalWithAnswerFn_withQueryLog] at law
  change Pr{let result ← (simulateQ cachingOracle client.withQueryLog).run ∅}[
    Collision result.1.2] = Pr{let table ← $ᵗ (Input → Value)}[
      Collision (tableQueryLog client table)] at law
  rw [← law]
  refine (prEvent_mono_of_support _ _ _ (fun result present collision =>
    logged_collision_cached client result present collision)).trans ?_
  exact prEvent_cacheCollision_le_birthday_total_tight client.withQueryLog queries
    (by rwa [isTotalQueryBound_withQueryLog_iff]) (fun _ => le_rfl)

/-- Exact independent private-coin compilation preserves the full return
and ordered raw transcript. The tight birthday charge counts raw accesses
only, and therefore includes arbitrary adaptive interleaving of coins. -/
theorem private_bound (client : OracleComp (externalSpec Input Value) Result)
    (queries : Nat) (bounded : IsQueryBoundP client (fun query => query.isRight) queries) :
    Pr{let table ← $ᵗ (Input → Value)
       let result ← simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn table)) client.withQueryLog}[
      Collision (PrivateQueryBound.flatLog result.2)] ≤
        ((queries * (queries - 1) : Nat) : ℝ≥0∞) / (2 * Fintype.card Value) := by
  let event : Result × QueryLog (flatSpec Input Value) → Prop := fun result => Collision result.2
  have replaced :
      (do let table ← $ᵗ (Input → Value)
          let result ← simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn table)) client.withQueryLog
          pure (event (result.1, PrivateQueryBound.flatLog result.2))) =ᵈ
      (do let table ← $ᵗ (Input → Value)
          let tree ← PrivateQueryBound.trees client
          pure (event (PrivateQueryBound.observe table tree))) := by
    apply EvalDistEq.bind_right
    intro table
    have law := (PrivateQueryBound.logged_law client table).symm.map event
    simpa only [Functor.map_map, Function.comp_def, map_eq_bind_pure_comp,
      bind_assoc, pure_bind] using law
  have swapped := OracleComp.EvalDistEq.bind_bind_swap ($ᵗ (Input → Value))
    (PrivateQueryBound.trees client)
    (fun table tree => pure (event (PrivateQueryBound.observe table tree)))
  have equality := (replaced.trans swapped).prEvent_eq id
  simp only [prEvent_norm, id_eq] at equality
  simp only [map_eq_bind_pure_comp, Function.comp_def] at equality
  simp only [map_eq_bind_pure_comp, Function.comp_def]
  change prEvent (do let table ← $ᵗ (Input → Value)
                     let result ← simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn table)) client.withQueryLog
                     pure (event (result.1, PrivateQueryBound.flatLog result.2))) ≤ _
  rw [equality]
  have estimate := prEvent_bind_le_of_forall_le_of_support (PrivateQueryBound.trees client)
    (fun tree => (fun table => event (PrivateQueryBound.observe table tree)) <$> ($ᵗ (Input → Value))) id
    (ε := ((queries * (queries - 1) : Nat) : ℝ≥0∞) / (2 * Fintype.card Value)) (fun tree member => by
      simpa only [prEvent_norm, id_eq, event, PrivateQueryBound.observe] using
        deterministic_bound tree queries (PrivateQueryBound.trees_bound client queries bounded tree member))
  simpa only [prEvent_norm, id_eq] using estimate

end Generic

/-- All bounded byte inputs are retained, including the 32-byte domain.
The collision event has two distinct actual raw inputs in the same log. -/
theorem raw_private_bound {bound : Nat} {Result : Type}
    (client : OracleComp (unifSpec + byteSpec bound) Result)
    (queries : Nat) (bounded : IsQueryBoundP client (fun query => query.isRight) queries) :
    Pr{let table ← $ᵗ (ByteDoubleHash.Input bound → Middle)
       let result ← simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn table)) client.withQueryLog}[
      ObservedCompletion.RawCollision (PrivateQueryBound.flatLog result.2)] ≤
        ((queries * (queries - 1) : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞)) := by
  simpa only [middle_card, Nat.cast_pow, Nat.cast_ofNat, Collision,
    ObservedCompletion.RawCollision] using private_bound client queries bounded

/-- A collision in the finite observed digest closure is charged to a
real raw collision, even when its second receipt was an earlier prequery. -/
theorem history_private_bound {bound : Nat} {Result : Type} (enough : 32 ≤ bound)
    (client : OracleComp (unifSpec + byteSpec bound) Result)
    (queries : Nat) (bounded : IsQueryBoundP client (fun query => query.isRight) queries) :
    Pr{let table ← $ᵗ (ByteDoubleHash.Input bound → Middle)
       let result ← simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn table)) client.withQueryLog}[
      Sighash.ObservedContexts.Collision
        (ObservedCompletion.history enough (PrivateQueryBound.flatLog result.2))] ≤
        ((queries * (queries - 1) : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞)) := by
  refine le_trans ?_ (raw_private_bound client queries bounded)
  refine Introspection.Malleable.CommitReveal.prEvent_bind_mono _ _ _ fun table _ => ?_
  exact prEvent_mono _ _ _ fun result collision =>
    ObservedCompletion.history_collision enough _ collision

/-- The concrete 25 witness plus at most four component completion has
the same collision bound with its proved Q+58 actual raw access budget. -/
theorem completed_history_bound {bound : Nat} {Result : Type} (enough : 32 ≤ bound)
    (requested : Result → List (ByteDoubleHash.Input bound))
    (client : OracleComp (byteSpec bound) Result) (queries : Nat)
    (bounded : IsTotalQueryBound client queries)
    (length : ∀ result, (requested result).length ≤ 29) :
    Pr{let table ← $ᵗ (ByteDoubleHash.Input bound → Middle)}[
      Sighash.ObservedContexts.Collision (ObservedCompletion.history enough
        (tableQueryLog (WitnessLocality.shaComplete enough requested client) table))] ≤
        (((queries + 58) * (queries + 58 - 1) : Nat) : ℝ≥0∞) /
          (2 * (2 ^ 256 : ℝ≥0∞)) := by
  have bound := deterministic_bound (WitnessLocality.shaComplete enough requested client) (queries + 58)
    (ObservedCompletion.raw_budget enough requested client queries bounded length)
  simp only [middle_card, Nat.cast_pow, Nat.cast_ofNat] at bound
  refine le_trans ?_ bound
  exact prEvent_mono _ _ _ fun table collision =>
    ObservedCompletion.history_collision enough _ collision

end PQSBImprove.Security.RawCollisionBound
