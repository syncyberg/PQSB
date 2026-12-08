/- Transfer an actual finite raw SHA-table experiment to independently
sampled private/flat tables, retaining the original result, ordered raw log
and a good final cache. Only actual raw calls enter the coupling loss.
Causal prediction/collision exceptions are charged in the original raw game,
not assumed independent after conditioning on setup or signing. -/
import PQSBImprove.Security.GeneratedSetup
import PQSBImprove.Security.CausalBadBound

namespace PQSBImprove.Security.RawTableReduction
open OracleComp OracleSpec TypedHashChain ByteDoubleHash LazyDoubleHash DeferredPrivateTables
open scoped ENNReal Classical

variable {bound : Nat} {Result : Type}

noncomputable local instance innerSampler : SampleableType (Middle → Middle) := instSampleableTypePiFintype

abbrev Observation (bound : Nat) (Result : Type) := Result × QueryLog (byteSpec bound)

noncomputable def birthday (queries : Nat) : ℝ≥0∞ :=
  ((queries * (queries - 1) : Nat) : ℝ≥0∞) / (2 * (2 ^ 256 : ℝ≥0∞))

/-- Logging precedes relabeling, so the result retains literal raw byte
queries and responses, rather than a reconstructed split-domain log. -/
noncomputable def independent (enough : 32 ≤ bound) (client : OracleComp (byteSpec bound) Result) :
    ProbComp (Observation bound Result × Cache (Outside32 bound) Middle) := do
  let alpha ← $ᵗ (Outside32 bound → Middle)
  let beta ← $ᵗ (Middle → Middle)
  let flat ← $ᵗ (Outside32 bound → Middle)
  pure ((simulateQ (answer alpha beta flat) (compile bound enough client.withQueryLog)).run (empty _ _))

/-- Exact three-table factorization, including failed executions. -/
theorem independent_law (enough : 32 ≤ bound) (client : OracleComp (byteSpec bound) Result) :
    (simulateQ ideal (compile bound enough client.withQueryLog)).run (empty _ _) =ᵈ
      independent enough client := by
  have first := LazyDoubleHashFlat.uniform_flat_law (compile bound enough client.withQueryLog)
  have tables :
      (simulateQ ideal (compile bound enough client.withQueryLog)).run (empty _ _) =ᵈ
      (do let flat ← $ᵗ (Outside32 bound → Middle)
          let alpha ← $ᵗ (Outside32 bound → Middle)
          let beta ← $ᵗ (Middle → Middle)
          pure ((simulateQ (answer alpha beta flat) (compile bound enough client.withQueryLog)).run (empty _ _))) := by
    refine first.trans ?_
    apply EvalDistEq.bind_right
    intro flat
    rw [LazyDoubleHashFlat.program, FlatAgreement.fixed_run]
    exact tables_law flat _
  refine tables.trans ?_
  refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
  apply EvalDistEq.bind_right
  intro alpha
  exact EvalDistEq.bind_bind_swap _ _ _

/-- The real-to-ideal coupling keeps the good-cache condition in the useful
branch, paying the birthday loss once rather than counting failures twice. -/
theorem split_good_bound_generic {Domain Range Value : Type}
    [DecidableEq Domain] [DecidableEq Range] [Fintype Range] [SampleableType Range]
    (client : OracleComp (spec Domain Range) Value)
    (queries : Nat) (bounded : IsTotalQueryBound client queries) (event : Value → Prop) :
    Pr{let result ← (simulateQ real client).run (empty Domain Range)}[event result.1] ≤
      Pr{let result ← (simulateQ ideal client).run (empty Domain Range)}[
        event result.1 ∧ result.2.failed = false] + ((queries * (queries - 1) : Nat) : ℝ≥0∞) / (2 * Fintype.card Range) := by
  have dominated := ideal_dominated.prEvent_simulateQ_run_le_map_or_bad
    ideal_invariant ideal_failed client (empty Domain Range)
    (empty_invariant Domain Range) (fun result => event result.1)
  have cover : Pr{let result ← (simulateQ real client).run (empty Domain Range)}[event result.1] ≤
      Pr{let result ← (simulateQ ideal client).run (empty Domain Range)}[
        event result.1 ∨ result.2.failed = true] := by
    simpa only [id_eq, Prod.mk.eta] using dominated
  have inclusion := prEvent_mono ((simulateQ ideal client).run (empty Domain Range))
    (fun result => event result.1 ∨ result.2.failed = true)
    (fun result => (event result.1 ∧ result.2.failed = false) ∨ result.2.failed = true) (by
      rintro result (occurs | failed)
      · by_cases failed : result.2.failed = true
        · exact Or.inr failed
        · exact Or.inl ⟨occurs, Bool.eq_false_of_not_eq_true failed⟩
      · exact Or.inr failed)
  have union := (cover.trans inclusion).trans (prEvent_or_le _ _ _)
  exact union.trans (add_le_add le_rfl (LazyDoubleHashBounds.ideal_failure_bound client queries bounded))

theorem split_good_bound {Value : Type} (client : OracleComp (splitSpec bound) Value)
    (queries : Nat) (bounded : IsTotalQueryBound client queries) (event : Value → Prop) :
    Pr{let result ← (simulateQ real client).run (empty (Outside32 bound) Middle)}[event result.1] ≤
      Pr{let result ← (simulateQ ideal client).run (empty (Outside32 bound) Middle)}[
        event result.1 ∧ result.2.failed = false] + birthday queries := by
  simpa only [birthday, middle_card, Nat.cast_pow, Nat.cast_ofNat] using
    split_good_bound_generic client queries bounded event

/-- Exact full-table observation law followed by the good-cache coupling.
Arbitrary events can inspect the complete original result and raw log. -/
theorem deterministic_good_bound (enough : 32 ≤ bound) (client : OracleComp (byteSpec bound) Result)
    (queries : Nat) (bounded : IsTotalQueryBound client queries)
    (event : Observation bound Result → Prop) :
    Pr{let table ← $ᵗ (Input bound → Middle)}[event (PrivateQueryBound.observe table client)] ≤
      Pr{let result ← independent enough client}[event result.1 ∧ result.2.failed = false] + birthday queries := by
  let : MeasurableSpace (Observation bound Result) := ⊤
  have observed := (EvalDistEq.of_evalDist_eq
    (evalDist_simulateQ_randomOracle_run'_empty_eq_uniformTable client.withQueryLog)).prEvent_eq event
  simp only [prEvent_norm, evalWithAnswerFn_withQueryLog] at observed
  change Pr{let result ← (simulateQ randomOracle client.withQueryLog).run' ∅}[event result] =
    Pr{let table ← $ᵗ (Input bound → Middle)}[event (PrivateQueryBound.observe table client)] at observed
  rw [← observed, ← random_return_eq bound enough client.withQueryLog]
  have realLaw := real_return_eq (compile bound enough client.withQueryLog) (empty (Outside32 bound) Middle)
  rw [raw_empty] at realLaw
  rw [← realLaw, StateT.run'_eq, prEvent_map]
  have estimate := split_good_bound (compile bound enough client.withQueryLog) queries
    (compile_budget bound enough client.withQueryLog queries
      (by rwa [isTotalQueryBound_withQueryLog_iff])) event
  rw [(independent_law enough client).prEvent_eq] at estimate
  exact estimate

/-- Prediction and raw collision are removed before changing the oracle law,
so no event independence or fixed-background assumption is introduced. -/
theorem deterministic_causal_bound (enough : 32 ≤ bound) (client : OracleComp (byteSpec bound) Result)
    (queries : Nat) (bounded : IsTotalQueryBound client queries)
    (event : Observation bound Result → Prop) :
    Pr{let table ← $ᵗ (Input bound → Middle)}[event (PrivateQueryBound.observe table client)] ≤
      Pr{let result ← independent enough client}[
        event result.1 ∧ ¬ CausalBadBound.Bad result.1.2 ∧ result.2.failed = false] +
        birthday queries + CausalBadBound.charge bound queries := by
  let game := do
    let table ← $ᵗ (Input bound → Middle)
    pure (PrivateQueryBound.observe table client)
  have split := prEvent_mono game event
    (fun result => (event result ∧ ¬ CausalBadBound.Bad result.2) ∨ CausalBadBound.Bad result.2)
    (fun result occurs => by by_cases bad : CausalBadBound.Bad result.2 <;> simp_all)
  have union := split.trans (prEvent_or_le _ _ _)
  simp only [game, prEvent_norm, PrivateQueryBound.observe] at union
  have good := deterministic_good_bound enough client queries bounded
    (fun result => event result ∧ ¬ CausalBadBound.Bad result.2)
  simp only [and_assoc] at good
  exact union.trans (add_le_add good (CausalBadBound.deterministic_bound client queries bounded))

end PQSBImprove.Security.RawTableReduction
