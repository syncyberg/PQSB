/- Actual completed raw queries determine a canonical representative
before that canonical input's first answer. The selecting history is a
literal strict prefix, with all three ALL component digests derived there.
The only exceptions are the actual raw prediction/collision events and
the existing selected-input ambiguity. Later SINGLE reads remain explicit.

This deterministic composition does not assert that a chosen coordinate
is the first coordinate of its entire nine-query block, nor apply an
independent-block probability theorem to history-dependent alternatives. -/
import PQSBImprove.Security.CausalByteHistory
import PQSBImprove.Security.ObservedCanonical

namespace PQSBImprove.Security.CausalCanonical
open OracleComp OracleSpec Selection TypedHashChain ByteDoubleHash WitnessLocality
open CausalByteHistory Transaction Sighash

theorem raw_collision_mono {bound : Nat} {before after : QueryLog (byteSpec bound)}
    (included : before ⊆ after) (collision : ObservedCompletion.RawCollision before) :
    ObservedCompletion.RawCollision after := by
  obtain ⟨left, right, value, first, second, different⟩ := collision
  exact ⟨left, right, value, included first, included second, different⟩

/-- Completion provides the canonical receipt and every component
receipt. The first prefix, its consistency, and its all-component coverage
are constructed from those same observations rather than supplied as a
representative-preservation assumption. -/
theorem completed_queries_or_bad {bound : Nat} {Result : Type} (enough : 32 ≤ bound)
    (requested : Result → List (Input bound)) (client : OracleComp (byteSpec bound) Result)
    (source : Input bound → Middle) (algorithms : OracleSoundness.Algorithms)
    (sameSource : ∀ input, source input = algorithms.sha256 (bytes input))
    (context : Sighash.Context) (admissible : Sighash.Context → Prop)
    (valid : context.tx.Serializable) (allowed : admissible context)
    (script : Bytes) (canonical : Input bound)
    (canonicalBytes : bytes canonical = preimage algorithms.hash256 context script 1)
    (canonicalIncluded : canonical ∈ requested (evalWithAnswerFn (QueryImpl.ofFn source) client))
    (bounded : ∀ input ∈ ComponentDependencies.allInputs context.tx, input.length ≤ bound)
    (included : ∀ input (member : input ∈ ComponentDependencies.allInputs context.tx),
      ofBytes input (bounded input member) ∈ requested (evalWithAnswerFn (QueryImpl.ofFn source) client)) :
    ∃ before : QueryLog (splitSpec bound),
      CausalAliases.FirstReceipt (relabel enough (tableQueryLog (shaComplete enough requested client) source))
        (queryEquiv bound enough canonical) (source canonical) before ∧
      ((∀ script hashType, preimage algorithms.hash256 context script hashType =
          ObservedCanonical.query (ObservedCompletion.history enough (unlabel enough before))
            algorithms.hash256 admissible (CanonicalFields.ofContext algorithms.hash256 context) script hashType) ∨
        PastInputPrediction.Prediction bytes (tableQueryLog (shaComplete enough requested client) source) ∨
        ObservedCompletion.RawCollision (tableQueryLog (shaComplete enough requested client) source) ∨
        AlternativeContexts.SelectedDuplicate context) := by
  classical
  let completed := shaComplete enough requested client
  let log := tableQueryLog completed source
  have canonicalReceipt := (ComponentCompletion.completed_receipts enough requested client source canonical canonicalIncluded).1
  obtain ⟨before, first⟩ := first_relabel enough log source
    (ObservedCompletion.raw_receipts completed source) canonical (source canonical) canonicalReceipt
  refine ⟨before, first, ?_⟩
  by_cases predicted : PastInputPrediction.Prediction bytes log
  · exact Or.inr (Or.inl predicted)
  · have covered := completed_all_fields_before enough requested client source algorithms sameSource
      context script canonical canonicalBytes (source canonical) before first bounded included predicted
    have consistent := before_consistent enough completed source algorithms sameSource _ _ before first
    rcases ObservedCanonical.queries_preserved_or_bad
      (ObservedCompletion.history enough (unlabel enough before)) algorithms.hash256 admissible context
      consistent covered valid allowed with preserved | collision | duplicate
    · exact Or.inl preserved
    · exact Or.inr (Or.inr (Or.inl (raw_collision_mono
        (before_prefix enough log _ _ before first).subset
        (ObservedCompletion.history_collision enough _ collision))))
    · exact Or.inr (Or.inr (Or.inr duplicate))

/-- A genuinely fixed selected index removes the duplicate-selection
alternative through the proved context reconstruction theorem. Choosing
this index after observing the block is not justified by this statement. -/
theorem completed_queries_or_bad_at_index {bound : Nat} {Result : Type} (enough : 32 ≤ bound)
    (requested : Result → List (Input bound)) (client : OracleComp (byteSpec bound) Result)
    (source : Input bound → Middle) (algorithms : OracleSoundness.Algorithms)
    (sameSource : ∀ input, source input = algorithms.sha256 (bytes input))
    (context : Sighash.Context) (admissible : Sighash.Context → Prop) (index : Nat)
    (fixed : ∀ context, admissible context → context.inputIndex.val = index)
    (valid : context.tx.Serializable) (allowed : admissible context)
    (script : Bytes) (canonical : Input bound)
    (canonicalBytes : bytes canonical = preimage algorithms.hash256 context script 1)
    (canonicalIncluded : canonical ∈ requested (evalWithAnswerFn (QueryImpl.ofFn source) client))
    (bounded : ∀ input ∈ ComponentDependencies.allInputs context.tx, input.length ≤ bound)
    (included : ∀ input (member : input ∈ ComponentDependencies.allInputs context.tx),
      ofBytes input (bounded input member) ∈ requested (evalWithAnswerFn (QueryImpl.ofFn source) client)) :
    ∃ before : QueryLog (splitSpec bound),
      CausalAliases.FirstReceipt (relabel enough (tableQueryLog (shaComplete enough requested client) source))
        (queryEquiv bound enough canonical) (source canonical) before ∧
      ((∀ script hashType, preimage algorithms.hash256 context script hashType =
          ObservedCanonical.query (ObservedCompletion.history enough (unlabel enough before))
            algorithms.hash256 admissible (CanonicalFields.ofContext algorithms.hash256 context) script hashType) ∨
        PastInputPrediction.Prediction bytes (tableQueryLog (shaComplete enough requested client) source) ∨
        ObservedCompletion.RawCollision (tableQueryLog (shaComplete enough requested client) source)) := by
  classical
  let completed := shaComplete enough requested client
  let log := tableQueryLog completed source
  have canonicalReceipt := (ComponentCompletion.completed_receipts enough requested client source canonical canonicalIncluded).1
  obtain ⟨before, first⟩ := first_relabel enough log source
    (ObservedCompletion.raw_receipts completed source) canonical (source canonical) canonicalReceipt
  refine ⟨before, first, ?_⟩
  by_cases predicted : PastInputPrediction.Prediction bytes log
  · exact Or.inr (Or.inl predicted)
  · have covered := completed_all_fields_before enough requested client source algorithms sameSource
      context script canonical canonicalBytes (source canonical) before first bounded included predicted
    have consistent := before_consistent enough completed source algorithms sameSource _ _ before first
    rcases ObservedCanonical.queries_preserved_or_collision_at_index
      (ObservedCompletion.history enough (unlabel enough before)) algorithms.hash256 admissible index fixed context
      consistent covered valid allowed with preserved | collision
    · exact Or.inl preserved
    · exact Or.inr (Or.inr (raw_collision_mono
        (before_prefix enough log _ _ before first).subset
        (ObservedCompletion.history_collision enough _ collision)))

end PQSBImprove.Security.CausalCanonical
