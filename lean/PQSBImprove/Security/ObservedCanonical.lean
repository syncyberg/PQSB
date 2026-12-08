/- Canonical counting with representatives selected from finite observed
component receipts. The representative is fixed by history and opaque fields;
only the subsequent alternative-mode component reads use the current hash.
Both collision inputs are present in the history. This is a deterministic
bridge; causal-prefix extraction and the adaptive probability game remain
separate, and selected-input ambiguity is retained explicitly. -/
import PQSBImprove.Security.CanonicalHit
import PQSBImprove.Sighash.ObservedContexts

namespace PQSBImprove.Security.ObservedCanonical
open Selection Segwit Encoding ECDSA Sighash CanonicalFields
open Transaction OracleDisclosure FixedQueries Curve.DigestSampling
open WitnessLocality OracleComp OracleSpec TypedHashChain

/-- The canonical mode always uses the opaque label. Other modes use a
history-selected context and the actual component hash. -/
noncomputable def query (history : ObservedContexts.History) (hash : Hash256)
    (admissible : Sighash.Context → Prop) (fields : Fields) (script : Bytes) (hashType : UInt8) : Bytes := by
  classical
  exact if hashType = 1 then message fields script hashType
    else if realized : ObservedContexts.Realized history admissible fields then
      preimage hash (ObservedContexts.representative history admissible fields realized) script hashType
    else message fields script hashType

@[simp] theorem query_all (history : ObservedContexts.History) (hash : Hash256)
    (admissible : Sighash.Context → Prop) (fields : Fields) (script : Bytes) :
    query history hash admissible fields script 1 = message fields script 1 := by
  simp only [query, ite_true]

theorem query_length (history : ObservedContexts.History) (hash : Hash256)
    (admissible : Sighash.Context → Prop) (fields : Fields) (script : Bytes) (hashType : UInt8) :
    (query history hash admissible fields script hashType).length =
      156 + compactWidth script.length + script.length := by
  classical
  unfold query
  split
  · exact message_length _ _ _
  · split
    · exact preimage_length _ _ _ _
    · exact message_length _ _ _

theorem query_ne_canonical (history : ObservedContexts.History) (hash : Hash256)
    (admissible : Sighash.Context → Prop) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fields canonical : Fields) (script : Bytes) (gate : Fin 9) {hashType : UInt8}
    (notAll : hashType ≠ 1) :
    query history hash admissible fields script hashType ≠ block pool first pub canonical gate := by
  classical
  rw [query, ite_eq_right notAll]
  split
  · exact Ne.symm (block_ne_actual_other pool first pub canonical gate hash _ script notAll)
  · exact Ne.symm (block_ne_other pool first pub canonical fields gate script notAll)

/-- Fixing history fixes the selected context. Changes to other hash cells
cannot affect its messages; the actual selected component reads are explicit. -/
theorem query_locality (history : ObservedContexts.History) (left right : Hash256)
    (admissible : Sighash.Context → Prop) (fields : Fields)
    (agree : ∀ realized : ObservedContexts.Realized history admissible fields,
      ComponentDependencies.Agree left right
        (ObservedContexts.representative history admissible fields realized))
    (script : Bytes) (hashType : UInt8) :
    query history left admissible fields script hashType =
      query history right admissible fields script hashType := by
  classical
  unfold query
  split
  · rfl
  · split
    next realized => exact ComponentDependencies.preimage_eq (agree realized) script hashType
    next absent => rfl

/-- Only the three ALL components need be in the selecting history. The
actual SINGLE component remains an explicit later hash read if needed. -/
theorem queries_preserved_or_bad (history : ObservedContexts.History) (hash : Hash256)
    (admissible : Sighash.Context → Prop) (context : Sighash.Context)
    (consistent : ObservedContexts.Consistent hash history)
    (covered : ObservedContexts.CoversAll history context)
    (valid : context.tx.Serializable) (allowed : admissible context) :
    (∀ script hashType, preimage hash context script hashType =
      query history hash admissible (ofContext hash context) script hashType) ∨
      ObservedContexts.Collision history ∨ AlternativeContexts.SelectedDuplicate context := by
  rcases ObservedContexts.context_eq_or_logged_collision admissible context consistent covered valid allowed with
    equal | collision | duplicate
  · left
    intro script hashType
    by_cases all : hashType = 1
    · subst hashType
      exact (query_all history hash admissible (ofContext hash context) script).symm
    · have realized := ObservedContexts.actual_realized admissible context consistent covered valid allowed
      rw [query, ite_eq_right all, dite_eq_left realized, ← equal]
  · exact Or.inr (Or.inl collision)
  · exact Or.inr (Or.inr duplicate)

theorem queries_preserved_or_collision_at_index (history : ObservedContexts.History) (hash : Hash256)
    (admissible : Sighash.Context → Prop) (index : Nat)
    (fixed : ∀ context, admissible context → context.inputIndex.val = index)
    (context : Sighash.Context) (consistent : ObservedContexts.Consistent hash history)
    (covered : ObservedContexts.CoversAll history context)
    (valid : context.tx.Serializable) (allowed : admissible context) :
    (∀ script hashType, preimage hash context script hashType =
      query history hash admissible (ofContext hash context) script hashType) ∨
      ObservedContexts.Collision history := by
  rcases ObservedContexts.context_eq_or_logged_collision_at_index admissible index fixed context
    consistent covered valid allowed with equal | collision
  · left
    intro script hashType
    by_cases all : hashType = 1
    · subst hashType
      exact (query_all history hash admissible (ofContext hash context) script).symm
    · have realized := ObservedContexts.actual_realized admissible context consistent covered valid allowed
      rw [query, ite_eq_right all, dite_eq_left realized, ← equal]
  · exact Or.inr collision

noncomputable def alternatives (history : ObservedContexts.History) (hash : Hash256)
    (admissible : Sighash.Context → Prop) (pool : Bytecode.CommitmentPool) (first : Nat)
    (pub : Bytes) (target : Bytes → Word) : AdaptiveBlocks.Alternatives Fields := fun fields request =>
  target (query history hash admissible fields (actualGateContext pool first pub request.val.1) request.val.2)

theorem combined_query (history : ObservedContexts.History) (hash : Hash256)
    (admissible : Sighash.Context → Prop) (pool : Bytecode.CommitmentPool) (first : Nat)
    (pub : Bytes) (target : Bytes → Word) (fields : Fields) (request : Query) :
    combine (alternatives history hash admissible pool first pub target fields)
      (CanonicalHit.answers pool first pub target fields) request =
      target (query history hash admissible fields (actualGateContext pool first pub request.1) request.2) := by
  by_cases all : request.2 = 1
  · simp only [combine, all, ↓reduceDIte, query_all, CanonicalHit.answers, block]
  · simp only [combine, all, ↓reduceDIte, alternatives]

def Hit (history : ObservedContexts.History) (algorithms : OracleSoundness.Algorithms)
    (admissible : Sighash.Context → Prop) (context : Sighash.Context)
    (references : Fin 113 → ReferenceOpening) {first : Nat}
    (supported : first ∈ [55, 56, 57, 58]) (pub : Bytes)
    (openings tags : Finset (Fin 113)) (target : Bytes → Word) : Prop :=
  AdaptiveBlocks.Hit (fun _ => countingParameters references supported openings tags)
    (alternatives history algorithms.hash256 admissible (referencePool algorithms.scriptHash references)
      first pub target) (ofContext algorithms.hash256 context)
    (CanonicalHit.answers (referencePool algorithms.scriptHash references) first pub target)

attribute [local irreducible] PQSB.pairsD Curve.affineFiber Curve.reducedFiber Curve.curveData
  PQSB.tagArrangementCount PQSB.arrNum PQSB.IsTagArrangement PQSB.RelaxedAccepts

private theorem combined_counted_iff (history : ObservedContexts.History)
    (algorithms : OracleSoundness.Algorithms) (admissible : Sighash.Context → Prop)
    (context : Sighash.Context) (references : Fin 113 → ReferenceOpening) {first : Nat}
    (supported : first ∈ [55, 56, 57, 58]) (pub : Bytes)
    (openings tags : Finset (Fin 113)) (target : Bytes → Word) :
    combine (alternatives history algorithms.hash256 admissible (referencePool algorithms.scriptHash references)
      first pub target (ofContext algorithms.hash256 context))
      (CanonicalHit.answers (referencePool algorithms.scriptHash references) first pub target
        (ofContext algorithms.hash256 context)) ∈ successes (queryEvents references first openings tags) ↔
      Hit history algorithms admissible context references supported pub openings tags target := by
  simp only [successes, Finset.mem_filter, Finset.mem_univ, true_and,
    allAnswers_combine, alternativeAnswers_combine]
  rfl

attribute [local irreducible] successes queryEvents

/-- Same complete finite counting event, with only logged collisions and
the selected-input ambiguity left by history-based context replacement. -/
theorem counted_or_bad (history : ObservedContexts.History) (algorithms : OracleSoundness.Algorithms)
    (admissible : Sighash.Context → Prop) (context : Sighash.Context)
    (consistent : ObservedContexts.Consistent algorithms.hash256 history)
    (covered : ObservedContexts.CoversAll history context)
    (valid : context.tx.Serializable) (allowed : admissible context)
    (references : Fin 113 → ReferenceOpening) {first : Nat}
    (supported : first ∈ [55, 56, 57, 58]) (pub : Bytes)
    (openings tags : Finset (Fin 113)) (target : Bytes → Word)
    (counted : (fun request : Query => target (queryBytes algorithms.hash256 context
      (referencePool algorithms.scriptHash references) first pub request)) ∈
        successes (queryEvents references first openings tags)) :
    Hit history algorithms admissible context references supported pub openings tags target ∨
      ObservedContexts.Collision history ∨ AlternativeContexts.SelectedDuplicate context := by
  rcases queries_preserved_or_bad history algorithms.hash256 admissible context consistent covered valid allowed with
    preserved | collision | duplicate
  · left
    apply (combined_counted_iff history algorithms admissible context references supported pub openings tags target).mp
    have tables : (fun request : Query => target (queryBytes algorithms.hash256 context
        (referencePool algorithms.scriptHash references) first pub request)) =
        combine (alternatives history algorithms.hash256 admissible (referencePool algorithms.scriptHash references)
          first pub target (ofContext algorithms.hash256 context))
          (CanonicalHit.answers (referencePool algorithms.scriptHash references) first pub target
            (ofContext algorithms.hash256 context)) := by
      funext request
      rw [combined_query]
      exact congrArg target (preserved _ _)
    rwa [← tables]
  · exact Or.inr (Or.inl collision)
  · exact Or.inr (Or.inr duplicate)

theorem trace_hit_or_bad (history : ObservedContexts.History) (algorithms : OracleSoundness.Algorithms)
    (admissible : Sighash.Context → Prop) (context : Sighash.Context)
    (consistent : ObservedContexts.Consistent algorithms.hash256 history)
    (covered : ObservedContexts.CoversAll history context)
    (valid : context.tx.Serializable) (allowed : admissible context)
    (references : Fin 113 → ReferenceOpening) {first : Nat}
    (supported : first ∈ [55, 56, 57, 58]) (pub : Bytes)
    (trace : WitnessTrace) (openingIndices : Fin 8 → Fin 113) (tagIndices : Fin 3 → Fin 113)
    (openings tags : Finset (Fin 113)) (target : Bytes → Word)
    (accepted : PQSB.TagAccepts 113 openingIndices tagIndices)
    (checks : ECVGates (algorithms.environment context) (encode (finalCode pub))
      (limits first) (fullBytes (referencePool algorithms.scriptHash references) first pub) trace.frames)
    (origins : OpeningReferencesAt references trace.frames openingIndices)
    (disclosed : DisclosedIndices openings tags openingIndices tagIndices)
    (same : ∀ input ∈ byteQueries algorithms context references first pub trace,
      digestWord algorithms input = target input) :
    Hit history algorithms admissible context references supported pub openings tags target ∨
      ObservedContexts.Collision history ∨ AlternativeContexts.SelectedDuplicate context :=
  counted_or_bad history algorithms admissible context consistent covered valid allowed
    references supported pub openings tags target
    (counted_locality algorithms context references first pub trace openingIndices tagIndices openings tags _
      accepted checks origins disclosed (bytes_agree algorithms context references first pub trace target same))

/-- Fixed-index callers retain only actual recorded collision witnesses.
Using this for an adaptively chosen index still requires the surrounding
game to account for that choice. -/
theorem counted_or_collision_at_index (history : ObservedContexts.History)
    (algorithms : OracleSoundness.Algorithms) (admissible : Sighash.Context → Prop) (index : Nat)
    (fixed : ∀ context, admissible context → context.inputIndex.val = index)
    (context : Sighash.Context) (consistent : ObservedContexts.Consistent algorithms.hash256 history)
    (covered : ObservedContexts.CoversAll history context)
    (valid : context.tx.Serializable) (allowed : admissible context)
    (references : Fin 113 → ReferenceOpening) {first : Nat}
    (supported : first ∈ [55, 56, 57, 58]) (pub : Bytes)
    (openings tags : Finset (Fin 113)) (target : Bytes → Word)
    (counted : (fun request : Query => target (queryBytes algorithms.hash256 context
      (referencePool algorithms.scriptHash references) first pub request)) ∈
        successes (queryEvents references first openings tags)) :
    Hit history algorithms admissible context references supported pub openings tags target ∨
      ObservedContexts.Collision history := by
  rcases queries_preserved_or_collision_at_index history algorithms.hash256 admissible index fixed context
    consistent covered valid allowed with preserved | collision
  · left
    apply (combined_counted_iff history algorithms admissible context references supported pub openings tags target).mp
    have tables : (fun request : Query => target (queryBytes algorithms.hash256 context
        (referencePool algorithms.scriptHash references) first pub request)) =
        combine (alternatives history algorithms.hash256 admissible (referencePool algorithms.scriptHash references)
          first pub target (ofContext algorithms.hash256 context))
          (CanonicalHit.answers (referencePool algorithms.scriptHash references) first pub target
            (ofContext algorithms.hash256 context)) := by
      funext request
      rw [combined_query]
      exact congrArg target (preserved _ _)
    rwa [← tables]
  · exact Or.inr collision

end PQSBImprove.Security.ObservedCanonical
