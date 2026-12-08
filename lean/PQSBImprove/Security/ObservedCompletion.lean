/- Finite digest histories extracted from actual raw SHA receipt logs.
Every derived digest pairs a recorded first answer with a recorded query
at that answer's exact 32-byte encoding. An earlier raw prequery may supply
the second receipt; no fresh-query or chronological digest-call claim is
made. Consistency is derived from the actual source execution, and a
collision in this history exposes two distinct raw inputs with equal
recorded SHA replies in that same log.

Completion retains the original result and requests the 25 witness
digests plus all at most four mode-dependent transaction components.
Exactly 32-byte components remain two raw accesses, not flat oracle cells.
No causal-prefix selection, probability, or concrete SHA security is
asserted by these deterministic receipt statements. -/
import PQSBImprove.Security.ComponentCompletion
import PQSBImprove.Sighash.ObservedContexts

namespace PQSBImprove.Security.ObservedCompletion
open Selection Segwit Transaction TypedHashChain ByteDoubleHash WitnessLocality FlatAgreement
open OracleComp OracleSpec Sighash Sighash.ComponentDependencies

/-- Finite closure of known two-step digests. Both entries come from the
supplied log, including repeated inputs and raw prequeries. -/
def history {bound : Nat} (enough : 32 ≤ bound) (log : QueryLog (byteSpec bound)) : ObservedContexts.History :=
  log.flatMap fun first => log.filterMap fun second =>
    if second.1 = encoded enough first.2 then some (bytes first.1, second.2) else none

theorem history_member_iff {bound : Nat} (enough : 32 ≤ bound)
    (log : QueryLog (byteSpec bound)) (input : Bytes) (value : Middle) :
    (input, value) ∈ history enough log ↔
      ∃ outer middle, bytes outer = input ∧
        (⟨outer, middle⟩ : Sigma (byteSpec bound)) ∈ log ∧
        (⟨encoded enough middle, value⟩ : Sigma (byteSpec bound)) ∈ log := by
  simp only [history, List.mem_flatMap, List.mem_filterMap]
  constructor
  · rintro ⟨⟨outer, middle⟩, first, ⟨address, answer⟩, second, derived⟩
    split at derived
    next same =>
      have pair := Option.some.inj derived
      have output := congrArg Prod.snd pair
      change address = encoded enough middle at same
      change answer = value at output
      subst address
      subst answer
      exact ⟨outer, middle, congrArg Prod.fst pair, first, second⟩
    next different => cases derived
  · rintro ⟨outer, middle, rfl, first, second⟩
    exact ⟨⟨outer, middle⟩, first, ⟨encoded enough middle, value⟩, second, by simp⟩

/-- Actual table execution records the reply of that same table at every
raw input. No separate transcript-consistency premise is needed. -/
theorem raw_receipts {bound : Nat} {Result : Type}
    (client : OracleComp (byteSpec bound) Result) (source : Input bound → Middle)
    (entry : Sigma (byteSpec bound)) (member : entry ∈ tableQueryLog client source) :
    source entry.1 = entry.2 := by
  induction client using OracleComp.inductionOn with
  | pure result => simp only [tableQueryLog_pure, List.not_mem_nil] at member
  | query_bind input next ih =>
    rw [tableQueryLog_query_bind] at member
    rcases List.mem_cons.mp member with equal | later
    · subst entry
      rfl
    · exact ih (source input) later

theorem history_consistent {bound : Nat} {Result : Type} (enough : 32 ≤ bound)
    (client : OracleComp (byteSpec bound) Result) (source : Input bound → Middle)
    (algorithms : OracleSoundness.Algorithms)
    (sameSource : ∀ input, source input = algorithms.sha256 (bytes input)) :
    ObservedContexts.Consistent algorithms.hash256 (history enough (tableQueryLog client source)) := by
  rintro ⟨input, value⟩ member
  obtain ⟨outer, middle, sameInput, first, second⟩ :=
    (history_member_iff enough _ input value).mp member
  have firstReply := raw_receipts client source _ first
  have secondReply := raw_receipts client source _ second
  rw [sameSource, sameInput] at firstReply
  rw [sameSource, bytes_encoded] at secondReply
  change algorithms.sha256 (List.ofFn (algorithms.sha256 input)) = value
  rw [firstReply]
  exact secondReply

/-- A raw SHA collision includes both actual query receipts, not merely
an abstract equality between outputs at unqueried inputs. -/
def RawCollision {bound : Nat} (log : QueryLog (byteSpec bound)) : Prop :=
  ∃ left right value,
    (⟨left, value⟩ : Sigma (byteSpec bound)) ∈ log ∧
    (⟨right, value⟩ : Sigma (byteSpec bound)) ∈ log ∧ left ≠ right

theorem history_collision {bound : Nat} (enough : 32 ≤ bound)
    (log : QueryLog (byteSpec bound)) (collision : ObservedContexts.Collision (history enough log)) :
    RawCollision log := by
  obtain ⟨left, right, value, leftMember, rightMember, different⟩ := collision
  obtain ⟨leftInput, leftMiddle, leftBytes, leftFirst, leftSecond⟩ :=
    (history_member_iff enough log left value).mp leftMember
  obtain ⟨rightInput, rightMiddle, rightBytes, rightFirst, rightSecond⟩ :=
    (history_member_iff enough log right value).mp rightMember
  by_cases same : leftMiddle = rightMiddle
  · subst rightMiddle
    exact ⟨leftInput, rightInput, leftMiddle, leftFirst, rightFirst, fun inputs =>
      different (leftBytes.symm.trans ((congrArg bytes inputs).trans rightBytes))⟩
  · refine ⟨encoded enough leftMiddle, encoded enough rightMiddle, value, leftSecond, rightSecond, ?_⟩
    intro equal
    have := congrArg (queryEquiv bound enough) equal
    simp only [queryEquiv_encoded, Sum.inr.injEq] at this
    exact same this

/-- Extending a receipt history cannot remove a known digest. This uses
only receipt inclusion, so it also applies to actual chronological prefixes. -/
theorem history_mono {bound : Nat} (enough : 32 ≤ bound)
    {before after : QueryLog (byteSpec bound)} (included : before ⊆ after) :
    history enough before ⊆ history enough after := by
  rintro ⟨input, value⟩ member
  obtain ⟨outer, middle, bytesEq, first, second⟩ := (history_member_iff enough before input value).mp member
  exact (history_member_iff enough after input value).mpr
    ⟨outer, middle, bytesEq, included first, included second⟩

theorem history_prefix {bound : Nat} (enough : 32 ≤ bound)
    {before after : QueryLog (byteSpec bound)} (initial : before <+: after) :
    history enough before ⊆ history enough after :=
  history_mono enough initial.subset

theorem sublog_consistent {bound : Nat} {Result : Type} (enough : 32 ≤ bound)
    (client : OracleComp (byteSpec bound) Result) (source : Input bound → Middle)
    (algorithms : OracleSoundness.Algorithms)
    (sameSource : ∀ input, source input = algorithms.sha256 (bytes input))
    (log : QueryLog (byteSpec bound)) (included : log ⊆ tableQueryLog client source) :
    ObservedContexts.Consistent algorithms.hash256 (history enough log) :=
  fun entry member => history_consistent enough client source algorithms sameSource entry
    (history_mono enough included member)

/-- Knowability at a prefix means both actual raw replies are already
present. The definition never reads a future table value. -/
def KnownAt {bound : Nat} (enough : 32 ≤ bound) (log : QueryLog (byteSpec bound))
    (position : Nat) (input : Bytes) : Prop :=
  ObservedContexts.Known (history enough (log.take position)) input

theorem knownAt_iff {bound : Nat} (enough : 32 ≤ bound)
    (log : QueryLog (byteSpec bound)) (position : Nat) (input : Bytes) :
    KnownAt enough log position input ↔
      ∃ outer middle value, bytes outer = input ∧
        (⟨outer, middle⟩ : Sigma (byteSpec bound)) ∈ log.take position ∧
        (⟨encoded enough middle, value⟩ : Sigma (byteSpec bound)) ∈ log.take position := by
  constructor
  · rintro ⟨value, member⟩
    obtain ⟨outer, middle, bytesEq, first, second⟩ := (history_member_iff enough _ _ _).mp member
    exact ⟨outer, middle, value, bytesEq, first, second⟩
  · rintro ⟨outer, middle, value, bytesEq, first, second⟩
    exact ⟨value, (history_member_iff enough _ _ _).mpr ⟨outer, middle, bytesEq, first, second⟩⟩

theorem knownAt_mono {bound : Nat} (enough : 32 ≤ bound)
    (log : QueryLog (byteSpec bound)) {before after : Nat} (ordered : before ≤ after)
    (input : Bytes) (known : KnownAt enough log before input) : KnownAt enough log after input := by
  obtain ⟨value, member⟩ := known
  exact ⟨value, history_mono enough (List.take_subset_take_left log ordered) member⟩

/-- The original 25 witness digest requests and all three ALL plus the
optional selected SINGLE serialization are retained with their exact bytes. -/
def requests {bound : Nat} (algorithms : OracleSoundness.Algorithms) (context : Sighash.Context)
    (references : Fin 113 → ReferenceOpening) (first : Nat) (pub : Bytes) (trace : WitnessTrace)
    (witnessBound : ∀ input ∈ byteQueries algorithms context references first pub trace, input.length ≤ bound)
    (componentBound : ∀ input ∈ inputs context, input.length ≤ bound) : List (Input bound) :=
  ComponentCompletion.boundedInputs (byteQueries algorithms context references first pub trace) witnessBound ++
    ComponentCompletion.boundedInputs (inputs context) componentBound

theorem requests_length {bound : Nat} (algorithms : OracleSoundness.Algorithms) (context : Sighash.Context)
    (references : Fin 113 → ReferenceOpening) (first : Nat) (pub : Bytes) (trace : WitnessTrace)
    (witnessBound : ∀ input ∈ byteQueries algorithms context references first pub trace, input.length ≤ bound)
    (componentBound : ∀ input ∈ inputs context, input.length ≤ bound) :
    (requests algorithms context references first pub trace witnessBound componentBound).length ≤ 29 := by
  simp only [requests, List.length_append, ComponentCompletion.boundedInputs_length,
    byteQueries_length]
  have := inputs_length context
  omega

theorem requests_component {bound : Nat} (algorithms : OracleSoundness.Algorithms) (context : Sighash.Context)
    (references : Fin 113 → ReferenceOpening) (first : Nat) (pub : Bytes) (trace : WitnessTrace)
    (witnessBound : ∀ input ∈ byteQueries algorithms context references first pub trace, input.length ≤ bound)
    (componentBound : ∀ input ∈ inputs context, input.length ≤ bound)
    (input : Bytes) (member : input ∈ inputs context) :
    ofBytes input (componentBound input member) ∈
      requests algorithms context references first pub trace witnessBound componentBound :=
  List.mem_append_right _ (ComponentCompletion.boundedInputs_mem _ componentBound input member _)

/-- Exactly the real two-call route is charged for every listed digest,
including components whose original byte input already has length 32. -/
theorem raw_budget {bound : Nat} {Result : Type} (enough : 32 ≤ bound)
    (requested : Result → List (Input bound)) (client : OracleComp (byteSpec bound) Result)
    (queries : Nat) (bounded : IsTotalQueryBound client queries)
    (length : ∀ result, (requested result).length ≤ 29) :
    IsTotalQueryBound (shaComplete enough requested client) (queries + 58) :=
  ComponentCompletion.completion_bound enough requested client queries 29 bounded length

/-- Every completed requested digest occurs in the finite observed history. -/
theorem completed_member {bound : Nat} {Result : Type} (enough : 32 ≤ bound)
    (requested : Result → List (Input bound)) (client : OracleComp (byteSpec bound) Result)
    (source : Input bound → Middle) (input : Input bound)
    (selected : input ∈ requested (evalWithAnswerFn (QueryImpl.ofFn source) client)) :
    (bytes input, source (encoded enough (source input))) ∈
      history enough (tableQueryLog (shaComplete enough requested client) source) := by
  have receipts := ComponentCompletion.completed_receipts enough requested client source input selected
  exact (history_member_iff enough _ _ _).mpr ⟨input, source input, rfl, receipts.1, receipts.2⟩

/-- Coverage of every component mode follows from actual completion
receipts, not a separate history-coverage assumption. -/
theorem completed_covers {bound : Nat} {Result : Type} (enough : 32 ≤ bound)
    (requested : Result → List (Input bound)) (client : OracleComp (byteSpec bound) Result)
    (source : Input bound → Middle) (context : Sighash.Context)
    (bounded : ∀ input ∈ inputs context, input.length ≤ bound)
    (included : ∀ input (member : input ∈ inputs context), ofBytes input (bounded input member) ∈
      requested (evalWithAnswerFn (QueryImpl.ofFn source) client)) :
    ObservedContexts.Covers (history enough (tableQueryLog (shaComplete enough requested client) source)) context := by
  intro input member
  exact ⟨_, completed_member enough requested client source (ofBytes input (bounded input member))
    (included input member)⟩

/-- Logging and completion preserve the complete original return value. -/
theorem completed_observations {bound : Nat} {Result : Type} (enough : 32 ≤ bound)
    (requested : Result → List (Input bound)) (client : OracleComp (byteSpec bound) Result)
    (source : Input bound → Middle) :
    evalWithAnswerFn (QueryImpl.ofFn source) (shaComplete enough requested client).withQueryLog =
      (evalWithAnswerFn (QueryImpl.ofFn source) client,
        tableQueryLog (shaComplete enough requested client) source) := by
  rw [evalWithAnswerFn_withQueryLog, sha_complete_eval]
  rfl

/-- Both raw query relabeling and private/flat simulation retain the same
conservative query budget. No component is replaced by an independent cell. -/
theorem flat_budget {bound : Nat} {Result : Type} (enough : 32 ≤ bound)
    (requested : Result → List (Input bound)) (client : OracleComp (byteSpec bound) Result)
    (queries : Nat) (bounded : IsTotalQueryBound client queries)
    (length : ∀ result, (requested result).length ≤ 29) :
    IsQueryBoundP (LazyDoubleHashFlat.program
      (compile bound enough (shaComplete enough requested client)).withQueryLog)
      (fun query => query.isRight) (queries + 58) := by
  apply LazyDoubleHashFlat.program_query_bound
  rw [isTotalQueryBound_withQueryLog_iff]
  exact compile_budget bound enough _ _ (raw_budget enough requested client queries bounded length)

/-- All-mode preservation with an actual raw collision branch. Both
history consistency and mode coverage are derived from this completed run. -/
theorem completed_queries_or_collision {bound : Nat} {Result : Type} (enough : 32 ≤ bound)
    (requested : Result → List (Input bound)) (client : OracleComp (byteSpec bound) Result)
    (source : Input bound → Middle) (algorithms : OracleSoundness.Algorithms)
    (sameSource : ∀ input, source input = algorithms.sha256 (bytes input))
    (context : Sighash.Context) (admissible : Sighash.Context → Prop)
    (bounded : ∀ input ∈ inputs context, input.length ≤ bound)
    (included : ∀ input (member : input ∈ inputs context), ofBytes input (bounded input member) ∈
      requested (evalWithAnswerFn (QueryImpl.ofFn source) client))
    (valid : context.tx.Serializable) (allowed : admissible context) :
    (∀ script hashType, preimage algorithms.hash256 context script hashType =
      ObservedContexts.query (history enough (tableQueryLog (shaComplete enough requested client) source))
        admissible (CanonicalFields.ofContext algorithms.hash256 context) script hashType) ∨
      RawCollision (tableQueryLog (shaComplete enough requested client) source) ∨
        AlternativeContexts.SelectedDuplicate context := by
  have consistent := history_consistent enough (shaComplete enough requested client) source algorithms sameSource
  have covered := completed_covers enough requested client source context bounded included
  rcases ObservedContexts.queries_preserved_or_logged_collision admissible context consistent covered valid allowed with
    preserved | collision | duplicate
  · exact Or.inl preserved
  · exact Or.inr (Or.inl (history_collision enough _ collision))
  · exact Or.inr (Or.inr duplicate)

theorem completed_queries_or_collision_at_index {bound : Nat} {Result : Type} (enough : 32 ≤ bound)
    (requested : Result → List (Input bound)) (client : OracleComp (byteSpec bound) Result)
    (source : Input bound → Middle) (algorithms : OracleSoundness.Algorithms)
    (sameSource : ∀ input, source input = algorithms.sha256 (bytes input))
    (context : Sighash.Context) (admissible : Sighash.Context → Prop) (index : Nat)
    (fixed : ∀ context, admissible context → context.inputIndex.val = index)
    (bounded : ∀ input ∈ inputs context, input.length ≤ bound)
    (included : ∀ input (member : input ∈ inputs context), ofBytes input (bounded input member) ∈
      requested (evalWithAnswerFn (QueryImpl.ofFn source) client))
    (valid : context.tx.Serializable) (allowed : admissible context) :
    (∀ script hashType, preimage algorithms.hash256 context script hashType =
      ObservedContexts.query (history enough (tableQueryLog (shaComplete enough requested client) source))
        admissible (CanonicalFields.ofContext algorithms.hash256 context) script hashType) ∨
      RawCollision (tableQueryLog (shaComplete enough requested client) source) := by
  have consistent := history_consistent enough (shaComplete enough requested client) source algorithms sameSource
  have covered := completed_covers enough requested client source context bounded included
  rcases ObservedContexts.queries_preserved_or_logged_collision_at_index admissible index fixed context
    consistent covered valid allowed with preserved | collision
  · exact Or.inl preserved
  · exact Or.inr (history_collision enough _ collision)

end PQSBImprove.Security.ObservedCompletion
