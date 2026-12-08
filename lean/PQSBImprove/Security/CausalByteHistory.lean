/- Exact byte-log transport of causal prediction and collision events.
The query-domain bijection preserves every raw byte, response and repeat.
Prefix histories below precede the first canonical raw query, so they do
not obtain a component preimage by choosing from an unqueried full table.
These deterministic statements impose no concrete SHA or sampling law. -/
import PQSBImprove.Security.CausalAliases
import PQSBImprove.Security.PastInputPrediction
import PQSBImprove.Security.ObservedCompletion

namespace PQSBImprove.Security.CausalByteHistory
open OracleComp OracleSpec LazyDoubleHash LazyDoubleHashFlat Selection TypedHashChain ByteDoubleHash

def rename {Input Output Value : Type} (mapInput : Input → Output)
    (log : QueryLog (flatSpec Input Value)) : QueryLog (flatSpec Output Value) :=
  log.map fun entry => ⟨mapInput entry.1, entry.2⟩

theorem rename_inverse {Input Output Value : Type} (equiv : Input ≃ Output)
    (log : QueryLog (flatSpec Input Value)) :
    rename equiv.symm (rename equiv log) = log := by
  simp only [rename, List.map_map]
  have same : (fun entry : Sigma (flatSpec Input Value) =>
      (⟨equiv.symm (equiv entry.1), entry.2⟩ : Sigma (flatSpec Input Value))) = id := by
    funext entry
    rcases entry with ⟨input, value⟩
    exact congrArg (fun label => (⟨label, value⟩ : Sigma (flatSpec Input Value))) (equiv.symm_apply_apply input)
  simp only [Function.comp_def, same, List.map_id]

def relabel {bound : Nat} (enough : 32 ≤ bound) (log : QueryLog (byteSpec bound)) :
    QueryLog (splitSpec bound) := rename (queryEquiv bound enough) log

def unlabel {bound : Nat} (enough : 32 ≤ bound) (log : QueryLog (splitSpec bound)) :
    QueryLog (byteSpec bound) := rename (queryEquiv bound enough).symm log

theorem unlabel_relabel {bound : Nat} (enough : 32 ≤ bound) (log : QueryLog (byteSpec bound)) :
    unlabel enough (relabel enough log) = log := rename_inverse (queryEquiv bound enough) log

/-- The existing execution receipt list is precisely this response-
preserving relabeling, using consistency of the actual table log. -/
theorem actual_relabel {bound : Nat} {Result : Type} (enough : 32 ≤ bound)
    (client : OracleComp (byteSpec bound) Result) (source : Input bound → Middle) :
    FlatAgreement.byteReceipts enough client source = relabel enough (tableQueryLog client source) := by
  apply List.map_congr_left
  intro entry member
  exact congrArg (fun value => (⟨queryEquiv bound enough entry.1, value⟩ : Sigma (splitSpec bound)))
    (ObservedCompletion.raw_receipts client source entry member)

def inputBytes {bound : Nat} (enough : 32 ≤ bound) (query : Outside32 bound ⊕ Middle) : Bytes :=
  bytes ((queryEquiv bound enough).symm query)

def contains {bound : Nat} (enough : 32 ≤ bound) (query : Outside32 bound ⊕ Middle)
    (value : Middle) : Prop := (List.ofFn value).IsInfix (inputBytes enough query)

theorem contains_inner {bound : Nat} (enough : 32 ≤ bound) (value : Middle) :
    contains enough (.inr value) value := List.infix_rfl

/-- Undo a first receipt's exact prefix using the actual byte bijection. -/
theorem first_unlabel {bound : Nat} (enough : 32 ≤ bound) (log : QueryLog (byteSpec bound))
    (query : Outside32 bound ⊕ Middle) (value : Middle) (before : QueryLog (splitSpec bound))
    (first : CausalAliases.FirstReceipt (relabel enough log) query value before) :
    ∃ after, log = unlabel enough before ++ ⟨(queryEquiv bound enough).symm query, value⟩ :: after ∧
      ∀ entry ∈ unlabel enough before, entry.1 ≠ (queryEquiv bound enough).symm query := by
  obtain ⟨after, split, fresh⟩ := first
  refine ⟨unlabel enough after, ?_, ?_⟩
  · have mapped := congrArg (unlabel enough) split
    rw [unlabel_relabel] at mapped
    simpa only [unlabel, rename, List.map_append, List.map_cons] using mapped
  · intro entry member equal
    obtain ⟨original, present, rfl⟩ := List.mem_map.mp member
    exact fresh original present ((queryEquiv bound enough).symm.injective equal)

/-- The deterministic cycle event is the literal raw-byte prediction
event bounded by PastInputPrediction, with no changed client or table. -/
theorem prediction_unlabel {bound : Nat} (enough : 32 ≤ bound) (log : QueryLog (byteSpec bound))
    (event : CausalAliases.Prediction (contains enough) (relabel enough log)) :
    PastInputPrediction.Prediction bytes log := by
  obtain ⟨query, value, before, first, prior, member, embedded⟩ := event
  obtain ⟨after, split, fresh⟩ := first_unlabel enough log query value before first
  refine ⟨⟨(queryEquiv bound enough).symm query, value⟩, ?_,
    (queryEquiv bound enough).symm prior.1, ?_, embedded⟩
  · rw [split]
    simp
  · rw [split, PastInputPrediction.through_eq_of_first _ _ _ _ fresh]
    rcases List.mem_append.mp member with earlier | current
    · apply List.mem_append_left
      exact List.mem_map.mpr ⟨⟨(queryEquiv bound enough).symm prior.1, prior.2⟩,
        List.mem_map.mpr ⟨prior, earlier, rfl⟩, rfl⟩
    · have equal : prior = ⟨query, value⟩ := List.mem_singleton.mp current
      simp [equal]

/-- A split-domain collision is exactly two distinct actual byte inputs
in the same original log. Injectivity excludes a relabeling artifact. -/
theorem collision_unlabel {bound : Nat} (enough : 32 ≤ bound) (log : QueryLog (byteSpec bound))
    (event : CausalAliases.Collision (relabel enough log)) : ObservedCompletion.RawCollision log := by
  obtain ⟨left, right, value, first, second, distinct⟩ := event
  obtain ⟨leftEntry, leftMember, leftEq⟩ := List.mem_map.mp first
  obtain ⟨rightEntry, rightMember, rightEq⟩ := List.mem_map.mp second
  have leftQuery := congrArg Sigma.fst leftEq
  have rightQuery := congrArg Sigma.fst rightEq
  have leftValue := congrArg (fun entry : Sigma (splitSpec bound) => entry.2) leftEq
  have rightValue := congrArg (fun entry : Sigma (splitSpec bound) => entry.2) rightEq
  change leftEntry.2 = value at leftValue
  change rightEntry.2 = value at rightValue
  refine ⟨leftEntry.1, rightEntry.1, value, ?_, ?_, ?_⟩
  · cases leftEntry
    simpa only [← leftValue] using leftMember
  · cases rightEntry
    simpa only [← rightValue] using rightMember
  · intro same
    exact distinct (leftQuery.symm.trans ((congrArg (queryEquiv bound enough) same).trans rightQuery))

/-- Response consistency alone supplies first receipts after relabeling.
The auxiliary lookup record is only used by the finite-list lemma; no
invariant, supported cache state, or independent sampling is asserted. -/
theorem first_relabel {bound : Nat} (enough : 32 ≤ bound) (log : QueryLog (byteSpec bound))
    (source : Input bound → Middle) (consistent : ∀ entry ∈ log, source entry.1 = entry.2)
    (query : Input bound) (value : Middle)
    (member : (⟨query, value⟩ : Sigma (byteSpec bound)) ∈ log) :
    ∃ before, CausalAliases.FirstReceipt (relabel enough log) (queryEquiv bound enough query) value before := by
  let lookup : Cache (Outside32 bound) Middle :=
    ⟨fun outer => some (source outer.val), fun _ => none,
      fun middle => some (source (encoded enough middle)), fun _ => none, true⟩
  have answer : ∀ input, lookup.raw input = some (source ((queryEquiv bound enough).symm input)) := by
    intro input
    cases input <;> rfl
  have cached : ∀ entry ∈ relabel enough log, lookup.raw entry.1 = some entry.2 := by
    intro entry present
    obtain ⟨original, originalMember, rfl⟩ := List.mem_map.mp present
    rw [answer, Equiv.symm_apply_apply, consistent original originalMember]
  exact CausalAliases.first_receipt lookup (relabel enough log) cached _ value
    (List.mem_map.mpr ⟨⟨query, value⟩, member, rfl⟩)

theorem unlabel_member {bound : Nat} (enough : 32 ≤ bound) (log : QueryLog (splitSpec bound))
    (query : Input bound) (value : Middle)
    (member : (⟨queryEquiv bound enough query, value⟩ : Sigma (splitSpec bound)) ∈ log) :
    (⟨query, value⟩ : Sigma (byteSpec bound)) ∈ unlabel enough log := by
  have mapped : (⟨(queryEquiv bound enough).symm (queryEquiv bound enough query), value⟩ :
      Sigma (byteSpec bound)) ∈ unlabel enough log :=
    List.mem_map.mpr ⟨⟨queryEquiv bound enough query, value⟩, member, rfl⟩
  have inverse := (queryEquiv bound enough).symm_apply_apply query
  have same : (⟨(queryEquiv bound enough).symm (queryEquiv bound enough query), value⟩ : Sigma (byteSpec bound)) =
      ⟨query, value⟩ := congrArg (fun input => (⟨input, value⟩ : Sigma (byteSpec bound))) inverse
  exact same ▸ mapped

/-- If a completed component digest occurs in a canonical input, absence
of raw prediction puts both actual SHA receipts before the first query
at that canonical input. This holds also for exactly 32-byte components
and prequeried second addresses, without any owner-alias assumption. -/
theorem digest_known_before {bound : Nat} (enough : 32 ≤ bound) (log : QueryLog (byteSpec bound))
    (source : Input bound → Middle) (consistent : ∀ entry ∈ log, source entry.1 = entry.2)
    (canonical : Input bound) (canonicalReply : Middle) (before : QueryLog (splitSpec bound))
    (firstCanonical : CausalAliases.FirstReceipt (relabel enough log)
      (queryEquiv bound enough canonical) canonicalReply before)
    (component : Input bound) (middle digest : Middle)
    (first : (⟨component, middle⟩ : Sigma (byteSpec bound)) ∈ log)
    (second : (⟨encoded enough middle, digest⟩ : Sigma (byteSpec bound)) ∈ log)
    (embedded : (List.ofFn digest).IsInfix (bytes canonical))
    (absent : ¬ PastInputPrediction.Prediction bytes log) :
    Sighash.ObservedContexts.Known (ObservedCompletion.history enough (unlabel enough before)) (bytes component) := by
  have noPrediction : ¬ CausalAliases.Prediction (contains enough) (relabel enough log) :=
    fun event => absent (prediction_unlabel enough log event)
  obtain ⟨beforeFirst, firstComponent⟩ := first_relabel enough log source consistent component middle first
  obtain ⟨beforeSecond, firstSecond⟩ := first_relabel enough log source consistent (encoded enough middle) digest second
  have middleEdge : contains enough (queryEquiv bound enough (encoded enough middle)) middle := by
    rw [queryEquiv_encoded]
    exact contains_inner enough middle
  have canonicalEdge : contains enough (queryEquiv bound enough canonical) digest := by
    simpa only [contains, inputBytes, Equiv.symm_apply_apply] using embedded
  have firstPrefix := CausalAliases.edge_prefix (contains enough) (relabel enough log)
    (queryEquiv bound enough component) (queryEquiv bound enough (encoded enough middle)) middle digest
    beforeFirst beforeSecond firstComponent firstSecond middleEdge noPrediction
  have secondPrefix := CausalAliases.edge_prefix (contains enough) (relabel enough log)
    (queryEquiv bound enough (encoded enough middle)) (queryEquiv bound enough canonical) digest canonicalReply
    beforeSecond before firstSecond firstCanonical canonicalEdge noPrediction
  have firstMember : (⟨queryEquiv bound enough component, middle⟩ : Sigma (splitSpec bound)) ∈ before :=
    secondPrefix.mem (List.mem_append_left _ (firstPrefix.mem (by simp)))
  have secondMember : (⟨queryEquiv bound enough (encoded enough middle), digest⟩ : Sigma (splitSpec bound)) ∈ before :=
    secondPrefix.mem (by simp)
  exact ⟨digest, (ObservedCompletion.history_member_iff enough _ _ _).mpr
    ⟨component, middle, rfl, unlabel_member enough before component middle firstMember,
      unlabel_member enough before (encoded enough middle) digest secondMember⟩⟩

/-- The same history is the strict chronological take-prefix of the
original byte log. Its position is before the canonical first response. -/
theorem digest_knownAt {bound : Nat} (enough : 32 ≤ bound) (log : QueryLog (byteSpec bound))
    (source : Input bound → Middle) (consistent : ∀ entry ∈ log, source entry.1 = entry.2)
    (canonical : Input bound) (canonicalReply : Middle) (before : QueryLog (splitSpec bound))
    (firstCanonical : CausalAliases.FirstReceipt (relabel enough log)
      (queryEquiv bound enough canonical) canonicalReply before)
    (component : Input bound) (middle digest : Middle)
    (first : (⟨component, middle⟩ : Sigma (byteSpec bound)) ∈ log)
    (second : (⟨encoded enough middle, digest⟩ : Sigma (byteSpec bound)) ∈ log)
    (embedded : (List.ofFn digest).IsInfix (bytes canonical))
    (absent : ¬ PastInputPrediction.Prediction bytes log) :
    ObservedCompletion.KnownAt enough log before.length (bytes component) := by
  have known := digest_known_before enough log source consistent canonical canonicalReply before
    firstCanonical component middle digest first second embedded absent
  obtain ⟨after, split, _⟩ := first_unlabel enough log _ canonicalReply before firstCanonical
  have length : (unlabel enough before).length = before.length := List.length_map _
  have taken : log.take before.length = unlabel enough before := by
    rw [split, ← length]
    exact List.take_left
  change Sighash.ObservedContexts.Known (ObservedCompletion.history enough (log.take before.length)) (bytes component)
  rw [taken]
  exact known

/-- Every actual ALL component is already known in the same strict
canonical prefix. The coverage premise concerns only completed actual
receipts; their temporal position is derived here, not assumed. SINGLE
is intentionally absent because its digest is not an ALL field. -/
theorem all_fields_known_before {bound : Nat} (enough : 32 ≤ bound) (log : QueryLog (byteSpec bound))
    (source : Input bound → Middle) (consistent : ∀ entry ∈ log, source entry.1 = entry.2)
    (algorithms : Transaction.OracleSoundness.Algorithms)
    (sameSource : ∀ input, source input = algorithms.sha256 (bytes input))
    (context : Sighash.Context) (script : Bytes) (canonical : Input bound)
    (canonicalBytes : bytes canonical = Sighash.preimage algorithms.hash256 context script 1)
    (canonicalReply : Middle) (before : QueryLog (splitSpec bound))
    (firstCanonical : CausalAliases.FirstReceipt (relabel enough log)
      (queryEquiv bound enough canonical) canonicalReply before)
    (covered : Sighash.ObservedContexts.CoversAll (ObservedCompletion.history enough log) context)
    (absent : ¬ PastInputPrediction.Prediction bytes log) :
    Sighash.ObservedContexts.CoversAll (ObservedCompletion.history enough (unlabel enough before)) context := by
  intro input member
  obtain ⟨value, known⟩ := covered input member
  obtain ⟨component, middle, sameInput, first, second⟩ :=
    (ObservedCompletion.history_member_iff enough log input value).mp known
  have firstReply := consistent ⟨component, middle⟩ first
  have secondReply := consistent ⟨encoded enough middle, value⟩ second
  rw [sameSource, sameInput] at firstReply
  rw [sameSource, bytes_encoded] at secondReply
  have digestEq : algorithms.hash256 input = value := by
    change algorithms.sha256 (List.ofFn (algorithms.sha256 input)) = value
    rw [firstReply]
    exact secondReply
  have embedded : (List.ofFn value).IsInfix (bytes canonical) := by
    rw [canonicalBytes, ← digestEq]
    simp only [Sighash.ComponentDependencies.allInputs, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact Sighash.ComponentDependencies.prevouts_infix _ _ _
    · exact Sighash.ComponentDependencies.sequences_infix _ _ _
    · exact Sighash.ComponentDependencies.outputs_infix _ _ _
  rw [← sameInput]
  exact digest_known_before enough log source consistent canonical canonicalReply before firstCanonical
    component middle value first second embedded absent

/-- The complete honest digest completion supplies all-three coverage;
neither an unqueried representative nor a selected-output digest is added
to the strict prefix by assumption. -/
theorem completed_all_fields_before {bound : Nat} {Result : Type} (enough : 32 ≤ bound)
    (requested : Result → List (Input bound)) (client : OracleComp (byteSpec bound) Result)
    (source : Input bound → Middle) (algorithms : Transaction.OracleSoundness.Algorithms)
    (sameSource : ∀ input, source input = algorithms.sha256 (bytes input))
    (context : Sighash.Context) (script : Bytes) (canonical : Input bound)
    (canonicalBytes : bytes canonical = Sighash.preimage algorithms.hash256 context script 1)
    (canonicalReply : Middle) (before : QueryLog (splitSpec bound))
    (firstCanonical : CausalAliases.FirstReceipt
      (relabel enough (tableQueryLog (WitnessLocality.shaComplete enough requested client) source))
      (queryEquiv bound enough canonical) canonicalReply before)
    (bounded : ∀ input ∈ Sighash.ComponentDependencies.allInputs context.tx, input.length ≤ bound)
    (included : ∀ input (member : input ∈ Sighash.ComponentDependencies.allInputs context.tx),
      ofBytes input (bounded input member) ∈ requested (evalWithAnswerFn (QueryImpl.ofFn source) client))
    (absent : ¬ PastInputPrediction.Prediction bytes
      (tableQueryLog (WitnessLocality.shaComplete enough requested client) source)) :
    Sighash.ObservedContexts.CoversAll (ObservedCompletion.history enough (unlabel enough before)) context := by
  apply all_fields_known_before enough _ source
    (ObservedCompletion.raw_receipts (WitnessLocality.shaComplete enough requested client) source)
    algorithms sameSource context script canonical canonicalBytes canonicalReply before firstCanonical ?_ absent
  intro input member
  exact ⟨_, ObservedCompletion.completed_member enough requested client source
    (ofBytes input (bounded input member)) (included input member)⟩

/-- The selected history is literally a prefix of the original log. -/
theorem before_prefix {bound : Nat} (enough : 32 ≤ bound) (log : QueryLog (byteSpec bound))
    (query : Outside32 bound ⊕ Middle) (value : Middle) (before : QueryLog (splitSpec bound))
    (first : CausalAliases.FirstReceipt (relabel enough log) query value before) :
    List.IsPrefix (unlabel enough before) log := by
  obtain ⟨after, split, _⟩ := first_unlabel enough log query value before first
  exact ⟨_ :: after, split.symm⟩

/-- Prefix selection preserves the same Algorithms interpretation; the
history cannot acquire a hash value not present in the real raw receipts. -/
theorem before_consistent {bound : Nat} {Result : Type} (enough : 32 ≤ bound)
    (client : OracleComp (byteSpec bound) Result) (source : Input bound → Middle)
    (algorithms : Transaction.OracleSoundness.Algorithms)
    (sameSource : ∀ input, source input = algorithms.sha256 (bytes input))
    (query : Outside32 bound ⊕ Middle) (value : Middle) (before : QueryLog (splitSpec bound))
    (first : CausalAliases.FirstReceipt (relabel enough (tableQueryLog client source)) query value before) :
    Sighash.ObservedContexts.Consistent algorithms.hash256
      (ObservedCompletion.history enough (unlabel enough before)) :=
  ObservedCompletion.sublog_consistent enough client source algorithms sameSource (unlabel enough before)
    (before_prefix enough _ query value before first).subset

end PQSBImprove.Security.CausalByteHistory
