/- First-occurrence causal events for an actual owned inner digest.
The split keeps the exact same raw log and distinguishes an output equal
to its own inner address from a prior-address hit and a later window hit.
No event here is assigned a probability. In particular, first raw receipt
does not by itself mean a fresh independent flat-table sample. -/
import PQSBImprove.Security.OwnerChronology

namespace PQSBImprove.Security.CausalAliases
open OracleComp OracleSpec LazyDoubleHash FlatAgreement OwnerChronology

variable {Outer Middle : Type} [DecidableEq Outer] [DecidableEq Middle] [SampleableType Middle]

/-- The prefix is taken before the first query at this exact raw address. -/
def FirstReceipt (log : QueryLog (spec Outer Middle)) (query : Outer ⊕ Middle)
    (value : Middle) (before : QueryLog (spec Outer Middle)) : Prop :=
  ∃ after, log = before ++ ⟨query, value⟩ :: after ∧
    ∀ entry ∈ before, entry.1 ≠ query

omit [SampleableType Middle] in
/-- A consistent chronological log has a first occurrence with the same
response as every other occurrence of that address. -/
theorem first_receipt (cache : Cache Outer Middle) (log : QueryLog (spec Outer Middle))
    (cached : ∀ entry ∈ log, cache.raw entry.1 = some entry.2)
    (query : Outer ⊕ Middle) (value : Middle)
    (present : (⟨query, value⟩ : Sigma (spec Outer Middle)) ∈ log) :
    ∃ before, FirstReceipt log query value before := by
  induction log with
  | nil => cases present
  | cons head tail ih =>
    by_cases same : head.1 = query
    · have headKnown := cached head (by simp)
      have known := cached ⟨query, value⟩ present
      rw [same] at headKnown
      have equal : head.2 = value := Option.some.inj (headKnown.symm.trans known)
      have headEq : head = ⟨query, value⟩ := by
        rcases head with ⟨headQuery, headValue⟩
        dsimp only at same equal
        subst headQuery
        subst headValue
        rfl
      exact ⟨[], tail, by simp only [headEq, List.nil_append], by simp⟩
    · have inTail : (⟨query, value⟩ : Sigma (spec Outer Middle)) ∈ tail := by
        rcases List.mem_cons.mp present with equal | inTail
        · exact False.elim (same (congrArg Sigma.fst equal).symm)
        · exact inTail
      obtain ⟨before, after, equal, fresh⟩ := ih (fun entry member => cached entry (by simp [member])) inTail
      refine ⟨head :: before, after, by simp only [List.cons_append, equal], ?_⟩
      intro entry member
      rcases List.mem_cons.mp member with rfl | member
      · exact same
      · exact fresh entry member

/-- Distinct marked occurrences in one list have comparable complete
prefixes. This statement retains occurrence positions even with repeats. -/
theorem occurrence_order {Entry : Type} (log beforeLeft beforeRight afterLeft afterRight : List Entry)
    (left right : Entry) (different : left ≠ right)
    (leftSplit : log = beforeLeft ++ left :: afterLeft)
    (rightSplit : log = beforeRight ++ right :: afterRight) :
    List.IsPrefix (beforeLeft ++ [left]) beforeRight ∨
      List.IsPrefix (beforeRight ++ [right]) beforeLeft := by
  induction beforeLeft generalizing log beforeRight with
  | nil =>
    cases beforeRight with
    | nil =>
      have equal : left = right := (List.cons.inj (leftSplit.symm.trans rightSplit)).1
      exact False.elim (different equal)
    | cons head tail =>
      have equal : left = head := (List.cons.inj (leftSplit.symm.trans rightSplit)).1
      exact Or.inl ⟨tail, by simp [equal]⟩
  | cons head tail ih =>
    cases beforeRight with
    | nil =>
      have equal : head = right := (List.cons.inj (leftSplit.symm.trans rightSplit)).1
      exact Or.inr ⟨tail, by simp [equal]⟩
    | cons other rest =>
      have equal := List.cons.inj (leftSplit.symm.trans rightSplit)
      obtain ⟨rfl, tailEqual⟩ := equal
      rcases ih (tail ++ left :: afterLeft) rest rfl tailEqual with ordered | ordered
      · obtain ⟨suffix, equal⟩ := ordered
        exact Or.inl ⟨suffix, by simpa only [List.cons_append, List.cons.injEq, true_and] using equal⟩
      · obtain ⟨suffix, equal⟩ := ordered
        exact Or.inr ⟨suffix, by simpa only [List.cons_append, List.cons.injEq, true_and] using equal⟩

/-- Ownership holds before this specified occurrence, not just before some
later repeat of the same query. -/
theorem logged_owner_prefix {Result : Type} (table : Outer → Middle)
    (client : OracleComp (spec Outer Middle) Result) (cache : Cache Outer Middle)
    (invariant : cache.Invariant) (consistent : Consistent table cache)
    (result : (Result × QueryLog (spec Outer Middle)) × Cache Outer Middle)
    (present : result ∈ support ((simulateQ (fixed table) client.withQueryLog).run cache))
    (good : result.2.failed = false) (outer : Outer) (middle value : Middle)
    (owned : result.2.owner middle = some outer)
    (before after : QueryLog (spec Outer Middle))
    (split : result.1.2 = before ++ ⟨Sum.inr middle, value⟩ :: after) :
    cache.owner middle = some outer ∨
      (⟨Sum.inl outer, middle⟩ : Sigma (spec Outer Middle)) ∈ before := by
  induction client using OracleComp.inductionOn generalizing cache result before with
  | pure returned =>
    simp only [withQueryLog_pure, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at present
    subst result
    cases before <;> cases split
  | query_bind query next ih =>
    rw [logged_query] at present
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff,
      simulateQ_map, StateT.run_map, support_map, Set.mem_image] at present
    obtain ⟨head, step, tail, tailMember, rfl⟩ := present
    have headFacts := step_facts table query cache invariant consistent head step
    have tailFacts := run_facts table (next head.1).withQueryLog head.2 headFacts.1 headFacts.2.1 tail tailMember
    have headGood := (tailFacts.2.2 good).1
    cases before with
    | nil =>
      have entryEq := (List.cons.inj split).1
      have queryEq := congrArg Sigma.fst entryEq
      cases query with
      | inl input => cases queryEq
      | inr input =>
        have same : input = middle := Sum.inr.inj queryEq
        subst input
        have known : head.2.second middle = some head.1 := (headFacts.2.2 headGood).2.2
        have preserved := run_owner_after_second table (next head.1).withQueryLog head.2
          headFacts.1 headFacts.2.1 middle head.1 known tail tailMember good
        exact Or.inl ((congrFun (InnerDigestRouting.second_owner table middle cache head step) middle).symm.trans
          (preserved.symm.trans owned))
    | cons entry before =>
      have splitEq := List.cons.inj split
      obtain ⟨rfl, tailSplit⟩ := splitEq
      rcases ih head.1 head.2 headFacts.1 headFacts.2.1 tail tailMember good owned before tailSplit with old | earlier
      · rcases step_owner_origin table query cache head step outer middle old with initial | assigned
        · exact Or.inl initial
        · obtain ⟨rfl, equal⟩ := assigned
          exact Or.inr (by simp [equal])
      · exact Or.inr (List.mem_cons_of_mem _ earlier)

/-- A response occurs in an earlier or current input at its first raw
query. The relation is kept abstract so actual byte-window inclusion can
be substituted without any change to the chronological argument. -/
def Prediction (contains : (Outer ⊕ Middle) → Middle → Prop)
    (log : QueryLog (spec Outer Middle)) : Prop :=
  ∃ query value before, FirstReceipt log query value before ∧
    ∃ entry ∈ before ++ [⟨query, value⟩], contains entry.1 value

omit [DecidableEq Outer] [DecidableEq Middle] [SampleableType Middle] in
theorem first_receipt_member (log : QueryLog (spec Outer Middle))
    (query : Outer ⊕ Middle) (value : Middle) (before : QueryLog (spec Outer Middle))
    (first : FirstReceipt log query value before) :
    (⟨query, value⟩ : Sigma (spec Outer Middle)) ∈ log := by
  obtain ⟨after, rfl, _⟩ := first
  simp

omit [SampleableType Middle] in
/-- Comparing the lengths of two first-query prefixes locates the earlier
address in the later prefix including its current query. Equal addresses
are handled by the current input, not by inventing a strict prior query. -/
theorem earlier_address (log : QueryLog (spec Outer Middle))
    (left right : Outer ⊕ Middle) (leftValue rightValue : Middle)
    (beforeLeft beforeRight : QueryLog (spec Outer Middle))
    (firstLeft : FirstReceipt log left leftValue beforeLeft)
    (firstRight : FirstReceipt log right rightValue beforeRight)
    (ordered : beforeLeft.length ≤ beforeRight.length) :
    ∃ entry ∈ beforeRight ++ [⟨right, rightValue⟩], entry.1 = left := by
  by_cases same : left = right
  · exact ⟨⟨right, rightValue⟩, by simp, same.symm⟩
  · obtain ⟨afterLeft, leftSplit, _⟩ := firstLeft
    obtain ⟨afterRight, rightSplit, _⟩ := firstRight
    have distinct : (⟨left, leftValue⟩ : Sigma (spec Outer Middle)) ≠ ⟨right, rightValue⟩ :=
      fun equal => same (congrArg Sigma.fst equal)
    rcases occurrence_order log beforeLeft beforeRight afterLeft afterRight
      ⟨left, leftValue⟩ ⟨right, rightValue⟩ distinct leftSplit rightSplit with earlier | later
    · exact ⟨⟨left, leftValue⟩, List.mem_append_left _ (earlier.mem (by simp)), rfl⟩
    · have impossible := later.length_le
      simp only [List.length_append, List.length_singleton] at impossible
      omega

omit [SampleableType Middle] in
theorem prediction_of_order (contains : (Outer ⊕ Middle) → Middle → Prop)
    (log : QueryLog (spec Outer Middle)) (query earlier : Outer ⊕ Middle)
    (value earlierValue : Middle) (before earlierBefore : QueryLog (spec Outer Middle))
    (first : FirstReceipt log query value before)
    (earlierFirst : FirstReceipt log earlier earlierValue earlierBefore)
    (ordered : earlierBefore.length ≤ before.length) (embedded : contains earlier value) :
    Prediction contains log := by
  obtain ⟨entry, present, equal⟩ := earlier_address log earlier query earlierValue value
    earlierBefore before earlierFirst first ordered
  exact ⟨query, value, before, first, entry, present, equal.symm ▸ embedded⟩

omit [SampleableType Middle] in
/-- Outside the prediction event, every actual response-to-input edge
strictly advances first-query time. This also rules out a self-loop. -/
theorem edge_order (contains : (Outer ⊕ Middle) → Middle → Prop)
    (log : QueryLog (spec Outer Middle)) (left right : Outer ⊕ Middle)
    (leftValue rightValue : Middle) (beforeLeft beforeRight : QueryLog (spec Outer Middle))
    (firstLeft : FirstReceipt log left leftValue beforeLeft)
    (firstRight : FirstReceipt log right rightValue beforeRight)
    (embedded : contains right leftValue) (absent : ¬ Prediction contains log) :
    beforeLeft.length < beforeRight.length := by
  by_contra reversed
  exact absent (prediction_of_order contains log left right leftValue rightValue beforeLeft beforeRight
    firstLeft firstRight (by omega) embedded)

omit [SampleableType Middle] in
/-- The complete first receipt on an edge lies in the strict prefix before
the destination's first query, unless the actual log predicts a window.
This is stronger than mere final-log membership and supports histories
constructed before a canonical block's first answer is available. -/
theorem edge_prefix (contains : (Outer ⊕ Middle) → Middle → Prop)
    (log : QueryLog (spec Outer Middle)) (left right : Outer ⊕ Middle)
    (leftValue rightValue : Middle) (beforeLeft beforeRight : QueryLog (spec Outer Middle))
    (firstLeft : FirstReceipt log left leftValue beforeLeft)
    (firstRight : FirstReceipt log right rightValue beforeRight)
    (embedded : contains right leftValue) (absent : ¬ Prediction contains log) :
    List.IsPrefix (beforeLeft ++ [⟨left, leftValue⟩]) beforeRight := by
  have different : left ≠ right := by
    intro equal
    subst right
    exact absent ⟨left, leftValue, beforeLeft, firstLeft, ⟨left, leftValue⟩, by simp, embedded⟩
  have ordered := edge_order contains log left right leftValue rightValue beforeLeft beforeRight
    firstLeft firstRight embedded absent
  obtain ⟨afterLeft, leftSplit, _⟩ := firstLeft
  obtain ⟨afterRight, rightSplit, _⟩ := firstRight
  have entryDifferent : (⟨left, leftValue⟩ : Sigma (spec Outer Middle)) ≠ ⟨right, rightValue⟩ :=
    fun equal => different (congrArg Sigma.fst equal)
  rcases occurrence_order log beforeLeft beforeRight afterLeft afterRight
    ⟨left, leftValue⟩ ⟨right, rightValue⟩ entryDifferent leftSplit rightSplit with earlier | later
  · exact earlier
  · have impossible := later.length_le
    simp only [List.length_append, List.length_singleton] at impossible
    omega

omit [SampleableType Middle] in
/-- A two-receipt cycle has a response embedded in an earlier/current
query input at its first occurrence. Both occurrences may be the same. -/
theorem cycle_two (contains : (Outer ⊕ Middle) → Middle → Prop)
    (cache : Cache Outer Middle) (log : QueryLog (spec Outer Middle))
    (cached : ∀ entry ∈ log, cache.raw entry.1 = some entry.2)
    (left right : Outer ⊕ Middle) (leftValue rightValue : Middle)
    (leftReceipt : (⟨left, leftValue⟩ : Sigma (spec Outer Middle)) ∈ log)
    (rightReceipt : (⟨right, rightValue⟩ : Sigma (spec Outer Middle)) ∈ log)
    (leftEdge : contains right leftValue) (rightEdge : contains left rightValue) :
    Prediction contains log := by
  obtain ⟨beforeLeft, firstLeft⟩ := first_receipt cache log cached left leftValue leftReceipt
  obtain ⟨beforeRight, firstRight⟩ := first_receipt cache log cached right rightValue rightReceipt
  by_cases ordered : beforeRight.length ≤ beforeLeft.length
  · exact prediction_of_order contains log left right leftValue rightValue beforeLeft beforeRight
      firstLeft firstRight ordered leftEdge
  · exact prediction_of_order contains log right left rightValue leftValue beforeRight beforeLeft
      firstRight firstLeft (by omega) rightEdge

omit [SampleableType Middle] in
/-- Three queried response-to-input edges cannot all point strictly
forward in first-query time. No distinctness or independence is required. -/
theorem cycle_three (contains : (Outer ⊕ Middle) → Middle → Prop)
    (cache : Cache Outer Middle) (log : QueryLog (spec Outer Middle))
    (cached : ∀ entry ∈ log, cache.raw entry.1 = some entry.2)
    (left center right : Outer ⊕ Middle) (leftValue centerValue rightValue : Middle)
    (leftReceipt : (⟨left, leftValue⟩ : Sigma (spec Outer Middle)) ∈ log)
    (centerReceipt : (⟨center, centerValue⟩ : Sigma (spec Outer Middle)) ∈ log)
    (rightReceipt : (⟨right, rightValue⟩ : Sigma (spec Outer Middle)) ∈ log)
    (leftEdge : contains center leftValue) (centerEdge : contains right centerValue)
    (rightEdge : contains left rightValue) : Prediction contains log := by
  obtain ⟨beforeLeft, firstLeft⟩ := first_receipt cache log cached left leftValue leftReceipt
  obtain ⟨beforeCenter, firstCenter⟩ := first_receipt cache log cached center centerValue centerReceipt
  obtain ⟨beforeRight, firstRight⟩ := first_receipt cache log cached right rightValue rightReceipt
  by_cases leftOrder : beforeCenter.length ≤ beforeLeft.length
  · exact prediction_of_order contains log left center leftValue centerValue beforeLeft beforeCenter
      firstLeft firstCenter leftOrder leftEdge
  · by_cases centerOrder : beforeRight.length ≤ beforeCenter.length
    · exact prediction_of_order contains log center right centerValue rightValue beforeCenter beforeRight
        firstCenter firstRight centerOrder centerEdge
    · exact prediction_of_order contains log right left rightValue leftValue beforeRight beforeLeft
        firstRight firstLeft (by omega) rightEdge

/-- The consistency premise used above follows from the actual same-run
supported good-cache execution. It is not an external oracle assumption. -/
theorem actual_cached {Result : Type} (table : Outer → Middle)
    (client : OracleComp (spec Outer Middle) Result)
    (result : (Result × QueryLog (spec Outer Middle)) × Cache Outer Middle)
    (present : result ∈ support (simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn table))
      (LazyDoubleHashFlat.program client.withQueryLog)))
    (good : result.2.failed = false) :
    ∀ entry ∈ result.1.2, result.2.raw entry.1 = some entry.2 := by
  rw [LazyDoubleHashFlat.program, fixed_run] at present
  exact logged_cached table client (empty Outer Middle) (empty_invariant Outer Middle)
    (consistent_empty table) result present good

/-- A final owned inner receipt supplies the actual assigning outer
receipt needed to form the cycles. The exact same log is retained. -/
theorem owner_receipt {Result : Type} (table : Outer → Middle)
    (client : OracleComp (spec Outer Middle) Result)
    (result : (Result × QueryLog (spec Outer Middle)) × Cache Outer Middle)
    (present : result ∈ support (simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn table))
      (LazyDoubleHashFlat.program client.withQueryLog)))
    (good : result.2.failed = false) (outer : Outer) (middle value : Middle)
    (owned : result.2.owner middle = some outer)
    (receipt : (⟨Sum.inr middle, value⟩ : Sigma (spec Outer Middle)) ∈ result.1.2) :
    (⟨Sum.inl outer, middle⟩ : Sigma (spec Outer Middle)) ∈ result.1.2 :=
  (empty_owner_order table client result present good outer middle value owned receipt).subset (by simp)

/-- An alias at the original inner input forms the actual three-receipt
cycle when its double-digest response occurs in the owning outer input.
For bytes, the two inner edges are the exact 32-byte encodings. -/
theorem original_owner_prediction {Result : Type} (table : Outer → Middle)
    (client : OracleComp (spec Outer Middle) Result)
    (result : (Result × QueryLog (spec Outer Middle)) × Cache Outer Middle)
    (present : result ∈ support (simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn table))
      (LazyDoubleHashFlat.program client.withQueryLog)))
    (good : result.2.failed = false) (contains : (Outer ⊕ Middle) → Middle → Prop)
    (innerContains : ∀ middle, contains (.inr middle) middle)
    (outer : Outer) (input firstReply digest : Middle)
    (owned : result.2.owner input = some outer)
    (first : (⟨Sum.inr input, firstReply⟩ : Sigma (spec Outer Middle)) ∈ result.1.2)
    (second : (⟨Sum.inr firstReply, digest⟩ : Sigma (spec Outer Middle)) ∈ result.1.2)
    (embedded : contains (.inl outer) digest) : Prediction contains result.1.2 := by
  have assigning := owner_receipt table client result present good outer input firstReply owned first
  exact cycle_three contains result.2 result.1.2 (actual_cached table client result present good)
    (.inl outer) (.inr input) (.inr firstReply) input firstReply digest assigning first second
    (innerContains input) (innerContains firstReply) embedded

/-- For a selected-output component the owning outer input need not
contain that selected output's digest. Instead its first response occurs
inside the actual all-outputs serialization, whose double digest occurs
inside the owner. Those three actual receipts suffice. The all-outputs
query may itself have either domain/length, including exactly 32 bytes. -/
theorem contained_owner_prediction {Result : Type} (table : Outer → Middle)
    (client : OracleComp (spec Outer Middle) Result)
    (result : (Result × QueryLog (spec Outer Middle)) × Cache Outer Middle)
    (present : result ∈ support (simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn table))
      (LazyDoubleHashFlat.program client.withQueryLog)))
    (good : result.2.failed = false) (contains : (Outer ⊕ Middle) → Middle → Prop)
    (innerContains : ∀ middle, contains (.inr middle) middle)
    (outer : Outer) (input componentReply : Middle)
    (outputs : Outer ⊕ Middle) (outputsReply outputsDigest : Middle)
    (owned : result.2.owner input = some outer)
    (component : (⟨Sum.inr input, componentReply⟩ : Sigma (spec Outer Middle)) ∈ result.1.2)
    (first : (⟨outputs, outputsReply⟩ : Sigma (spec Outer Middle)) ∈ result.1.2)
    (second : (⟨Sum.inr outputsReply, outputsDigest⟩ : Sigma (spec Outer Middle)) ∈ result.1.2)
    (contained : contains outputs input) (embedded : contains (.inl outer) outputsDigest) :
    Prediction contains result.1.2 := by
  have assigning := owner_receipt table client result present good outer input componentReply owned component
  exact cycle_three contains result.2 result.1.2 (actual_cached table client result present good)
    (.inl outer) outputs (.inr outputsReply) input outputsReply outputsDigest assigning first second
    contained (innerContains outputsReply) embedded

/-- Two distinct actual raw query labels have the same returned value.
Both receipts occur in the single execution log; no unqueried choice of
a component preimage or representative occurs in this event. -/
def Collision (log : QueryLog (spec Outer Middle)) : Prop :=
  ∃ left right value,
    (⟨left, value⟩ : Sigma (spec Outer Middle)) ∈ log ∧
    (⟨right, value⟩ : Sigma (spec Outer Middle)) ∈ log ∧ left ≠ right

/-- An owner at the first reply yields an actual raw collision: the
original inner input and the distinct owning outer input both returned
that reply. This branch also covers selected-output components without
claiming their digest is a field of the canonical ALL input. -/
theorem reply_owner_collision {Result : Type} (table : Outer → Middle)
    (client : OracleComp (spec Outer Middle) Result)
    (result : (Result × QueryLog (spec Outer Middle)) × Cache Outer Middle)
    (present : result ∈ support (simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn table))
      (LazyDoubleHashFlat.program client.withQueryLog)))
    (good : result.2.failed = false) (outer : Outer) (input firstReply digest : Middle)
    (owned : result.2.owner firstReply = some outer)
    (first : (⟨Sum.inr input, firstReply⟩ : Sigma (spec Outer Middle)) ∈ result.1.2)
    (second : (⟨Sum.inr firstReply, digest⟩ : Sigma (spec Outer Middle)) ∈ result.1.2) :
    Collision result.1.2 := by
  have assigning := owner_receipt table client result present good outer firstReply digest owned second
  exact ⟨.inl outer, .inr input, firstReply, assigning, first, by simp⟩

end PQSBImprove.Security.CausalAliases
