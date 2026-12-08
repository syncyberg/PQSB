/- Chronological correspondence between raw accesses and their private/
flat-oracle query segments. Prefix cuts retain the original final result,
raw log, external log and cache; no independently chosen execution is used. -/
import PQSBImprove.Security.FirstCanonicalBlock
import VCVio.OracleComp.QueryTracking.QueryLog

namespace PQSBImprove.Security.ExternalPrefix
open OracleComp OracleSpec LazyDoubleHash LazyDoubleHashFlat FlatQueryLog

variable {Outer Middle : Type} [DecidableEq Outer] [DecidableEq Middle] [SampleableType Middle]

/-- Each constructor records one actual raw handler invocation and its
complete external query segment, followed by the actual subsequent steps. -/
inductive Steps : Cache Outer Middle → QueryLog (spec Outer Middle) →
    QueryLog (externalSpec Outer Middle) → Cache Outer Middle → Prop
  | nil (cache) : Steps cache [] [] cache
  | cons (cache : Cache Outer Middle) (query : Outer ⊕ Middle) (value : Middle)
      (next : Cache Outer Middle) (head : QueryLog (externalSpec Outer Middle))
      (raw : QueryLog (spec Outer Middle)) (rest : QueryLog (externalSpec Outer Middle))
      (final : Cache Outer Middle)
      (step : ((value, next), head) ∈ support ((external query).run cache).withQueryLog)
      (tail : Steps next raw rest final) : Steps cache (⟨query, value⟩ :: raw) (head ++ rest) final

/-- Reification retains exactly both logs from the supported execution. -/
theorem execution_steps {Result : Type} (client : OracleComp (spec Outer Middle) Result)
    (cache : Cache Outer Middle)
    (result : ((Result × QueryLog (spec Outer Middle)) × Cache Outer Middle) ×
      QueryLog (externalSpec Outer Middle))
    (execution : result ∈ support ((simulateQ external client.withQueryLog).run cache).withQueryLog) :
    Steps cache result.1.1.2 result.2 result.1.2 := by
  induction client using OracleComp.inductionOn generalizing cache result with
  | pure returned =>
    simp only [withQueryLog_pure, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at execution
    subst result
    exact Steps.nil cache
  | query_bind query next ih =>
    rw [FlatAgreement.logged_query] at execution
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, simulateQ_map,
      StateT.run_map, withQueryLog_bind, FlatQueryLog.logged_map,
      mem_support_bind_iff, support_map, Set.mem_image] at execution
    obtain ⟨head, headMember, tail, tailMember, rfl⟩ := execution
    obtain ⟨actualTail, tailMember, rfl⟩ := tailMember
    exact Steps.cons cache query head.1.1 head.1.2 head.2 actualTail.1.1.2 actualTail.2 actualTail.1.2
      headMember (ih head.1.1 head.1.2 actualTail tailMember)

/-- Cutting at an exact raw-log position cuts the same external log into
the corresponding complete handler segments. -/
theorem split_steps (cache final : Cache Outer Middle)
    (before after : QueryLog (spec Outer Middle)) (log : QueryLog (externalSpec Outer Middle))
    (steps : Steps cache (before ++ after) log final) :
    ∃ middle left right, log = left ++ right ∧
      Steps cache before left middle ∧ Steps middle after right final := by
  induction before generalizing cache log with
  | nil => exact ⟨cache, [], log, rfl, Steps.nil cache, steps⟩
  | cons entry before ih =>
    cases steps with
    | cons cache query value next head raw rest final headStep tailSteps =>
      obtain ⟨middle, left, right, equal, first, last⟩ := ih next rest tailSteps
      refine ⟨middle, head ++ left, right, ?_, Steps.cons _ _ _ _ _ _ _ _ headStep first, last⟩
      simp only [equal, List.append_assoc]

def NoOwners (targets : Fin 9 → Outer) (cache : Cache Outer Middle) : Prop :=
  ∀ middle gate, cache.owner middle ≠ some (targets gate)

def NoReads (targets : Fin 9 → Outer) (log : QueryLog (externalSpec Outer Middle)) : Prop :=
  ∀ gate, ¬ Queried (targets gate) log

omit [DecidableEq Outer] [DecidableEq Middle] [SampleableType Middle] in
theorem private_no_reads {Result : Type} (client : ProbComp Result)
    (result : Result × QueryLog (externalSpec Outer Middle))
    (present : result ∈ support (liftComp client (externalSpec Outer Middle)).withQueryLog)
    (outer : Outer) : ¬ Queried outer result.2 := by
  rw [withQueryLog_liftComp_left, support_map] at present
  obtain ⟨sample, _, rfl⟩ := present
  rintro ⟨value, member⟩
  obtain ⟨entry, _, equal⟩ := List.mem_map.mp member
  have impossible := congrArg Sigma.fst equal
  cases impossible

omit [DecidableEq Outer] [DecidableEq Middle] [SampleableType Middle] in
theorem private_map_no_reads {Value Result : Type} (client : ProbComp Value) (transform : Value → Result)
    (result : Result × QueryLog (externalSpec Outer Middle))
    (present : result ∈ support (transform <$> liftComp client (externalSpec Outer Middle)).withQueryLog)
    (outer : Outer) : ¬ Queried outer result.2 := by
  rw [FlatQueryLog.logged_map, support_map] at present
  obtain ⟨sample, supported, rfl⟩ := present
  exact private_no_reads client sample supported outer

/-- A recorded external flat read is issued only by an inner raw query
whose actual initial owner is that exact flat input. -/
theorem step_read_owner (query : Outer ⊕ Middle) (cache : Cache Outer Middle)
    (result : (Middle × Cache Outer Middle) × QueryLog (externalSpec Outer Middle))
    (present : result ∈ support ((external query).run cache).withQueryLog)
    (outer : Outer) (read : Queried outer result.2) :
    ∃ middle, query = .inr middle ∧ cache.owner middle = some outer := by
  cases query with
  | inl input =>
    change result ∈ support (externalFirst input cache).withQueryLog at present
    cases found : cache.first input with
    | some answer =>
      simp only [externalFirst, found, withQueryLog_pure, mem_support_pure_iff] at present
      subst result
      obtain ⟨_, impossible⟩ := read
      cases impossible
    | none =>
      simp only [externalFirst, found] at present
      exact False.elim (private_map_no_reads ($ᵗ Middle) _ result present outer read)
  | inr middle =>
    change result ∈ support (externalSecond middle cache).withQueryLog at present
    cases owner : cache.owner middle with
    | none =>
      cases found : cache.second middle with
      | some answer =>
        simp only [externalSecond, owner, found, withQueryLog_pure, mem_support_pure_iff] at present
        subst result
        obtain ⟨_, impossible⟩ := read
        cases impossible
      | none =>
        simp only [externalSecond, owner, found] at present
        exact False.elim (private_map_no_reads ($ᵗ Middle) _ result present outer read)
    | some assigned =>
      cases found : cache.flat assigned with
      | some answer =>
        simp only [externalSecond, owner, found, withQueryLog_pure, mem_support_pure_iff] at present
        subst result
        obtain ⟨_, impossible⟩ := read
        cases impossible
      | none =>
        simp only [externalSecond, owner, found, FlatQueryLog.logged_map, withQueryLog_query,
          support_map, Set.mem_image, mem_support_bind_iff, mem_support_pure_iff] at present
        obtain ⟨answerLog, ⟨answer, _, sameLog⟩, same⟩ := present
        subst answerLog
        subst result
        obtain ⟨value, member⟩ := read
        have equal := congrArg Sigma.fst (List.mem_singleton.mp member)
        have same : outer = assigned := Sum.inr.inj equal
        exact ⟨middle, rfl, same ▸ owner⟩

theorem step_no_reads (targets : Fin 9 → Outer) (query : Outer ⊕ Middle) (cache : Cache Outer Middle)
    (owners : NoOwners targets cache)
    (result : (Middle × Cache Outer Middle) × QueryLog (externalSpec Outer Middle))
    (present : result ∈ support ((external query).run cache).withQueryLog) :
    NoReads targets result.2 := by
  intro gate read
  obtain ⟨middle, _, owner⟩ := step_read_owner query cache result present (targets gate) read
  exact owners middle gate owner

theorem second_owner (input : Middle) (cache : Cache Outer Middle)
    (result : Middle × Cache Outer Middle) (present : result ∈ support (externalSecond input cache)) :
    result.2.owner = cache.owner := by
  cases owner : cache.owner input with
  | none =>
    cases found : cache.second input with
    | some value =>
      simp only [externalSecond, owner, found, mem_support_pure_iff] at present
      subst result
      rfl
    | none =>
      simp only [externalSecond, owner, found, support_map, Set.mem_image] at present
      obtain ⟨value, _, rfl⟩ := present
      rfl
  | some outer =>
    cases found : cache.flat outer with
    | some value =>
      simp only [externalSecond, owner, found, mem_support_pure_iff] at present
      subst result
      rfl
    | none =>
      simp only [externalSecond, owner, found, support_map, Set.mem_image] at present
      obtain ⟨value, _, rfl⟩ := present
      rfl

theorem step_no_owners (targets : Fin 9 → Outer) (query : Outer ⊕ Middle) (cache : Cache Outer Middle)
    (owners : NoOwners targets cache) (avoids : ∀ gate, query ≠ .inl (targets gate))
    (result : Middle × Cache Outer Middle) (present : result ∈ support ((external query).run cache)) :
    NoOwners targets result.2 := by
  cases query with
  | inr input =>
    intro middle gate
    rw [second_owner input cache result present]
    exact owners middle gate
  | inl input =>
    change result ∈ support (externalFirst input cache) at present
    cases found : cache.first input with
    | some value =>
      simp only [externalFirst, found, mem_support_pure_iff] at present
      subst result
      exact owners
    | none =>
      simp only [externalFirst, found, support_map, Set.mem_image] at present
      obtain ⟨value, _, rfl⟩ := present
      intro middle gate
      by_cases same : middle = value
      · subst middle
        simp only [recordFirst, Function.update_self, ne_eq, Option.some.injEq]
        exact fun equal => avoids gate (congrArg Sum.inl equal)
      · simpa only [recordFirst, Function.update_of_ne same] using owners middle gate

/-- Before any canonical outer query, owners cannot name that block and
every actual external segment avoids its flat cells. No good-cache premise
is needed: this is an exact structural property of the handler. -/
theorem steps_no_reads (targets : Fin 9 → Outer) (cache final : Cache Outer Middle)
    (raw : QueryLog (spec Outer Middle)) (log : QueryLog (externalSpec Outer Middle))
    (steps : Steps cache raw log final) (owners : NoOwners targets cache)
    (free : FirstCanonicalBlock.Free targets raw) : NoOwners targets final ∧ NoReads targets log := by
  induction steps with
  | nil cache => exact ⟨owners, fun _ ⟨_, impossible⟩ => by cases impossible⟩
  | cons cache query value next head raw rest final headStep tailSteps ih =>
    have afterOwners := step_no_owners targets query cache owners (free ⟨query, value⟩ (by simp)) (value, next)
      (FlatQueryLog.logged_projection _ _ headStep)
    have headFree := step_no_reads targets query cache owners ((value, next), head) headStep
    have tailFree : FirstCanonicalBlock.Free targets raw := fun entry member gate =>
      free entry (List.mem_cons_of_mem _ member) gate
    have after := ih afterOwners tailFree
    refine ⟨after.1, ?_⟩
    rintro gate ⟨answer, member⟩
    rcases List.mem_append.mp member with early | late
    · exact headFree gate ⟨answer, early⟩
    · exact after.2 gate ⟨answer, late⟩

/-- Earliest-of-nine selection cuts the same full execution at the exact
raw boundary. Its corresponding external prefix contains no read of any
flat coordinate in the block, including reads routed through inner owners.
The original result, both complete logs and final cache remain parameters
of this theorem; nothing is rerun or replaced. -/
theorem first_block_external {Result : Type} (table : Outer → Middle)
    (client : OracleComp (spec Outer Middle) Result)
    (result : ((Result × QueryLog (spec Outer Middle)) × Cache Outer Middle) ×
      QueryLog (externalSpec Outer Middle))
    (execution : result ∈ support (simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn table))
      (program client.withQueryLog).withQueryLog)) (targets : Fin 9 → Outer)
    (present : ∃ gate value,
      (⟨Sum.inl (targets gate), value⟩ : Sigma (spec Outer Middle)) ∈ result.1.1.2) :
    ∃ gate value before after middle left right,
      result.1.1.2 = before ++ ⟨Sum.inl (targets gate), value⟩ :: after ∧
      FirstCanonicalBlock.Free targets before ∧ result.2 = left ++ right ∧
      Steps (empty Outer Middle) before left middle ∧
      Steps middle (⟨Sum.inl (targets gate), value⟩ :: after) right result.1.2 ∧
      NoOwners targets middle ∧ NoReads targets left := by
  have structural := support_simulateQ_subset _ _ execution
  have steps := execution_steps client (empty Outer Middle) result structural
  obtain ⟨gate, value, before, after, split, free⟩ := FirstCanonicalBlock.first_nine targets result.1.1.2 present
  rw [split] at steps
  obtain ⟨middle, left, right, externalSplit, prefixSteps, suffixSteps⟩ :=
    split_steps (empty Outer Middle) result.1.2 before _ result.2 steps
  have emptyOwners : NoOwners targets (empty Outer Middle) := by
    intro input gate
    simp [empty]
  have noReads := steps_no_reads targets (empty Outer Middle) middle before left prefixSteps emptyOwners free
  exact ⟨gate, value, before, after, middle, left, right, split, free, externalSplit,
    prefixSteps, suffixSteps, noReads.1, noReads.2⟩

end PQSBImprove.Security.ExternalPrefix
