/- Mutable nonce-field semantics of implementation-app/qsb2/p2wsh.py
Lock.search, inherited by TagLock. Sequence changes at the outer loop;
locktime changes only after a prefilter hit or a positive-limit return.
In particular, natural exhaustion need not leave the final attempted
locktime in the transaction.

The model retains the existing exact attempt result and separately proves
the final field state. Repeating an idempotent sequence assignment within
its outer-loop group has the same field effect. This is a source-shaped
refinement, not a Python frontend/runtime or hashlib implementation proof.
State.apply parameterizes the selected input; the production call uses zero. -/
import PQSBImprove.Generator.NonceSearch

namespace PQSBImprove.Generator.MutableNonceSearch
open Selection Sighash NonceSearch TransactionSearch
open VCVio.Algorithms.FirstSuccess

structure State where
  sequence : UInt32
  locktime : UInt32
  deriving DecidableEq, Repr

def State.ofContext (context : Context) : State := ⟨context.input.sequence, context.tx.locktime⟩
def State.apply (state : State) (context : Context) : Context :=
  context.withNonce state.sequence state.locktime

@[simp] theorem applied_sequence (state : State) (context : Context) :
    (state.apply context).input.sequence = state.sequence := Context.withNonce_sequence _ _ _

@[simp] theorem applied_locktime (state : State) (context : Context) :
    (state.apply context).tx.locktime = state.locktime := rfl

theorem applied_other_fields (state : State) (context : Context) :
    (state.apply context).input.previous = context.input.previous ∧
      (state.apply context).inputIndex.val = context.inputIndex.val ∧
      (state.apply context).amount = context.amount ∧
      (state.apply context).tx.outputs = context.tx.outputs ∧
      (state.apply context).tx.version = context.tx.version :=
  ⟨Context.withNonce_outpoint _ _ _, rfl, rfl, rfl, rfl⟩

section Generic
variable {Attempt Payload : Type}

def step (nonce : Attempt → State) (prefilter : Attempt → Bool) (attempt : Attempt) (state : State) : State :=
  ⟨(nonce attempt).sequence, if prefilter attempt then (nonce attempt).locktime else state.locktime⟩

def accepted (prefilter : Attempt → Bool) (check : Attempt → Option Payload) (attempt : Attempt) : Option Payload :=
  if prefilter attempt then check attempt else none

/-- A source-shaped finite loop. forceLast means this prefix ends because
of a positive user limit, rather than natural schedule exhaustion. Success
returns before the limit branch, exactly as in the source. -/
def run (nonce : Attempt → State) (prefilter : Attempt → Bool) (check : Attempt → Option Payload)
    (forceLast : Bool) : (count : Nat) → (Fin count → Attempt) → State →
      Result Attempt Payload × State
  | 0, _, state => (.exhausted [], state)
  | count + 1, attempts, state =>
      let attempt := attempts 0
      let current := step nonce prefilter attempt state
      match accepted prefilter check attempt with
      | some value => (.success value 1 [attempt], current)
      | none =>
          let updated := if forceLast && count == 0 then
            {current with locktime := (nonce attempt).locktime} else current
          let tail := run nonce prefilter check forceLast count (fun index => attempts index.succ) updated
          (tail.1.prepend attempt, tail.2)

/-- All return metadata agrees with the existing indexed first-success
semantics: payload, successful attempt, consumed prefix, and exhaustion. -/
theorem result_eq (nonce : Attempt → State) (prefilter : Attempt → Bool) (check : Attempt → Option Payload)
    (forceLast : Bool) (count : Nat) (attempts : Fin count → Attempt) (state : State) :
    (run nonce prefilter check forceLast count attempts state).1 =
      indexed (m := Id) (accepted prefilter check) count attempts := by
  induction count generalizing state with
  | zero => rfl
  | succ count ih =>
    rw [run, indexed_id_succ]
    cases found : accepted prefilter check (attempts 0) with
    | some value => rfl
    | none => exact congrArg (Result.prepend (attempts 0)) (ih _ _)

/-- The successful consumed nonce is exactly the mutable state returned by
the loop. This follows from the real prefilter branch, not from pretending
that every failed attempt updated locktime. -/
theorem success_state (nonce : Attempt → State) (prefilter : Attempt → Bool) (check : Attempt → Option Payload)
    (forceLast : Bool) (count : Nat) (attempts : Fin count → Attempt) (state : State)
    (payload : Payload) (number : Nat) (consumed : List Attempt)
    (found : (run nonce prefilter check forceLast count attempts state).1 = .success payload number consumed) :
    ∃ attempt ∈ consumed, accepted prefilter check attempt = some payload ∧
      (run nonce prefilter check forceLast count attempts state).2 = nonce attempt := by
  induction count generalizing state number consumed with
  | zero => cases found
  | succ count ih =>
    simp only [run] at found ⊢
    cases first : accepted prefilter check (attempts 0) with
    | some value =>
      simp only [first] at found ⊢
      obtain ⟨rfl, rfl, rfl⟩ := Result.success.inj found
      refine ⟨attempts 0, by simp, first, ?_⟩
      have passes : prefilter (attempts 0) = true := by
        unfold accepted at first
        split at first <;> simp_all
      simp only [step, passes, ↓reduceIte]
    | none =>
      simp only [first] at found ⊢
      generalize tailEq : run nonce prefilter check forceLast count
        (fun index => attempts index.succ)
        (if forceLast && count == 0 then
          {step nonce prefilter (attempts 0) state with locktime := (nonce (attempts 0)).locktime}
          else step nonce prefilter (attempts 0) state) = tail at found ⊢
      cases tail with
      | mk result last =>
        cases result with
        | exhausted draws => cases found
        | success value attempt draws =>
          obtain ⟨rfl, rfl, rfl⟩ := Result.success.inj found
          have success := congrArg Prod.fst tailEq
          obtain ⟨selected, present, accepted, exactState⟩ := ih _ _ _ _ success
          refine ⟨selected, by simp [present], accepted, ?_⟩
          simpa only [tailEq] using exactState

theorem failure_iff (nonce : Attempt → State) (prefilter : Attempt → Bool) (check : Attempt → Option Payload)
    (forceLast : Bool) (count : Nat) (attempts : Fin count → Attempt) (state : State) :
    (run nonce prefilter check forceLast count attempts state).1.output = none ↔
      ∀ index, accepted prefilter check (attempts index) = none := by
  rw [result_eq, Security.FirstSuccess.indexed_output, List.findSome?_eq_none_iff]
  simp only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff]

/-- Natural exhaustion performs exactly the sequence assignments and
prefilter-selected locktime writes. It does not invent a final write. -/
theorem natural_failure_state (nonce : Attempt → State) (prefilter : Attempt → Bool)
    (check : Attempt → Option Payload) (count : Nat) (attempts : Fin count → Attempt) (state : State)
    (rejected : ∀ index, accepted prefilter check (attempts index) = none) :
    (run nonce prefilter check false count attempts state).2 =
      (List.ofFn attempts).foldl (fun before attempt => step nonce prefilter attempt before) state := by
  induction count generalizing state with
  | zero => rfl
  | succ count ih =>
    simp only [run, rejected, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      List.ofFn_succ, List.foldl_cons]
    exact ih _ _ (fun index => rejected index.succ)

/-- When every prefilter fails, natural exhaustion leaves the old
locktime intact even though sequence continues to advance. -/
theorem natural_no_hit_locktime (nonce : Attempt → State) (prefilter : Attempt → Bool)
    (check : Attempt → Option Payload) (count : Nat) (attempts : Fin count → Attempt) (state : State)
    (missed : ∀ index, prefilter (attempts index) = false) :
    (run nonce prefilter check false count attempts state).2.locktime = state.locktime := by
  induction count generalizing state with
  | zero => rfl
  | succ count ih =>
    simp only [run, accepted, missed, Bool.false_eq_true, ↓reduceIte, Bool.false_and]
    rw [ih _ _ (fun index => missed index.succ)]
    simp only [step, missed, Bool.false_eq_true, ↓reduceIte]

/-- A positive user limit returns the last attempted nonce even if its
prefilter failed. This differs from natural exhaustion. -/
theorem limited_failure_state (nonce : Attempt → State) (prefilter : Attempt → Bool)
    (check : Attempt → Option Payload) (count : Nat) (attempts : Fin (count + 1) → Attempt) (state : State)
    (rejected : ∀ index, accepted prefilter check (attempts index) = none) :
    (run nonce prefilter check true (count + 1) attempts state).2 = nonce (attempts (Fin.last count)) := by
  induction count generalizing state with
  | zero =>
    simp only [run, rejected, beq_self_eq_true, Bool.and_self, ↓reduceIte, step]
    rfl
  | succ count ih =>
    rw [run]
    simp only [rejected]
    exact ih _ _ (fun index => rejected index.succ)

theorem limited_failure_state_pos (nonce : Attempt → State) (prefilter : Attempt → Bool)
    (check : Attempt → Option Payload) (count : Nat) (positive : 0 < count)
    (attempts : Fin count → Attempt) (state : State)
    (rejected : ∀ index, accepted prefilter check (attempts index) = none) :
    (run nonce prefilter check true count attempts state).2 =
      nonce (attempts ⟨count - 1, by omega⟩) := by
  cases count with
  | zero => omega
  | succ count => exact limited_failure_state nonce prefilter check count attempts state rejected

/-- Map observed draws without changing successful position or payload. -/
def mapDraws {Draw : Type} (transform : Attempt → Draw) : Result Attempt Payload → Result Draw Payload
  | .success value number draws => .success value number (draws.map transform)
  | .exhausted draws => .exhausted (draws.map transform)

theorem mapDraws_indexed {Draw : Type} (transform : Attempt → Draw) (check : Draw → Option Payload)
    (count : Nat) (attempts : Fin count → Attempt) :
    mapDraws transform (indexed (m := Id) (fun attempt => check (transform attempt)) count attempts) =
      indexed (m := Id) check count (fun index => transform (attempts index)) := by
  induction count with
  | zero => rfl
  | succ count ih =>
    rw [indexed_id_succ, indexed_id_succ]
    cases check (transform (attempts 0)) with
    | some value => rfl
    | none =>
      rw [← ih]
      cases indexed (m := Id) (fun attempt => check (transform attempt)) count (fun index => attempts index.succ) <;> rfl

end Generic

def nonce (attempt : NonceSchedule.Attempt) : State :=
  ⟨NonceSchedule.sequence attempt, NonceSchedule.locktime attempt⟩

/-- Only a positive limit reached before or at the natural end forces the
last locktime write. None, zero, and limits beyond the schedule do not. -/
def limitReached : Option Nat → Bool
  | none => false
  | some limit => decide (0 < limit ∧ limit ≤ NonceSchedule.count)

theorem limitReached_iff (limit : Option Nat) :
    limitReached limit = true ↔ ∃ count, limit = some count ∧ 0 < count ∧ count ≤ NonceSchedule.count := by
  cases limit <;> simp [limitReached]

theorem limitCount_positive (limit : Option Nat) : 0 < limitCount limit := by
  have schedule : 0 < NonceSchedule.count := by decide
  cases limit with
  | none => exact schedule
  | some count =>
    cases count with
    | zero => exact schedule
    | succ count => exact Nat.lt_min.mpr ⟨Nat.zero_lt_succ _, schedule⟩

def lastAttempt (limit : Option Nat) : NonceSchedule.Attempt :=
  attemptPrefix limit ⟨limitCount limit - 1, by have := limitCount_positive limit; omega⟩

def search (cells : Equiv.Perm KeyMaterial.Cell) (offsets : KeyMaterial.Cell → KeyMaterial.Offset)
    (lengths : Position → Nat) (first : Position) (limit : Option Nat)
    (blocks : NonceSchedule.Attempt → NonceSearch.Block) (state : State) :
    Result NonceSchedule.Attempt Assignment × State :=
  run nonce (fun attempt => NonceSearch.prefilter cells offsets lengths first (blocks attempt))
    (fun attempt => checkedAttempt cells offsets lengths (blocks attempt)) (limitReached limit)
    (limitCount limit) (attemptPrefix limit) state

/-- The actual generated callback, prefilter, nonce prefix, and limit
semantics recover every existing NonceSearch return observation exactly. -/
theorem search_result (cells : Equiv.Perm KeyMaterial.Cell) (offsets : KeyMaterial.Cell → KeyMaterial.Offset)
    (lengths : Position → Nat) (first : Position) (limit : Option Nat)
    (blocks : NonceSchedule.Attempt → NonceSearch.Block) (state : State) :
    mapDraws blocks (search cells offsets lengths first limit blocks state).1 =
      NonceSearch.search cells offsets lengths first limit blocks := by
  rw [search, result_eq]
  exact mapDraws_indexed blocks (preFilteredAttempt cells offsets lengths first)
    (limitCount limit) (attemptPrefix limit)

/-- On success, applying the final mutable fields yields exactly the
accepted scheduled transaction context, preserving index and UTXO amount. -/
theorem search_success_context (cells : Equiv.Perm KeyMaterial.Cell) (offsets : KeyMaterial.Cell → KeyMaterial.Offset)
    (lengths : Position → Nat) (first : Position) (limit : Option Nat)
    (blocks : NonceSchedule.Attempt → NonceSearch.Block) (context : Context)
    (payload : Assignment) (number : Nat) (consumed : List NonceSchedule.Attempt)
    (found : (search cells offsets lengths first limit blocks (State.ofContext context)).1 =
      .success payload number consumed) :
    ∃ attempt ∈ consumed,
      preFilteredAttempt cells offsets lengths first (blocks attempt) = some payload ∧
      (search cells offsets lengths first limit blocks (State.ofContext context)).2.apply context =
        NonceSchedule.context context attempt := by
  obtain ⟨attempt, member, accepted, stateEq⟩ := success_state nonce
    (fun attempt => NonceSearch.prefilter cells offsets lengths first (blocks attempt))
    (fun attempt => checkedAttempt cells offsets lengths (blocks attempt))
    (limitReached limit) (limitCount limit) (attemptPrefix limit) (State.ofContext context)
    payload number consumed found
  refine ⟨attempt, member, accepted, ?_⟩
  change (run _ _ _ _ _ _ _).2.apply context = _
  rw [stateEq]
  rfl

/-- Reaching an effective positive limit leaves the final attempted nonce,
even when that final attempt was rejected before try_tx. -/
theorem search_limited_state (cells : Equiv.Perm KeyMaterial.Cell) (offsets : KeyMaterial.Cell → KeyMaterial.Offset)
    (lengths : Position → Nat) (first : Position) (limit : Option Nat)
    (blocks : NonceSchedule.Attempt → NonceSearch.Block) (state : State)
    (limited : limitReached limit = true)
    (failed : (search cells offsets lengths first limit blocks state).1.output = none) :
    (search cells offsets lengths first limit blocks state).2 = nonce (lastAttempt limit) := by
  unfold search at failed ⊢
  rw [limited] at failed ⊢
  exact limited_failure_state_pos _ _ _ _ (limitCount_positive limit) _ _
    ((failure_iff _ _ _ _ _ _ _).mp failed)

/-- Natural exhaustion keeps exactly the last prefilter-triggered write,
expressed by a fold that also retains every attempted sequence update. -/
theorem search_natural_state (cells : Equiv.Perm KeyMaterial.Cell) (offsets : KeyMaterial.Cell → KeyMaterial.Offset)
    (lengths : Position → Nat) (first : Position) (limit : Option Nat)
    (blocks : NonceSchedule.Attempt → NonceSearch.Block) (state : State)
    (natural : limitReached limit = false)
    (failed : (search cells offsets lengths first limit blocks state).1.output = none) :
    (search cells offsets lengths first limit blocks state).2 =
      (List.ofFn (attemptPrefix limit)).foldl
        (fun before attempt => step nonce
          (fun attempt => NonceSearch.prefilter cells offsets lengths first (blocks attempt)) attempt before) state := by
  unfold search at failed ⊢
  rw [natural] at failed ⊢
  exact natural_failure_state _ _ _ _ _ _ ((failure_iff _ _ _ _ _ _ _).mp failed)

/-- A fully missed natural scan leaves the incoming transaction locktime
unchanged. There is no claim that failure leaves the whole transaction
unchanged: sequence still follows the outer loop. -/
theorem search_no_hit_locktime (cells : Equiv.Perm KeyMaterial.Cell) (offsets : KeyMaterial.Cell → KeyMaterial.Offset)
    (lengths : Position → Nat) (first : Position) (limit : Option Nat)
    (blocks : NonceSchedule.Attempt → NonceSearch.Block) (state : State)
    (natural : limitReached limit = false)
    (missed : ∀ index, NonceSearch.prefilter cells offsets lengths first (blocks (attemptPrefix limit index)) = false) :
    (search cells offsets lengths first limit blocks state).2.locktime = state.locktime := by
  unfold search
  rw [natural]
  exact natural_no_hit_locktime _ _ _ _ _ _ missed

end PQSBImprove.Generator.MutableNonceSearch
