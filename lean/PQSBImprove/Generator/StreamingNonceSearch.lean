/- The copied-prefix SHA optimization in the complete finite nonce loop.
The cache holds two concrete compression states, rebuilt only when the
sequence changes. Each locktime uses copies with the actual eight-byte
locktime/ALL suffix and a second SHA. The source prefilter decides whether
to write locktime and enter try_tx/items_ok; successful, limited and natural
returns preserve the exact mutable transaction fields and consumed prefix.

The theorem is about executable compression/padding and explicit finite
source control flow. It does not assume a hashlib correspondence, assert
native Python execution, or prove unbounded search termination. -/
import PQSBImprove.Generator.IncrementalSigningHash
import PQSBImprove.Generator.SourceSigning

namespace PQSBImprove.Generator.StreamingNonceSearch
open Selection Encoding Curve Segwit KeyMaterial UniqueSigning Sighash
open VCVio.Algorithms.FirstSuccess

structure Template where
  context : Context
  before : Bytes
  after : Bytes

structure Saved where
  sequence : UInt32
  before : Hash.StreamingSHA256.State
  after : Hash.StreamingSHA256.State

def prepare (template : Template) (sequence : UInt32) : Saved :=
  ⟨sequence, IncrementalSigningHash.savedState template.context sequence template.before,
    IncrementalSigningHash.savedState template.context sequence template.after⟩

def Saved.Valid (template : Template) (saved : Saved) : Prop :=
  saved.before = IncrementalSigningHash.savedState template.context saved.sequence template.before ∧
    saved.after = IncrementalSigningHash.savedState template.context saved.sequence template.after

def Valid (template : Template) : Option Saved → Prop
  | none => True
  | some saved => saved.Valid template

/-- The original saved pair is reused throughout one sequence group. -/
def ensure (template : Template) (sequence : UInt32) : Option Saved → Saved
  | none => prepare template sequence
  | some saved => if saved.sequence = sequence then saved else prepare template sequence

theorem ensure_valid (template : Template) (sequence : UInt32) (cache : Option Saved)
    (valid : Valid template cache) :
    (ensure template sequence cache).Valid template ∧ (ensure template sequence cache).sequence = sequence := by
  cases cache with
  | none => exact ⟨⟨rfl, rfl⟩, rfl⟩
  | some saved =>
      simp only [ensure]
      split
      next same => exact ⟨valid, same⟩
      next => exact ⟨⟨rfl, rfl⟩, rfl⟩

theorem reuse (template : Template) (saved : Saved) :
    ensure template saved.sequence (some saved) = saved := by simp only [ensure, ↓reduceIte]

theorem changed (template : Template) (sequence : UInt32) (saved : Saved)
    (different : saved.sequence ≠ sequence) :
    ensure template sequence (some saved) = prepare template sequence := by simp only [ensure, different, ↓reduceIte]

/-- Rebuilding at an outer-loop sequence uses precisely the two source
preimage slices. Their saved states do not depend on the stale/current
locktime present before the first prefilter at that sequence. -/
theorem prepare_source (template : Template) (sequence currentLocktime : UInt32) :
    let current := template.context.withNonce sequence currentLocktime
    let beforeBytes := preimage Hash.hash256 current template.before 1
    let afterBytes := preimage Hash.hash256 current template.after 1
    (prepare template sequence).before = Hash.StreamingSHA256.update Hash.StreamingSHA256.initial
        (beforeBytes.take (beforeBytes.length - 8)) ∧
      (prepare template sequence).after = Hash.StreamingSHA256.update Hash.StreamingSHA256.initial
        (afterBytes.take (afterBytes.length - 8)) := by
  dsimp only
  rw [IncrementalSigningHash.source_prefix_slice, IncrementalSigningHash.source_prefix_slice]
  unfold prepare IncrementalSigningHash.savedState
  dsimp only
  constructor
  · exact congrArg (Hash.StreamingSHA256.update Hash.StreamingSHA256.initial)
      (IncrementalSigningHash.prefix_locktime Hash.hash256 template.context sequence _ _ template.before)
  · exact congrArg (Hash.StreamingSHA256.update Hash.StreamingSHA256.initial)
      (IncrementalSigningHash.prefix_locktime Hash.hash256 template.context sequence _ _ template.after)

/-- Production locktime indices within one outer-loop group share their
sequence and therefore reuse the identical saved pair, without hashing it. -/
theorem reuse_group (template : Template) (left right : NonceSchedule.Attempt) (saved : Saved)
    (group : left.val / NonceSchedule.locktimeCount = right.val / NonceSchedule.locktimeCount)
    (stored : saved.sequence = NonceSchedule.sequence left) :
    ensure template (NonceSchedule.sequence right) (some saved) = saved := by
  have same : NonceSchedule.sequence left = NonceSchedule.sequence right := by
    simp only [NonceSchedule.sequence, NonceSchedule.counter, group]
  simp only [ensure, stored, same, ↓reduceIte]

/-- Only the copied accumulator receives the suffix; the saved state is
not updated. Finalization uses the existing concrete padding/compression. -/
def finish (state : Hash.StreamingSHA256.State) (locktime : UInt32) : Fin 32 → UInt8 :=
  Hash.sha256 (Hash.StreamingSHA256.finish
    (Hash.StreamingSHA256.update (Hash.StreamingSHA256.copy state)
      (IncrementalSigningHash.suffixBytes locktime)))

theorem finish_saved (context : Context) (sequence locktime : UInt32) (script : Bytes) :
    finish (IncrementalSigningHash.savedState context sequence script) locktime =
      Sighash.digest Hash.hash256 (context.withNonce sequence locktime) script 1 :=
  IncrementalSigningHash.digest_eq context sequence locktime script

def number (state : Hash.StreamingSHA256.State) (locktime : UInt32) : Nat :=
  unsigned (List.ofFn (finish state locktime))

theorem numbers (template : Template) (saved : Saved) (locktime : UInt32)
    (valid : saved.Valid template) :
    number saved.before locktime = unsigned (digestBytes Hash.hash256
      (template.context.withNonce saved.sequence locktime) template.before 1) ∧
    number saved.after locktime = unsigned (digestBytes Hash.hash256
      (template.context.withNonce saved.sequence locktime) template.after 1) := by
  simp only [number, valid.1, valid.2, finish_saved, digestBytes]
  exact ⟨trivial, trivial⟩

def template (base : Context) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (strict : Fin 8) : Template :=
  ⟨base, actualGateContext pool first pub strict.castSucc, actualGateContext pool first pub strict.succ⟩

/-- The same z1-z0 prefix orientation as the source: before minus after. -/
def prefilter (cells : Equiv.Perm Cell) (offsets : Cell → Offset) (length : Nat)
    (saved : Saved) (locktime : UInt32) : Bool :=
  decide ((((((number saved.before locktime : Int) - (number saved.after locktime : Int)) %
    (scalarOrder : Int)).toNat) >>> NearKeys.shift (upperBound length)) ∈
      NearKeys.nearKeys (NearKeys.signedKeys cells offsets) (upperBound length) 0)

/-- Concrete copied hashes determine exactly the already verified source
prefilter, with the same BIP143 fields and exact byte contexts. -/
theorem prefilter_eq (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    (base : Context) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (strict : Fin 8)
    (attempt : NonceSchedule.Attempt) (cache : Option Saved)
    (valid : Valid (template base pool first pub strict) cache) :
    prefilter cells offsets (gateLimit first strict)
      (ensure (template base pool first pub strict) (NonceSchedule.sequence attempt) cache)
      (NonceSchedule.locktime attempt) =
    NonceSearch.prefilter cells offsets (gateLimit first) strict
      (MutableSearchWitness.blocks Hash.hash256 base pool first pub attempt) := by
  have ready := ensure_valid (template base pool first pub strict) (NonceSchedule.sequence attempt) cache valid
  have values := numbers (template base pool first pub strict) _ (NonceSchedule.locktime attempt) ready.1
  rw [ready.2] at values
  unfold prefilter
  rw [values.1, values.2]
  simp only [NonceSearch.prefilter, NonceSearch.digestWords,
    MutableSearchWitness.blocks, SearchWitness.block, Curve.environment, ECDSA.Environment.messageNat,
    template, NonceSchedule.context]
  rfl

abbrev Output := Result NonceSchedule.Attempt (List Candidate) × MutableNonceSearch.State

/-- Independent loop with explicit saved hash states. A prefilter miss
skips the full candidate checker and leaves the locktime untouched, except
for the source's final positive-limit write. Success precedes that limit. -/
def run (cells : Equiv.Perm Cell) (offsets : Cell → Offset) (base : Context)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (strict : Fin 8) (forceLast : Bool) :
    (count : Nat) → (Fin count → NonceSchedule.Attempt) → MutableNonceSearch.State → Option Saved → Output × Option Saved
  | 0, _, state, cache => ((.exhausted [], state), cache)
  | count + 1, attempts, state, cache =>
      let attempt := attempts 0
      let saved := ensure (template base pool first pub strict) (NonceSchedule.sequence attempt) cache
      let passes := prefilter cells offsets (gateLimit first strict) saved (NonceSchedule.locktime attempt)
      let current : MutableNonceSearch.State :=
        ⟨NonceSchedule.sequence attempt, if passes then NonceSchedule.locktime attempt else state.locktime⟩
      let selected := if passes then NonceSearch.checkedAttempt cells offsets (gateLimit first)
        (MutableSearchWitness.blocks Hash.hash256 base pool first pub attempt) else none
      match selected with
      | some candidates => ((.success candidates 1 [attempt], current), some saved)
      | none =>
          let updated := if forceLast && count == 0 then
            {current with locktime := NonceSchedule.locktime attempt} else current
          let later := run cells offsets base pool first pub strict forceLast count
            (fun index => attempts index.succ) updated (some saved)
          ((later.1.1.prepend attempt, later.1.2), later.2)

attribute [local irreducible] prefilter NonceSearch.prefilter NonceSearch.checkedAttempt
  MutableSearchWitness.blocks ensure

/-- The full result and mutable state agree, including every failed
attempt and limit/exhaustion branch. The returned saved cache remains valid. -/
theorem run_refines (cells : Equiv.Perm Cell) (offsets : Cell → Offset) (base : Context)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (strict : Fin 8) (forceLast : Bool)
    (count : Nat) (attempts : Fin count → NonceSchedule.Attempt) (state : MutableNonceSearch.State)
    (cache : Option Saved) (valid : Valid (template base pool first pub strict) cache) :
    (run cells offsets base pool first pub strict forceLast count attempts state cache).1 =
      MutableNonceSearch.run MutableNonceSearch.nonce
        (fun attempt => NonceSearch.prefilter cells offsets (gateLimit first) strict
          (MutableSearchWitness.blocks Hash.hash256 base pool first pub attempt))
        (fun attempt => NonceSearch.checkedAttempt cells offsets (gateLimit first)
          (MutableSearchWitness.blocks Hash.hash256 base pool first pub attempt))
        forceLast count attempts state ∧
      Valid (template base pool first pub strict)
        (run cells offsets base pool first pub strict forceLast count attempts state cache).2 := by
  induction count generalizing state cache with
  | zero => exact ⟨rfl, valid⟩
  | succ count ih =>
      have ready := ensure_valid (template base pool first pub strict) (NonceSchedule.sequence (attempts 0)) cache valid
      have same := prefilter_eq cells offsets base pool first pub strict (attempts 0) cache valid
      simp only [run, same, MutableNonceSearch.run, MutableNonceSearch.accepted,
        MutableNonceSearch.step, MutableNonceSearch.nonce]
      cases selected : (if NonceSearch.prefilter cells offsets (gateLimit first) strict
          (MutableSearchWitness.blocks Hash.hash256 base pool first pub (attempts 0)) then
        NonceSearch.checkedAttempt cells offsets (gateLimit first)
          (MutableSearchWitness.blocks Hash.hash256 base pool first pub (attempts 0)) else none) with
      | some candidates => exact ⟨rfl, ready.1⟩
      | none =>
        let current : MutableNonceSearch.State := ⟨NonceSchedule.sequence (attempts 0),
          if NonceSearch.prefilter cells offsets (gateLimit first) strict
              (MutableSearchWitness.blocks Hash.hash256 base pool first pub (attempts 0)) then
            NonceSchedule.locktime (attempts 0) else state.locktime⟩
        let updated := if forceLast && count == 0 then
          {current with locktime := NonceSchedule.locktime (attempts 0)} else current
        have tail := ih (fun index => attempts index.succ) updated
          (some (ensure (template base pool first pub strict) (NonceSchedule.sequence (attempts 0)) cache)) ready.1
        change _ = _ ∧ _
        exact ⟨by rw [tail.1], tail.2⟩

/-- The production finite schedule starts with no saved prefix pair. -/
def search (cells : Equiv.Perm Cell) (offsets : Cell → Offset) (base : Context)
    (first : Nat) (pub : Bytes) (strict : Fin 8) (limit : Option Nat) : Output × Option Saved :=
  run cells offsets base (referencePool Hash.scriptHash (ReferenceKeys.references cells offsets)) first pub strict
    (MutableNonceSearch.limitReached limit) (NonceSearch.limitCount limit) (NonceSearch.attemptPrefix limit)
    (MutableNonceSearch.State.ofContext base) none

/-- Exact first-success payload, attempt number, consumed prefix and final
transaction fields coincide with the source search used by SourceSigning. -/
theorem search_eq (cells : Equiv.Perm Cell) (offsets : Cell → Offset) (base : Context)
    (first : Nat) (pub : Bytes) (strict : Fin 8) (limit : Option Nat) :
    (search cells offsets base first pub strict limit).1 =
      MutableSearchWitness.search cells offsets Hash.hash256 base first pub strict limit := by
  exact (run_refines cells offsets base _ first pub strict (MutableNonceSearch.limitReached limit)
    (NonceSearch.limitCount limit) (NonceSearch.attemptPrefix limit) (MutableNonceSearch.State.ofContext base)
    none trivial).1

theorem search_cache_valid (cells : Equiv.Perm Cell) (offsets : Cell → Offset) (base : Context)
    (first : Nat) (pub : Bytes) (strict : Fin 8) (limit : Option Nat) :
    Valid (template base (referencePool Hash.scriptHash (ReferenceKeys.references cells offsets)) first pub strict)
      (search cells offsets base first pub strict limit).2 :=
  (run_refines cells offsets base _ first pub strict (MutableNonceSearch.limitReached limit)
    (NonceSearch.limitCount limit) (NonceSearch.attemptPrefix limit) (MutableNonceSearch.State.ofContext base)
    none trivial).2

/-- Reaching an effective positive limit still writes the final attempted
locktime, including when its streamed prefilter rejects before try_tx. -/
theorem limited_state (cells : Equiv.Perm Cell) (offsets : Cell → Offset) (base : Context)
    (first : Nat) (pub : Bytes) (strict : Fin 8) (limit : Option Nat)
    (limited : MutableNonceSearch.limitReached limit = true)
    (failed : (search cells offsets base first pub strict limit).1.1.output = none) :
    (search cells offsets base first pub strict limit).1.2 =
      MutableNonceSearch.nonce (MutableNonceSearch.lastAttempt limit) := by
  rw [search_eq] at failed ⊢
  exact MutableNonceSearch.search_limited_state cells offsets (gateLimit first) strict limit
    (MutableSearchWitness.blocks Hash.hash256 base
      (referencePool Hash.scriptHash (ReferenceKeys.references cells offsets)) first pub)
    (MutableNonceSearch.State.ofContext base) limited failed

/-- Whole signing orchestration uses the optimized loop, while retaining
its private saved states separately from the source-visible return. -/
def signing (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    (base : Context) (first : Nat) (strict : Fin 8) (limit : Option Nat)
    (fuel secret : Nat) (oldLeft : Option Nat) : SourceSigning.Execution × Option Saved :=
  match SourceIntegerSign.publicKey secret with
  | none => (⟨none, none, .ofContext base, ⟨oldLeft, none⟩⟩, none)
  | some keyValue =>
    let streamed := search cells offsets base first keyValue.bytes strict limit
    let output : SourceSigning.Execution := match streamed.1.1 with
      | .exhausted _ => ⟨some keyValue, some streamed.1.1, streamed.1.2, ⟨oldLeft, none⟩⟩
      | .success candidates _ _ =>
        ⟨some keyValue, some streamed.1.1, streamed.1.2,
          SourceSigning.assemble cells offsets (streamed.1.2.apply base)
            first keyValue.bytes fuel secret candidates oldLeft⟩
    (output, streamed.2)

/-- Failure and success, final nonce fields, candidates, plan count and
the complete actual wire all coincide; only the saved SHA cache is hidden. -/
theorem signing_eq (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    (base : Context) (first : Nat) (strict : Fin 8) (limit : Option Nat)
    (fuel secret : Nat) (oldLeft : Option Nat) :
    (signing cells offsets base first strict limit fuel secret oldLeft).1 =
      SourceSigning.run cells offsets base first strict limit fuel secret oldLeft := by
  unfold signing SourceSigning.run
  cases key : SourceIntegerSign.publicKey secret with
  | none => rfl
  | some keyValue =>
      simp only [search_eq]
      rfl

end PQSBImprove.Generator.StreamingNonceSearch
