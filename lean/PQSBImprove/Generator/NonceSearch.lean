/- The bounded Python nonce search, at the level of returned assignment,
attempt count and exhaustion. The exact near_keys prefilter precedes try_tx
and items_ok. First tag-plan cap behavior, signs and entry indices remain.
Consumed blocks are logical attempt records, not source hash-query logs.
Hashlib incremental states and the final mutable transaction state are not
modeled: Python updates locktime only on a prefilter hit or limit return.
No uniform nonce assumption or accelerated unbounded-loop claim is made. -/
import PQSBImprove.Generator.TransactionSearch
import PQSBImprove.Generator.NearKeys
import PQSBImprove.Security.OrderedTable
import PQSBImprove.Security.FixedQueries
import PQSBImprove.Sighash.NonceSeparation

namespace PQSBImprove.Generator.NonceSearch
open Selection Sighash Encoding KeyMaterial UniqueSigning TransactionSearch
open VCVio.Algorithms.FirstSuccess

abbrev Block := Security.FixedQueries.AllWords
abbrev Assignment := List Candidate

def digestWords (block : Block) : Coordinate → Nat := fun index => (block index).val

/-- The total extension is read only at positions 0 through 8 by an actual
eight-position assignment. Values outside that range are never witnesses. -/
def digestAt (block : Block) (index : Nat) : Nat :=
  if bounded : index < 9 then (block ⟨index, bounded⟩).val else 0

@[simp] theorem digestAt_before (block : Block) (position : Position) :
    digestAt block position.val = digestWords block position.castSucc := by
  simp only [digestAt, show position.val < 9 from by omega, ↓reduceDIte, digestWords]
  rfl

@[simp] theorem digestAt_after (block : Block) (position : Position) :
    digestAt block (position.val + 1) = digestWords block position.succ := by
  simp only [digestAt, show position.val + 1 < 9 from by omega, ↓reduceDIte, digestWords]
  rfl

/-- The exact post-try_tx filter from Lock.search, with generated scalar
keys and source items arithmetic. A rejected first plan is not retried here. -/
def checkedAttempt (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    (lengths : Position → Nat) (block : Block) : Option Assignment :=
  (sourceTry cells offsets lengths (digestWords block)).1.filter
    (SourceItems.itemsOk (digestAt block) (generated cells offsets))

theorem checkedAttempt_eq_some_iff (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    (lengths : Position → Nat) (block : Block) (output : Assignment) :
    checkedAttempt cells offsets lengths block = some output ↔
      (sourceTry cells offsets lengths (digestWords block)).1 = some output ∧
        SourceItems.itemsOk (digestAt block) (generated cells offsets) output = true := by
  exact Option.filter_eq_some_iff

/-- The source's reduced z1-z0 prefix at the selected strict position.
Here z1 is the before digest and z0 is the after digest. -/
def prefilter (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    (lengths : Position → Nat) (first : Position) (block : Block) : Bool :=
  decide ((((((digestWords block first.castSucc : Int) -
      (digestWords block first.succ : Int)) % (scalarOrder : Int)).toNat) >>>
        NearKeys.shift (upperBound (lengths first))) ∈
    NearKeys.nearKeys (NearKeys.signedKeys cells offsets) (upperBound (lengths first)) 0)

theorem sourceTry_length (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    (lengths : Position → Nat) (block : Block) (output : Assignment)
    (accepted : (sourceTry cells offsets lengths (digestWords block)).1 = some output) :
    output.length = 8 := by
  simpa only [List.length_ofFn] using
    (sourceTry_sound cells offsets lengths (digestWords block) output accepted).1.length_eq

/-- An accepted assignment has a real matches candidate at each original
position. The prefilter proof therefore uses the same ordered row and signs. -/
theorem sourceTry_prefilter (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    (lengths : Position → Nat) (first : Position) (supported : lengths first ≤ 59)
    (block : Block) (output : Assignment)
    (accepted : (sourceTry cells offsets lengths (digestWords block)).1 = some output) :
    prefilter cells offsets lengths first block = true := by
  have positions := (sourceTry_sound cells offsets lengths (digestWords block) output accepted).1
  have rowBound : first.val < (List.ofFn (candidates (digestWords block)
      (generatedLookup cells offsets lengths))).length := by simp
  have outputBound : first.val < output.length := by
    simpa only [positions.length_eq] using rowBound
  have candidate := positions.get (i := first.val) outputBound rowBound
  simp only [List.get_eq_getElem, List.getElem_ofFn, candidates, generatedLookup] at candidate
  have passed := SourceMatches.matches_sound cells offsets (lengths first)
    (digestWords block first.succ) (digestWords block first.castSucc) candidate
  exact decide_eq_true (NearKeys.search_prefilter cells offsets supported passed)

def preFilteredAttempt (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    (lengths : Position → Nat) (first : Position) (block : Block) : Option Assignment :=
  if prefilter cells offsets lengths first block then checkedAttempt cells offsets lengths block else none

/-- The actual optimized prefix test removes no returned assignment. This
is exact output equality for each block, not a marginal success assertion. -/
theorem preFilteredAttempt_eq (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    (lengths : Position → Nat) (first : Position) (supported : lengths first ≤ 59) (block : Block) :
    preFilteredAttempt cells offsets lengths first block = checkedAttempt cells offsets lengths block := by
  unfold preFilteredAttempt
  cases result : checkedAttempt cells offsets lengths block with
  | none => simp
  | some output =>
    have accepted := (checkedAttempt_eq_some_iff cells offsets lengths block output).mp result
    rw [sourceTry_prefilter cells offsets lengths first supported block output accepted.1]
    rfl

theorem checkedAttempt_sound (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    (lengths : Position → Nat) (block : Block) (output : Assignment)
    (accepted : checkedAttempt cells offsets lengths block = some output) :
    output.length = 8 ∧ SourceItems.itemsOk (digestAt block) (generated cells offsets) output = true ∧
      (output.map Prod.snd).Nodup ∧
      ∃ openings plan, output.map Prod.snd = List.ofFn openings ∧
        TagPlanning.plan openings 1 = some plan ∧
        PQSB.tagPoolRun (List.finRange 113) openings plan.solution.tags =
          some (plan.solution.numbers, plan.solution.rest) ∧
        PQSB.tagArrangementCount 113 (Finset.univ.image openings)
          (Finset.univ.image plan.solution.tags) = 1 := by
  obtain ⟨tried, items⟩ := (checkedAttempt_eq_some_iff cells offsets lengths block output).mp accepted
  have source := sourceTry_sound cells offsets lengths (digestWords block) output tried
  exact ⟨sourceTry_length cells offsets lengths block output tried, items, source.2⟩

/-- Python's `if limit` treats None and zero as uncapped within the bounded
nested loops. Positive limits count attempts before either filter. -/
def limitCount : Option Nat → Nat
  | none => NonceSchedule.count
  | some 0 => NonceSchedule.count
  | some (limit + 1) => min (limit + 1) NonceSchedule.count

theorem limitCount_le (limit : Option Nat) : limitCount limit ≤ NonceSchedule.count := by
  cases limit with
  | none => exact le_rfl
  | some limit => cases limit <;> simp only [limitCount, min_le_right, le_refl]

def attemptPrefix (limit : Option Nat) : Fin (limitCount limit) → NonceSchedule.Attempt :=
  Fin.castLE (limitCount_le limit)

@[simp] theorem prefix_value (limit : Option Nat) (index : Fin (limitCount limit)) :
    (attemptPrefix limit index).val = index.val := rfl

def scan (cells : Equiv.Perm Cell) (offsets : Cell → Offset) (lengths : Position → Nat)
    (limit : Option Nat) (blocks : NonceSchedule.Attempt → Block) : Result Block Assignment :=
  indexed (m := Id) (checkedAttempt cells offsets lengths) (limitCount limit)
    (fun index => blocks (attemptPrefix limit index))

def search (cells : Equiv.Perm Cell) (offsets : Cell → Offset) (lengths : Position → Nat)
    (first : Position) (limit : Option Nat) (blocks : NonceSchedule.Attempt → Block) : Result Block Assignment :=
  indexed (m := Id) (preFilteredAttempt cells offsets lengths first) (limitCount limit)
    (fun index => blocks (attemptPrefix limit index))

/-- Removing the lossless prefilter preserves the full first-success result:
assignment, signs, one-based attempt, consumed rows and exhaustion. -/
theorem search_eq_scan (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    (lengths : Position → Nat) (first : Position) (supported : lengths first ≤ 59)
    (limit : Option Nat) (blocks : NonceSchedule.Attempt → Block) :
    search cells offsets lengths first limit blocks = scan cells offsets lengths limit blocks := by
  unfold search scan
  rw [show preFilteredAttempt cells offsets lengths first = checkedAttempt cells offsets lengths from
    funext (preFilteredAttempt_eq cells offsets lengths first supported)]

theorem search_output (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    (lengths : Position → Nat) (first : Position) (supported : lengths first ≤ 59)
    (limit : Option Nat) (blocks : NonceSchedule.Attempt → Block) :
    (search cells offsets lengths first limit blocks).output =
      (List.ofFn (fun index => blocks (attemptPrefix limit index))).findSome? (checkedAttempt cells offsets lengths) := by
  rw [search_eq_scan cells offsets lengths first supported]
  exact Security.FirstSuccess.indexed_output _ _ _

theorem search_exhaustion (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    (lengths : Position → Nat) (first : Position) (supported : lengths first ≤ 59)
    (limit : Option Nat) (blocks : NonceSchedule.Attempt → Block) :
    (search cells offsets lengths first limit blocks).output = none ↔
      ∀ index, checkedAttempt cells offsets lengths (blocks (attemptPrefix limit index)) = none := by
  rw [search_output cells offsets lengths first supported, List.findSome?_eq_none_iff]
  simp only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff]

theorem search_observations (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    (lengths : Position → Nat) (first : Position) (limit : Option Nat)
    (blocks : NonceSchedule.Attempt → Block) :
    let result := search cells offsets lengths first limit blocks
    result.consumed = (List.ofFn (fun index => blocks (attemptPrefix limit index))).take result.consumed.length ∧
      result.consumed.length ≤ limitCount limit ∧
      match result with
      | .success _ attempt _ => attempt = result.consumed.length ∧ 0 < attempt
      | .exhausted _ => result.consumed.length = limitCount limit := by
  have observed := indexed_id_observations
    (preFilteredAttempt cells offsets lengths first) (limitCount limit)
      (fun index => blocks (attemptPrefix limit index))
  dsimp only [search]
  cases produced : indexed (m := Id) (preFilteredAttempt cells offsets lengths first) (limitCount limit)
      (fun index => blocks (attemptPrefix limit index)) with
  | success value attempt draws => simpa only [produced] using observed
  | exhausted draws => simpa only [produced] using observed

/-- Returned assignments come from an actual attempted nonce in the prefix,
with the same source try_tx and items filter. Exhaustion is not suppressed. -/
theorem search_returned (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    (lengths : Position → Nat) (first : Position) (supported : lengths first ≤ 59)
    (limit : Option Nat) (blocks : NonceSchedule.Attempt → Block) (output : Assignment)
    (returned : (search cells offsets lengths first limit blocks).output = some output) :
    ∃ index : Fin (limitCount limit),
      (sourceTry cells offsets lengths (digestWords (blocks (attemptPrefix limit index)))).1 = some output ∧
      SourceItems.itemsOk (digestAt (blocks (attemptPrefix limit index)))
        (generated cells offsets) output = true := by
  rw [search_output cells offsets lengths first supported] at returned
  obtain ⟨block, member, accepted⟩ := List.exists_of_findSome?_eq_some returned
  obtain ⟨index, rfl⟩ := List.mem_ofFn.mp member
  exact ⟨index, (checkedAttempt_eq_some_iff cells offsets lengths _ output).mp accepted⟩

/-- First-success means that all preceding rows rejected the full callback,
not merely that the returned row passed a signature-length test. -/
theorem search_first (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    (lengths : Position → Nat) (first : Position) (supported : lengths first ≤ 59)
    (limit : Option Nat) (blocks : NonceSchedule.Attempt → Block) (output : Assignment)
    (returned : (search cells offsets lengths first limit blocks).output = some output) :
    ∃ before block after,
      List.ofFn (fun index => blocks (attemptPrefix limit index)) = before ++ block :: after ∧
      checkedAttempt cells offsets lengths block = some output ∧
      ∀ previous ∈ before, checkedAttempt cells offsets lengths previous = none := by
  rw [search_output cells offsets lengths first supported] at returned
  exact List.findSome?_eq_some_iff.mp returned

open Security.TransactionBlocks Curve.DigestSampling OracleComp OracleSpec

def tableBlocks (hash : Hash256) (base : Context) (pool : Bytecode.CommitmentPool)
    (first : Nat) (pub : Bytes)
    (table : FullInput (nonceFamily hash base pool first pub) → Word) :
    NonceSchedule.Attempt → Block :=
  fun attempt coordinate => table (fullInput (nonceFamily hash base pool first pub) attempt coordinate 1)

/-- In the fresh independent top-level digest-table experiment, the exact
source callback and deterministic bounded nonce order have the full iid-row
first-success law. Shared SHA/component queries and prequeries are not
silently replaced by this experiment. -/
theorem table_search_law (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    (lengths : Position → Nat) (strict : Position) (supported : lengths strict ≤ 59)
    (limit : Option Nat) (hash : Hash256) (base : Context) (pool : Bytecode.CommitmentPool)
    (first : Nat) (pub : Bytes) (event : Result Block Assignment → Prop) :
    Pr{let table ← $ᵗ (FullInput (nonceFamily hash base pool first pub) → Word)}[
      event (search cells offsets lengths strict limit (tableBlocks hash base pool first pub table))] =
      Pr{let result ← (indexed (checkedAttempt cells offsets lengths) (limitCount limit)
        (fun _ => $ᵗ Block))}[event result] := by
  calc
    _ = Pr{let table ← $ᵗ (FullInput (nonceFamily hash base pool first pub) → Word)}[
      event (scan cells offsets lengths limit (tableBlocks hash base pool first pub table))] := by
      apply prEvent_congr
      intro table
      rw [search_eq_scan cells offsets lengths strict supported]
    _ = _ := by
      have law := Security.OrderedTable.nonce_scan_law hash base pool first pub (limitCount_le limit)
        (checkedAttempt cells offsets lengths) event
      dsimp only [scan, tableBlocks, attemptPrefix, Security.OrderedTable.nonceInput] at law ⊢
      exact law

end PQSBImprove.Generator.NonceSearch
