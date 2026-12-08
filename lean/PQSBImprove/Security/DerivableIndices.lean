/- Recover exact occurrence knowledge from literal upstream derivability and
verification under a valid setup. Only injectivity of the terminal commitment
vector is needed; arbitrary other collisions in the oracle remain allowed. -/
import PQSBImprove.Security.TypedHashChain
import PQSBImprove.Segwit.Disclosure

namespace PQSBImprove.Security.DerivableIndices
open OracleComp Introspection.Malleable Finset TypedHashChain

/-- Every recorded reply is the honest value of its own named occurrence. -/
def HonestRequests {X V : Type} {N depth count : Nat}
    (oracle : HashChain.In X V depth → V) (secrets : Fin N → X)
    (transcript : Requests (HashChain.Sel N depth) (HashChain.Val X V) count) : Prop :=
  ∀ position entry value, transcript position = some (entry, value) →
    value = HashChain.honestVal oracle secrets entry.1 entry.2

/-- Forward derivation from honest replies retains an actual source request.
This theorem makes no claim about the target occurrence until verification. -/
theorem derivable_honest_source {X V : Type} {N depth count : Nat}
    {oracle : HashChain.In X V depth → V} {secrets : Fin N → X}
    {transcript : Requests (HashChain.Sel N depth) (HashChain.Val X V) count}
    (honest : HonestRequests oracle secrets transcript)
    {level : Fin (depth + 1)} {value : HashChain.Val X V}
    (derived : HashChain.Derivable' oracle transcript level value) :
    ∃ position entry source, transcript position = some (entry, source) ∧ entry.2 ≤ level ∧
      value = HashChain.honestVal oracle secrets entry.1 level := by
  obtain ⟨position, entry, source, answered, fromInput, toInput, forward, sourceInput,
    targetInput, walked⟩ := derived
  rw [honest position entry source answered, HashChain.toIn_honestVal] at sourceInput
  have sameSource := Option.some.inj sourceInput
  subst fromInput
  have levelLe : entry.2 ≤ level := by simpa only [HashChain.honestIn_level] using forward
  have sameTarget : toInput = HashChain.honestIn oracle secrets entry.1 level :=
    walked.symm.trans (HashChain.walkIn_honestIn oracle secrets entry.1 entry.2 level levelLe)
  have output := (HashChain.Val.toIn_eq_some_iff.mp targetInput).2
  rw [sameTarget] at output
  exact ⟨position, entry, source, answered, levelLe, output.symm⟩

/-- An accepted derivable value belongs to its claimed occurrence. Distinct
terminal commitments identify that occurrence even if other oracle cells
collide. The exact original value is also recovered. -/
theorem verified_derivable_source {X V : Type} [DecidableEq V] {N depth count : Nat}
    {oracle : HashChain.In X V depth → V} {secrets : Fin N → X}
    {transcript : Requests (HashChain.Sel N depth) (HashChain.Val X V) count}
    (honest : HonestRequests oracle secrets transcript)
    (unique : Function.Injective (HashChain.commit oracle secrets))
    (index : Fin N) (level : Fin (depth + 1)) (value : HashChain.Val X V)
    (verified : HashChain.checkOpening oracle (HashChain.commit oracle secrets) (index, level) value = true)
    (derived : HashChain.Derivable' oracle transcript level value) :
    (∃ position earlier, earlier ≤ level ∧
      transcript position = some ((index, earlier), HashChain.honestVal oracle secrets index earlier)) ∧
      value = HashChain.honestVal oracle secrets index level := by
  obtain ⟨position, ⟨sourceIndex, earlier⟩, source, answered, levelLe, valueEq⟩ :=
    derivable_honest_source honest derived
  have sameCommit : HashChain.commit oracle secrets sourceIndex = HashChain.commit oracle secrets index := by
    simpa only [valueEq, HashChain.checkOpening, HashChain.toIn_honestVal,
      HashChain.evalIn_honestIn, decide_eq_true_eq] using verified
  have sameIndex := unique sameCommit
  subst sourceIndex
  have sourceEq := honest position (index, earlier) source answered
  rw [sourceEq] at answered
  exact ⟨⟨position, earlier, levelLe, answered⟩, valueEq⟩

/-- Honest prior requests with arbitrary fixed supersets of disclosed roots
and disclosed intermediate values. Completeness is not assumed. -/
def PriorRequests {N count : Nat} (tables : Tables) (secrets : Fin N → Item)
    (openings tags : Finset (Fin N))
    (transcript : Requests (HashChain.Sel N 1) (HashChain.Val Item Item) count) : Prop :=
  HonestRequests (liftTable tables) secrets transcript ∧
    ∀ position entry value, transcript position = some (entry, value) →
      if entry.2 = 0 then entry.1 ∈ openings else entry.1 ∈ tags

/-- A valid derivable root is exactly an earlier disclosed root, at its own
selected index. -/
theorem opening_origin {N count : Nat} {tables : Tables} {secrets : Fin N → Item}
    {openings tags : Finset (Fin N)}
    {transcript : Requests (HashChain.Sel N 1) (HashChain.Val Item Item) count}
    (prior : PriorRequests tables secrets openings tags transcript)
    (unique : Function.Injective (HashChain.commit (liftTable tables) secrets))
    (index : Fin N) (value : HashChain.Val Item Item)
    (verified : HashChain.checkOpening (liftTable tables) (HashChain.commit (liftTable tables) secrets)
      (index, 0) value = true)
    (derived : HashChain.Derivable' (liftTable tables) transcript 0 value) :
    index ∈ openings ∧ value = .inl (secrets index) := by
  obtain ⟨⟨position, earlier, earlierLe, answered⟩, exactValue⟩ :=
    verified_derivable_source prior.1 unique index 0 value verified derived
  have zero : earlier = 0 := le_antisymm earlierLe (Fin.zero_le _)
  subst earlier
  exact ⟨by simpa using prior.2 position (index, 0) _ answered, exactValue⟩

/-- A valid derivable tag comes from a prior root or tag of its own occurrence;
it is the exact embedded intermediate answer, with its 32-byte width. -/
theorem tag_origin {N count : Nat} {tables : Tables} {secrets : Fin N → Item}
    {openings tags : Finset (Fin N)}
    {transcript : Requests (HashChain.Sel N 1) (HashChain.Val Item Item) count}
    (prior : PriorRequests tables secrets openings tags transcript)
    (unique : Function.Injective (HashChain.commit (liftTable tables) secrets))
    (index : Fin N) (value : HashChain.Val Item Item)
    (verified : HashChain.checkOpening (liftTable tables) (HashChain.commit (liftTable tables) secrets)
      (index, 1) value = true)
    (derived : HashChain.Derivable' (liftTable tables) transcript 1 value) :
    index ∈ openings ∪ tags ∧ value = .inr (embedMiddle (tables.1 (secrets index))) := by
  obtain ⟨⟨position, earlier, _, answered⟩, exactValue⟩ :=
    verified_derivable_source prior.1 unique index 1 value verified derived
  have member := prior.2 position (index, earlier) _ answered
  refine ⟨?_, exactValue⟩
  by_cases zero : earlier = 0
  · exact mem_union_left _ (by simpa [zero] using member)
  · exact mem_union_right _ (by simpa [zero] using member)

/-- Byte-level correspondence for an actual bounded opening item. -/
theorem opening_bytes {N count : Nat} {tables : Tables} {secrets : Fin N → Item}
    {openings tags : Finset (Fin N)}
    {transcript : Requests (HashChain.Sel N 1) (HashChain.Val Item Item) count}
    (prior : PriorRequests tables secrets openings tags transcript)
    (unique : Function.Injective (HashChain.commit (liftTable tables) secrets))
    (index : Fin N) (actual : Item)
    (verified : HashChain.checkOpening (liftTable tables) (HashChain.commit (liftTable tables) secrets)
      (index, 0) (.inl actual) = true)
    (derived : HashChain.Derivable' (liftTable tables) transcript 0 (.inl actual)) :
    index ∈ openings ∧ bytes actual = bytes (secrets index) := by
  obtain ⟨member, same⟩ := opening_origin prior unique index (.inl actual) verified derived
  exact ⟨member, congrArg bytes (Sum.inl.inj same)⟩

/-- Byte-level correspondence for an actual bounded tag, including recovery
of the exact 32-byte response. No malformed input is silently reinterpreted. -/
theorem tag_bytes {N count : Nat} {tables : Tables} {secrets : Fin N → Item}
    {openings tags : Finset (Fin N)}
    {transcript : Requests (HashChain.Sel N 1) (HashChain.Val Item Item) count}
    (prior : PriorRequests tables secrets openings tags transcript)
    (unique : Function.Injective (HashChain.commit (liftTable tables) secrets))
    (index : Fin N) (actual : Item)
    (verified : HashChain.checkOpening (liftTable tables) (HashChain.commit (liftTable tables) secrets)
      (index, 1) (.inr actual) = true)
    (derived : HashChain.Derivable' (liftTable tables) transcript 1 (.inr actual)) :
    index ∈ openings ∪ tags ∧ bytes actual = List.ofFn (tables.1 (secrets index)) := by
  obtain ⟨member, same⟩ := tag_origin prior unique index (.inr actual) verified derived
  exact ⟨member, (congrArg bytes (Sum.inr.inj same)).trans (bytes_embedMiddle _)⟩

/-- The complete 113/422 selected occurrence family is disclosed, with no
extra collision exception on an injective commitment pool. -/
theorem disclosed_indices {count : Nat} {tables : Tables} {secrets : Fin 113 → Item}
    {openings tags : Finset (Fin 113)}
    {transcript : Requests (HashChain.Sel 113 1) (HashChain.Val Item Item) count}
    (prior : PriorRequests tables secrets openings tags transcript)
    (unique : Function.Injective (HashChain.commit (liftTable tables) secrets))
    (openingIndices : Fin 8 → Fin 113) (tagIndices : Fin 3 → Fin 113)
    (openingValues : Fin 8 → HashChain.Val Item Item) (tagValues : Fin 3 → HashChain.Val Item Item)
    (openingChecks : ∀ index, HashChain.checkOpening (liftTable tables)
      (HashChain.commit (liftTable tables) secrets) (openingIndices index, 0) (openingValues index) = true)
    (tagChecks : ∀ index, HashChain.checkOpening (liftTable tables)
      (HashChain.commit (liftTable tables) secrets) (tagIndices index, 1) (tagValues index) = true)
    (openingDerived : ∀ index, HashChain.Derivable' (liftTable tables) transcript 0 (openingValues index))
    (tagDerived : ∀ index, HashChain.Derivable' (liftTable tables) transcript 1 (tagValues index)) :
    Segwit.DisclosedIndices openings tags openingIndices tagIndices :=
  ⟨fun index => (opening_origin prior unique _ _ (openingChecks index) (openingDerived index)).1,
   fun index => (tag_origin prior unique _ _ (tagChecks index) (tagDerived index)).1⟩

/-- All eight disclosed roots are consumed by the new arrangement, so tags
obtained by hashing those roots cannot create additional tag positions. -/
theorem prior_arrangement {count : Nat} {tables : Tables} {secrets : Fin 113 → Item}
    {openings tags : Finset (Fin 113)}
    {transcript : Requests (HashChain.Sel 113 1) (HashChain.Val Item Item) count}
    (prior : PriorRequests tables secrets openings tags transcript)
    (unique : Function.Injective (HashChain.commit (liftTable tables) secrets))
    (openingIndices : Fin 8 → Fin 113) (tagIndices : Fin 3 → Fin 113)
    (openingValues : Fin 8 → HashChain.Val Item Item) (tagValues : Fin 3 → HashChain.Val Item Item)
    (openingChecks : ∀ index, HashChain.checkOpening (liftTable tables)
      (HashChain.commit (liftTable tables) secrets) (openingIndices index, 0) (openingValues index) = true)
    (tagChecks : ∀ index, HashChain.checkOpening (liftTable tables)
      (HashChain.commit (liftTable tables) secrets) (tagIndices index, 1) (tagValues index) = true)
    (openingDerived : ∀ index, HashChain.Derivable' (liftTable tables) transcript 0 (openingValues index))
    (tagDerived : ∀ index, HashChain.Derivable' (liftTable tables) transcript 1 (tagValues index))
    (accepted : PQSB.TagAccepts 113 openingIndices tagIndices) (atMostEight : openings.card ≤ 8) :
    PQSB.IsTagArrangement 113 openings tags openingIndices tagIndices :=
  Segwit.prior_arrangement accepted
    (disclosed_indices prior unique openingIndices tagIndices openingValues tagValues
      openingChecks tagChecks openingDerived tagDerived) atMostEight

end PQSBImprove.Security.DerivableIndices
