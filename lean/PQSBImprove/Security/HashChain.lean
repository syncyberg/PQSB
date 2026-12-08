/- Literal deterministic adapter to the pinned upstream two-link HashChain.
Bytes is used at both abstract levels, with the concrete SHA256/RIPEMD160
algorithms retaining their different output lengths. No finite or uniform
sampling instance for Bytes, or random-oracle security claim, is introduced. -/
import PQSBImprove.Segwit.Knowledge
import Introspection.Malleable.HashChain

namespace PQSBImprove.Security.ChainAdapter
open Selection Segwit Encoding ECDSA Finset Introspection.Malleable


abbrev Input := HashChain.In Bytes Bytes 1
abbrev Value := HashChain.Val Bytes Bytes
abbrev Entry := HashChain.Sel 113 1
abbrev Transcript (t : Nat) := Requests Entry Value t

def oracle : Input → Bytes
  | .inl bytes => List.ofFn (Hash.sha256 bytes)
  | .inr (_, bytes) => List.ofFn (Hash.ripemd160 bytes)

def secrets (references : Fin 113 → ReferenceOpening) : Fin 113 → Bytes :=
  fun i => (references i).bytes

theorem commit_eq (references : Fin 113 → ReferenceOpening) (i : Fin 113) :
    HashChain.commit oracle (secrets references) i =
      List.ofFn (referencePool Hash.scriptHash references i) := by
  simp only [HashChain.commit, HashChain.chainOut, HashChain.chainOutAux,
    oracle, secrets, Hash.sha256_bytes, referencePool, Hash.scriptHash_true, Hash.hash160]

theorem honestVal_zero (references : Fin 113 → ReferenceOpening) (i : Fin 113) :
    HashChain.honestVal oracle (secrets references) i 0 = .inl (references i).bytes := rfl

theorem honestVal_one (references : Fin 113 → ReferenceOpening) (i : Fin 113) :
    HashChain.honestVal oracle (secrets references) i 1 = .inr (referenceTag (references i)) := by
  simp only [HashChain.honestVal, HashChain.honestIn, HashChain.chainOut,
    HashChain.chainOutAux, HashChain.In.toVal, oracle, secrets, Hash.sha256_bytes, referenceTag]

/-- The upstream root-opening check is exactly the concrete OP_HASH160 comparison. -/
theorem checkOpening_zero (pool : Fin 113 → Bytes) (i : Fin 113) (bytes : Bytes) :
    HashChain.checkOpening oracle pool (i, 0) (.inl bytes) =
      decide (List.ofFn (Hash.scriptHash true bytes) = pool i) := by
  apply Bool.eq_iff_iff.mpr
  simp only [HashChain.checkOpening, HashChain.Val.toIn, HashChain.evalIn, HashChain.hashTo,
    HashChain.In.level, oracle, Hash.sha256_bytes, Hash.scriptHash_true, Hash.hash160,
    Nat.lt_irrefl, ite_false, decide_eq_true_eq]
  exact decide_eq_true_iff.symm

/-- The upstream tag-opening check is exactly the concrete OP_RIPEMD160 comparison. -/
theorem checkOpening_one (pool : Fin 113 → Bytes) (i : Fin 113) (bytes : Bytes) :
    HashChain.checkOpening oracle pool (i, 1) (.inr bytes) =
      decide (List.ofFn (Hash.scriptHash false bytes) = pool i) := by
  simp [HashChain.checkOpening, HashChain.Val.toIn, HashChain.evalIn, HashChain.hashTo,
    HashChain.In.level, oracle, Hash.scriptHash_false]

theorem checkOpening_wrong_level (pool : Fin 113 → Bytes) (i : Fin 113) (bytes : Bytes) :
    HashChain.checkOpening oracle pool (i, 0) (.inr bytes) = false ∧
      HashChain.checkOpening oracle pool (i, 1) (.inl bytes) = false := by
  simp [HashChain.checkOpening, HashChain.Val.toIn]

/-- Every answered prior request contains the honest value at its named depth.
The given prior sets may include other indices; no completeness is presumed. -/
def PriorRequests (references : Fin 113 → ReferenceOpening)
    (openings tags : Finset (Fin 113)) {t : Nat} (transcript : Transcript t) : Prop :=
  ∀ j entry value, transcript j = some (entry, value) →
    value = HashChain.honestVal oracle (secrets references) entry.1 entry.2 ∧
      (if entry.2 = 0 then entry.1 ∈ openings else entry.1 ∈ tags)

/-- Literal upstream derivability from honest requests has an honest source at
a lower or equal depth. Entry identity is intentionally not inferred here. -/
theorem derivable_honest_source (references : Fin 113 → ReferenceOpening)
    {openings tags : Finset (Fin 113)} {t : Nat} {transcript : Transcript t}
    (prior : PriorRequests references openings tags transcript)
    {depth : Fin 2} {value : Value}
    (derived : HashChain.Derivable' oracle transcript depth value) :
    ∃ j entry source, transcript j = some (entry, source) ∧ entry.2 ≤ depth ∧
      value = HashChain.honestVal oracle (secrets references) entry.1 depth := by
  obtain ⟨j, entry, source, answered, fromInput, toInput, forward, sourceInput, targetInput, walked⟩ := derived
  have honest := (prior j entry source answered).1
  rw [honest, HashChain.toIn_honestVal] at sourceInput
  have fromEq := Option.some.inj sourceInput
  subst fromInput
  have depthLe : entry.2 ≤ depth := by simpa only [HashChain.honestIn_level] using forward
  have toEq : toInput = HashChain.honestIn oracle (secrets references) entry.1 depth :=
    walked.symm.trans (HashChain.walkIn_honestIn oracle (secrets references) entry.1 entry.2 depth depthLe)
  have output := (HashChain.Val.toIn_eq_some_iff.mp targetInput).2
  rw [toEq] at output
  exact ⟨j, entry, source, answered, depthLe, output.symm⟩

theorem derivable_opening_known (references : Fin 113 → ReferenceOpening)
    {openings tags : Finset (Fin 113)} {t : Nat} {transcript : Transcript t}
    (prior : PriorRequests references openings tags transcript) {bytes : Bytes}
    (derived : HashChain.Derivable' oracle transcript 0 (.inl bytes)) :
    OpeningValueKnown references openings bytes := by
  obtain ⟨j, ⟨index, depth⟩, source, answered, depthLe, valueEq⟩ := derivable_honest_source references prior derived
  have member := (prior j (index, depth) source answered).2
  have zero : depth = 0 := le_antisymm depthLe (Fin.zero_le _)
  subst depth
  simp only [honestVal_zero, Sum.inl.injEq] at valueEq
  exact ⟨index, by simpa using member, valueEq⟩

theorem derivable_tag_known (references : Fin 113 → ReferenceOpening)
    {openings tags : Finset (Fin 113)} {t : Nat} {transcript : Transcript t}
    (prior : PriorRequests references openings tags transcript) {bytes : Bytes}
    (derived : HashChain.Derivable' oracle transcript 1 (.inr bytes)) :
    TagValueKnown references openings tags bytes := by
  obtain ⟨j, ⟨index, depth⟩, source, answered, _, valueEq⟩ := derivable_honest_source references prior derived
  have member := (prior j (index, depth) source answered).2
  simp only [honestVal_one, Sum.inr.injEq] at valueEq
  refine ⟨index, ?_, valueEq⟩
  by_cases zero : depth = 0
  · exact mem_union_left _ (by simpa [zero] using member)
  · exact mem_union_right _ (by simpa [zero] using member)

/-- The actual eight opening values and three tag slots are derivable according
to the unmodified upstream predicate. No commitment-index knowledge is included. -/
def WitnessDerivable {t : Nat} (transcript : Transcript t) (frames : List Frame) (witness : Stack) : Prop :=
  (∀ i : Fin 8, ∃ frame, frames[i.val]? = some frame ∧
    HashChain.Derivable' oracle transcript 0 (.inl frame.opening)) ∧
  (∀ i : Fin 3, ∃ tag, witness[42 - i.val]? = some tag ∧
    HashChain.Derivable' oracle transcript 1 (.inr tag))

theorem WitnessDerivable.known {references : Fin 113 → ReferenceOpening}
    {openings tags : Finset (Fin 113)} {t : Nat} {transcript : Transcript t}
    {frames : List Frame} {witness : Stack}
    (derived : WitnessDerivable transcript frames witness)
    (prior : PriorRequests references openings tags transcript) :
    WitnessValuesKnown references openings tags frames witness := by
  constructor
  · intro i
    obtain ⟨frame, atFrame, known⟩ := derived.1 i
    exact ⟨frame, atFrame, derivable_opening_known references prior known⟩
  · intro i
    obtain ⟨tag, atTag, known⟩ := derived.2 i
    exact ⟨tag, atTag, derivable_tag_known references prior known⟩

/-- Upstream value derivability transfers to actual selected indices, or exposes
duplicate secrets or a concrete SHA256 collision. These exceptions remain explicit. -/
theorem derivable_disclosed_or_exception
    (references : Fin 113 → ReferenceOpening) (openings tags : Finset (Fin 113))
    {t : Nat} {transcript : Transcript t} {frames : List Frame} {witness : Stack}
    (openingIndices : Fin 8 → Fin 113) (tagIndices : Fin 3 → Fin 113)
    (prior : PriorRequests references openings tags transcript)
    (derived : WitnessDerivable transcript frames witness)
    (openingOrigins : OpeningReferencesAt references frames openingIndices)
    (tagOrigins : TagReferencesAt references witness tagIndices) :
    DisclosedIndices openings tags openingIndices tagIndices ∨
      SelectedDuplicateSecret references openings tags openingIndices tagIndices ∨
      SelectedTagSHA256Collision references openings tags tagIndices :=
  witness_values_disclosed_or_exception references openings tags openingIndices tagIndices
    (derived.known prior) openingOrigins tagOrigins

theorem derivable_prior_digest_or_exception
    (hash : Bool → Bytes → Fin 20 → UInt8) (hash256 : Sighash.Hash256) (transaction : Sighash.Context)
    (references : Fin 113 → ReferenceOpening) (openings tags : Finset (Fin 113))
    {t : Nat} {transcript : Transcript t} {tail before : Bytes} {first : Nat}
    {frames : List Frame} {witness : Stack}
    {openingIndices : Fin 8 → Fin 113} {tagIndices : Fin 3 → Fin 113}
    (accepted : PQSB.TagAccepts 113 openingIndices tagIndices)
    (checks : ECVGates (Curve.environment hash hash256 transaction) tail (limits first) before frames)
    (prior : PriorRequests references openings tags transcript)
    (derived : WitnessDerivable transcript frames witness)
    (openingOrigins : OpeningReferencesAt references frames openingIndices)
    (tagOrigins : TagReferencesAt references witness tagIndices) :
    let environment := Curve.environment hash hash256 transaction
    canonicalGateMessages environment first before tail ∈
      Curve.PriorDigestSet (gateLimit first) (fun j => (references j).signature.s)
        (otherGateMessagesAfter environment first before tail)
        (otherGateMessagesBefore environment first before tail) openings tags ∨
      SelectedDuplicateSecret references openings tags openingIndices tagIndices ∨
      SelectedTagSHA256Collision references openings tags tagIndices :=
  known_prior_digest_or_exception hash hash256 transaction references openings tags accepted checks
    (derived.known prior) openingOrigins tagOrigins

end PQSBImprove.Security.ChainAdapter
