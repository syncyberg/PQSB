/- Deterministic value knowledge implies index disclosure, except for duplicate
reference secrets or explicit SHA256 collisions. This is a concrete two-level
closure, not an instantiation of the upstream random-oracle security game. -/
module
public import PQSBImprove.Segwit.Disclosure

@[expose] public section
namespace PQSBImprove.Segwit
open Selection Encoding ECDSA Finset

/-- An opening value was disclosed as the exact original reference bytes. -/
def OpeningValueKnown (references : Fin 113 → ReferenceOpening)
    (openings : Finset (Fin 113)) (value : Bytes) : Prop :=
  ∃ j ∈ openings, value = (references j).bytes

/-- At the tag level, one can reuse a disclosed tag or hash a disclosed opening
forward once. Neither inversion nor a second forward step reveals an opening. -/
def TagValueKnown (references : Fin 113 → ReferenceOpening)
    (openings tags : Finset (Fin 113)) (value : Bytes) : Prop :=
  ∃ j ∈ openings ∪ tags, value = referenceTag (references j)

theorem tagValueKnown_iff (references : Fin 113 → ReferenceOpening)
    (openings tags : Finset (Fin 113)) (value : Bytes) :
    TagValueKnown references openings tags value ↔
      (∃ j ∈ openings, value = referenceTag (references j)) ∨
      (∃ j ∈ tags, value = referenceTag (references j)) := by
  simp only [TagValueKnown, mem_union, or_and_right, exists_or]

theorem OpeningValueKnown.tag {references : Fin 113 → ReferenceOpening}
    {openings tags : Finset (Fin 113)} {value : Bytes}
    (known : OpeningValueKnown references openings value) :
    TagValueKnown references openings tags (Hash.SHA256.digestBytes value) := by
  obtain ⟨j, member, rfl⟩ := known
  exact ⟨j, mem_union_left _ member, rfl⟩

/-- Knowledge is stated about the original eight frame openings and three
witness tag slots. It contains no claim about which occurrence was selected. -/
def WitnessValuesKnown (references : Fin 113 → ReferenceOpening)
    (openings tags : Finset (Fin 113)) (frames : List Frame) (witness : Stack) : Prop :=
  (∀ i : Fin 8, ∃ frame, frames[i.val]? = some frame ∧
    OpeningValueKnown references openings frame.opening) ∧
  (∀ i : Fin 3, ∃ tag, witness[42 - i.val]? = some tag ∧
    TagValueKnown references openings tags tag)

/-- The same value knowledge after authentication against selected occurrences. -/
def IndexedValuesKnown (references : Fin 113 → ReferenceOpening)
    (openings tags : Finset (Fin 113))
    (openingIndices : Fin 8 → Fin 113) (tagIndices : Fin 3 → Fin 113) : Prop :=
  (∀ i, OpeningValueKnown references openings (references (openingIndices i)).bytes) ∧
  (∀ i, TagValueKnown references openings tags (referenceTag (references (tagIndices i))))

theorem WitnessValuesKnown.indexed {references : Fin 113 → ReferenceOpening}
    {openings tags : Finset (Fin 113)} {frames : List Frame} {witness : Stack}
    {openingIndices : Fin 8 → Fin 113} {tagIndices : Fin 3 → Fin 113}
    (known : WitnessValuesKnown references openings tags frames witness)
    (openingOrigins : OpeningReferencesAt references frames openingIndices)
    (tagOrigins : TagReferencesAt references witness tagIndices) :
    IndexedValuesKnown references openings tags openingIndices tagIndices := by
  constructor
  · intro i
    obtain ⟨frame, atFrame, valueKnown⟩ := known.1 i
    obtain ⟨actual, atActual, authenticated⟩ := openingOrigins i
    have same : frame = actual := Option.some.inj (atFrame.symm.trans atActual)
    subst frame
    simpa only [authenticated] using valueKnown
  · intro i
    obtain ⟨tag, atTag, valueKnown⟩ := known.2 i
    have same : tag = referenceTag (references (tagIndices i)) :=
      Option.some.inj (atTag.symm.trans (tagOrigins i))
    simpa only [same] using valueKnown

/-- A selected opening or tag occurrence has exactly the same secret bytes as
a different prior occurrence. This is secret duplication, not a hash collision. -/
def SelectedDuplicateSecret (references : Fin 113 → ReferenceOpening)
    (openings tags : Finset (Fin 113))
    (openingIndices : Fin 8 → Fin 113) (tagIndices : Fin 3 → Fin 113) : Prop :=
  (∃ i : Fin 8, ∃ j ∈ openings, openingIndices i ≠ j ∧
    (references (openingIndices i)).bytes = (references j).bytes) ∨
  (∃ i : Fin 3, ∃ j ∈ openings ∪ tags, tagIndices i ≠ j ∧
    (references (tagIndices i)).bytes = (references j).bytes)

/-- The authenticated tag at a selected occurrence equals a known tag, although
their two reference opening byte strings differ: an explicit SHA256 collision. -/
def SelectedTagSHA256Collision (references : Fin 113 → ReferenceOpening)
    (openings tags : Finset (Fin 113)) (tagIndices : Fin 3 → Fin 113) : Prop :=
  ∃ i : Fin 3, ∃ j ∈ openings ∪ tags,
    (references (tagIndices i)).bytes ≠ (references j).bytes ∧
      Hash.sha256 (references (tagIndices i)).bytes = Hash.sha256 (references j).bytes

theorem SelectedDuplicateSecret.exists_distinct {references : Fin 113 → ReferenceOpening}
    {openings tags : Finset (Fin 113)}
    {openingIndices : Fin 8 → Fin 113} {tagIndices : Fin 3 → Fin 113}
    (duplicate : SelectedDuplicateSecret references openings tags openingIndices tagIndices) :
    ∃ a b : Fin 113, a ≠ b ∧ (references a).bytes = (references b).bytes := by
  rcases duplicate with ⟨i, j, _, different, same⟩ | ⟨i, j, _, different, same⟩
  · exact ⟨openingIndices i, j, different, same⟩
  · exact ⟨tagIndices i, j, different, same⟩

theorem SelectedTagSHA256Collision.exists_unequal {references : Fin 113 → ReferenceOpening}
    {openings tags : Finset (Fin 113)} {tagIndices : Fin 3 → Fin 113}
    (collision : SelectedTagSHA256Collision references openings tags tagIndices) :
    ∃ a b : Fin 113, (references a).bytes ≠ (references b).bytes ∧
      Hash.sha256 (references a).bytes = Hash.sha256 (references b).bytes := by
  obtain ⟨i, j, _, different, same⟩ := collision
  exact ⟨tagIndices i, j, different, same⟩

/-- No index-knowledge premise is needed. Failure to transfer value knowledge
to selected indices exposes one of two different, explicitly witnessed events. -/
theorem indexed_values_disclosed_or_exception
    (references : Fin 113 → ReferenceOpening) (openings tags : Finset (Fin 113))
    (openingIndices : Fin 8 → Fin 113) (tagIndices : Fin 3 → Fin 113)
    (known : IndexedValuesKnown references openings tags openingIndices tagIndices) :
    DisclosedIndices openings tags openingIndices tagIndices ∨
      SelectedDuplicateSecret references openings tags openingIndices tagIndices ∨
      SelectedTagSHA256Collision references openings tags tagIndices := by
  classical
  by_cases duplicate : SelectedDuplicateSecret references openings tags openingIndices tagIndices
  · exact Or.inr (Or.inl duplicate)
  by_cases collision : SelectedTagSHA256Collision references openings tags tagIndices
  · exact Or.inr (Or.inr collision)
  left
  constructor
  · intro i
    obtain ⟨j, member, same⟩ := known.1 i
    by_cases equalIndices : openingIndices i = j
    · simpa only [equalIndices] using member
    · exact (duplicate (Or.inl ⟨i, j, member, equalIndices, same⟩)).elim
  · intro i
    obtain ⟨j, member, sameTag⟩ := known.2 i
    by_cases equalIndices : tagIndices i = j
    · simpa only [equalIndices] using member
    by_cases equalBytes : (references (tagIndices i)).bytes = (references j).bytes
    · exact (duplicate (Or.inr ⟨i, j, member, equalIndices, equalBytes⟩)).elim
    · apply (collision ⟨i, j, member, equalBytes, ?_⟩).elim
      apply List.ofFn_inj.mp
      simpa only [Hash.sha256_bytes, referenceTag] using sameTag

theorem witness_values_disclosed_or_exception
    (references : Fin 113 → ReferenceOpening) (openings tags : Finset (Fin 113))
    {frames : List Frame} {witness : Stack}
    (openingIndices : Fin 8 → Fin 113) (tagIndices : Fin 3 → Fin 113)
    (known : WitnessValuesKnown references openings tags frames witness)
    (openingOrigins : OpeningReferencesAt references frames openingIndices)
    (tagOrigins : TagReferencesAt references witness tagIndices) :
    DisclosedIndices openings tags openingIndices tagIndices ∨
      SelectedDuplicateSecret references openings tags openingIndices tagIndices ∨
      SelectedTagSHA256Collision references openings tags tagIndices :=
  indexed_values_disclosed_or_exception references openings tags openingIndices tagIndices
    (known.indexed openingOrigins tagOrigins)

/-- Compose value knowledge with the deterministic prior-disclosure counting
predicate. The prior sets are arbitrary; all eight-element subsets are included. -/
theorem known_prior_digest_or_exception
    (hash : Bool → Bytes → Fin 20 → UInt8) (hash256 : Sighash.Hash256) (transaction : Sighash.Context)
    (references : Fin 113 → ReferenceOpening) (openings tags : Finset (Fin 113))
    {tail before : Bytes} {first : Nat} {frames : List Frame} {witness : Stack}
    {openingIndices : Fin 8 → Fin 113} {tagIndices : Fin 3 → Fin 113}
    (accepted : PQSB.TagAccepts 113 openingIndices tagIndices)
    (checks : ECVGates (Curve.environment hash hash256 transaction) tail (limits first) before frames)
    (known : WitnessValuesKnown references openings tags frames witness)
    (openingOrigins : OpeningReferencesAt references frames openingIndices)
    (tagOrigins : TagReferencesAt references witness tagIndices) :
    let environment := Curve.environment hash hash256 transaction
    canonicalGateMessages environment first before tail ∈
      Curve.PriorDigestSet (gateLimit first) (fun j => (references j).signature.s)
        (otherGateMessagesAfter environment first before tail)
        (otherGateMessagesBefore environment first before tail) openings tags ∨
      SelectedDuplicateSecret references openings tags openingIndices tagIndices ∨
      SelectedTagSHA256Collision references openings tags tagIndices := by
  rcases witness_values_disclosed_or_exception references openings tags openingIndices tagIndices
      known openingOrigins tagOrigins with disclosed | exception
  · exact Or.inl (prior_digest hash hash256 transaction references openings tags accepted checks
      openingOrigins disclosed)
  · exact Or.inr exception

end PQSBImprove.Segwit
