/- Exact indexed opening/tag provenance or explicit concrete hash collisions. -/
module
public import PQSBImprove.Segwit.ArrangementBridge
public import PQSBImprove.Hash.Algorithms

@[expose] public section
namespace PQSBImprove.Segwit
open Selection

def referenceTag (reference : ReferenceOpening) : Bytes :=
  Hash.SHA256.digestBytes reference.bytes

def OpeningReferencesAt (references : Fin 113 → ReferenceOpening) (frames : List Frame)
    (indices : Fin 8 → Fin 113) : Prop :=
  ∀ i : Fin 8, ∃ frame, frames[i.val]? = some frame ∧ frame.opening = (references (indices i)).bytes

def TagReferencesAt (references : Fin 113 → ReferenceOpening) (witness : Stack)
    (indices : Fin 3 → Fin 113) : Prop :=
  ∀ i : Fin 3, witness[42 - i.val]? = some (referenceTag (references (indices i)))

/-- The unequal RIPEMD160 inputs are an actual witness tag and SHA256 of the
reference opening at a selected commitment. No hash injectivity is assumed. -/
def TagCollision (references : Fin 113 → ReferenceOpening) (witness : Stack) : Prop :=
  ∃ i : Fin 3, ∃ j : Fin 113, ∃ tag,
    witness[42 - i.val]? = some tag ∧ tag ≠ referenceTag (references j) ∧
      Hash.ripemd160 tag = Hash.ripemd160 (referenceTag (references j))

theorem OpeningReferencesAt.toReferences {references : Fin 113 → ReferenceOpening}
    {frames : List Frame} {indices : Fin 8 → Fin 113}
    (bound : OpeningReferencesAt references frames indices) : OpeningReferences references frames := by
  intro i
  obtain ⟨frame, atFrame, same⟩ := bound i
  exact ⟨indices i, frame, atFrame, same⟩

theorem indexed_references_or_collision
    (references : Fin 113 → ReferenceOpening)
    {witness : Stack} {frames : List Frame} {es : Fin 8 → Bytes} {ts : Fin 3 → Bytes}
    (openingIndices : Fin 8 → Fin 113) (tagIndices : Fin 3 → Fin 113)
    (openingValues : ∀ i, es i = List.ofFn (Hash.scriptHash true (references (openingIndices i)).bytes))
    (tagValues : ∀ i, ts i = List.ofFn (Hash.scriptHash true (references (tagIndices i)).bytes))
    (openings : OpeningsBound (fun mode bytes => List.ofFn (Hash.scriptHash mode bytes)) witness frames es)
    (tags : TagsBound (fun mode bytes => List.ofFn (Hash.scriptHash mode bytes)) witness ts) :
    (OpeningReferencesAt references frames openingIndices ∧ TagReferencesAt references witness tagIndices) ∨
      OpeningCollision Hash.scriptHash references frames ∨ TagCollision references witness := by
  classical
  by_cases openingCollision : OpeningCollision Hash.scriptHash references frames
  · exact Or.inr (Or.inl openingCollision)
  by_cases tagCollision : TagCollision references witness
  · exact Or.inr (Or.inr tagCollision)
  left
  constructor
  · intro i
    obtain ⟨frame, atFrame, _, checked⟩ := openings i
    have equalHashes : Hash.scriptHash true frame.opening =
        Hash.scriptHash true (references (openingIndices i)).bytes :=
      List.ofFn_inj.mp (checked.trans (openingValues i))
    refine ⟨frame, atFrame, ?_⟩
    by_contra different
    exact openingCollision ⟨i, openingIndices i, frame, atFrame, different, equalHashes⟩
  · intro i
    obtain ⟨tag, atTag, checked⟩ := tags i
    have equalHashes : Hash.ripemd160 tag = Hash.ripemd160 (referenceTag (references (tagIndices i))) := by
      have same := List.ofFn_inj.mp (checked.trans (tagValues i))
      simpa only [Hash.scriptHash_false, Hash.scriptHash_true, Hash.hash160, referenceTag] using same
    have same : tag = referenceTag (references (tagIndices i)) := by
      by_contra different
      exact tagCollision ⟨i, tagIndices i, tag, atTag, different, equalHashes⟩
    simpa only [same] using atTag

/-- Both authenticated families use the exact distinct original occurrences
selected by the same depth transcript, including when commitment bytes repeat. -/
theorem indexed_authentication_or_collision
    (references : Fin 113 → ReferenceOpening)
    {witness rest : Stack} {frames : List Frame} {w : Fin 8 → Nat}
    {es : Fin 8 → Bytes} {ts : Fin 3 → Bytes}
    (run : PQSB.tagPoolRunDepth (Bytecode.poolBytes (referencePool Hash.scriptHash references)) w =
      some (es, ts, rest))
    (openings : OpeningsBound (fun mode bytes => List.ofFn (Hash.scriptHash mode bytes)) witness frames es)
    (tags : TagsBound (fun mode bytes => List.ofFn (Hash.scriptHash mode bytes)) witness ts) :
    ∃ openingIndices : Fin 8 → Fin 113, ∃ tagIndices : Fin 3 → Fin 113,
      ∃ remaining : List (Fin 113),
        PQSB.tagPoolRunDepth (List.finRange 113) w = some (openingIndices, tagIndices, remaining) ∧
        PQSB.TagAccepts 113 openingIndices tagIndices ∧
        ((OpeningReferencesAt references frames openingIndices ∧ TagReferencesAt references witness tagIndices) ∨
          OpeningCollision Hash.scriptHash references frames ∨ TagCollision references witness) := by
  obtain ⟨openingIndices, tagIndices, remaining, indexed, accepted, _, _, _, openingValues, tagValues, _⟩ :=
    indexed_tag_selection (referencePool Hash.scriptHash references) run
  exact ⟨openingIndices, tagIndices, remaining, indexed, accepted,
    indexed_references_or_collision references openingIndices tagIndices openingValues tagValues openings tags⟩

end PQSBImprove.Segwit
