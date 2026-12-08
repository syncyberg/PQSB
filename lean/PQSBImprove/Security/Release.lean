/- An authenticated spend supplies an honest full upstream request transcript.
The result is deterministic; no signing-search or probability assertion is made. -/
import PQSBImprove.Security.Payload

namespace PQSBImprove.Security.ChainAdapter
open Selection Segwit Finset Introspection.Malleable

/-- The complete eleven-component request record carried by a released payload. -/
def Payload.release (payload : Payload) : Transcript 11 :=
  fun position => some (payload.selections position, payload.values position)

def Payload.openingSet (payload : Payload) : Finset (Fin 113) := univ.image payload.openingIndices
def Payload.tagSet (payload : Payload) : Finset (Fin 113) := univ.image payload.tagIndices

theorem Payload.release_at (payload : Payload) (position : Fin 11) :
    payload.release position = some (payload.selections position, payload.values position) := rfl

theorem Payload.selection_mem (payload : Payload) (position : Fin 11) :
    if (payload.selections position).2 = 0 then
      (payload.selections position).1 ∈ payload.openingSet
    else (payload.selections position).1 ∈ payload.tagSet := by
  refine Fin.addCases (m := 8) (n := 3) (fun i => ?_) (fun i => ?_) position
  · simp [Payload.selections, Payload.openingSet]
  · simp [Payload.selections, Payload.tagSet]

theorem referencePayload_values_honest (references : Fin 113 → ReferenceOpening)
    (openingIndices : Fin 8 → Fin 113) (tagIndices : Fin 3 → Fin 113) :
    let payload := referencePayload references openingIndices tagIndices
    ∀ position, payload.values position = HashChain.honestVal oracle (secrets references)
      (payload.selections position).1 (payload.selections position).2 := by
  apply (forall_components (referencePayload references openingIndices tagIndices)
    (fun entry value => value = HashChain.honestVal oracle (secrets references) entry.1 entry.2)).mpr
  constructor
  · intro i
    exact (honestVal_zero references (openingIndices i)).symm
  · intro i
    exact (honestVal_one references (tagIndices i)).symm

/-- The reference payload releases honest roots at the eight opening positions
and honest SHA256 tags at the other three positions. No injectivity is needed. -/
theorem referencePayload_release_prior (references : Fin 113 → ReferenceOpening)
    (openingIndices : Fin 8 → Fin 113) (tagIndices : Fin 3 → Fin 113) :
    PriorRequests references (univ.image openingIndices) (univ.image tagIndices)
      (referencePayload references openingIndices tagIndices).release := by
  intro position entry value answered
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj answered)
  exact ⟨referencePayload_values_honest references openingIndices tagIndices position,
    (referencePayload references openingIndices tagIndices).selection_mem position⟩

/-- These set facts follow from the actual accepted arrangement, without
assuming distinct commitment values or distinct reference secret bytes. -/
theorem Payload.release_set_facts (payload : Payload)
    (accepted : PQSB.TagAccepts 113 payload.openingIndices payload.tagIndices) :
    payload.openingSet.card = 8 ∧ payload.tagSet.card = 3 ∧
      Disjoint payload.openingSet payload.tagSet ∧ (payload.openingSet ∪ payload.tagSet).card = 11 :=
  ⟨PQSB.card_gates_of_tagAccepts accepted, PQSB.card_tags_of_tagAccepts accepted,
    PQSB.disjoint_of_tagAccepts accepted, PQSB.card_used_of_tagAccepts accepted⟩

/-- Authentication plus exact byte correspondence identifies the entire actual
payload with its reference payload at the same selected occurrence indices. -/
theorem Payload.eq_reference_of_authenticated (payload : Payload)
    (references : Fin 113 → ReferenceOpening) {frames : List Frame} {witness : Stack}
    (corresponds : payload.Matches frames witness)
    (openingOrigins : OpeningReferencesAt references frames payload.openingIndices)
    (tagOrigins : TagReferencesAt references witness payload.tagIndices) :
    payload = referencePayload references payload.openingIndices payload.tagIndices := by
  have openingEq : payload.openingBytes = fun i => (references (payload.openingIndices i)).bytes := by
    funext i
    obtain ⟨frame, atFrame, sameBytes⟩ := corresponds.1 i
    obtain ⟨actual, atActual, authenticated⟩ := openingOrigins i
    have equality : frame = actual := Option.some.inj (atFrame.symm.trans atActual)
    subst frame
    exact sameBytes.trans authenticated
  have tagEq : payload.tagBytes = fun i => referenceTag (references (payload.tagIndices i)) := by
    funext i
    exact Option.some.inj ((corresponds.2 i).symm.trans (tagOrigins i))
  change Payload.mk payload.openingIndices payload.tagIndices payload.openingBytes payload.tagBytes = _
  exact congrArg₂ (Payload.mk payload.openingIndices payload.tagIndices) openingEq tagEq

/-- The actual released record is honest because its values were authenticated,
not because an index-knowledge predicate was assumed for the future spend. -/
theorem Payload.release_prior_of_authenticated (payload : Payload)
    (references : Fin 113 → ReferenceOpening) {frames : List Frame} {witness : Stack}
    (corresponds : payload.Matches frames witness)
    (openingOrigins : OpeningReferencesAt references frames payload.openingIndices)
    (tagOrigins : TagReferencesAt references witness payload.tagIndices) :
    PriorRequests references payload.openingSet payload.tagSet payload.release := by
  have honest := referencePayload_release_prior references payload.openingIndices payload.tagIndices
  rw [← payload.eq_reference_of_authenticated references corresponds openingOrigins tagOrigins] at honest
  exact honest

/-- A complete deterministic release certificate for one authenticated accepted
spend, ready to serve as the prior transcript of another spend. -/
theorem Payload.authenticated_release (payload : Payload)
    (references : Fin 113 → ReferenceOpening) {frames : List Frame} {witness : Stack}
    (accepted : PQSB.TagAccepts 113 payload.openingIndices payload.tagIndices)
    (corresponds : payload.Matches frames witness)
    (openingOrigins : OpeningReferencesAt references frames payload.openingIndices)
    (tagOrigins : TagReferencesAt references witness payload.tagIndices) :
    PriorRequests references payload.openingSet payload.tagSet payload.release ∧
      payload.openingSet.card = 8 ∧ payload.tagSet.card = 3 ∧
      Disjoint payload.openingSet payload.tagSet ∧ (payload.openingSet ∪ payload.tagSet).card = 11 :=
  ⟨payload.release_prior_of_authenticated references corresponds openingOrigins tagOrigins,
    payload.release_set_facts accepted⟩

end PQSBImprove.Security.ChainAdapter
