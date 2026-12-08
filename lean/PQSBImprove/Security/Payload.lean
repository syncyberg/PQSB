/- Encode the exact eight openings and three tags as an upstream hash-chain
signature payload. The secret sampler remains arbitrary; these are deterministic
verification and malleability equivalences, with no security-distribution claim. -/
import PQSBImprove.Security.HashChain

namespace PQSBImprove.Security.ChainAdapter
open Selection Segwit Encoding ECDSA Finset Introspection.Malleable OracleComp OracleSpec

structure Payload where
  openingIndices : Fin 8 → Fin 113
  tagIndices : Fin 3 → Fin 113
  openingBytes : Fin 8 → Bytes
  tagBytes : Fin 3 → Bytes

def Payload.selections (payload : Payload) : Fin 11 → Entry :=
  fun position => Fin.addCases (motive := fun _ => Entry)
    (fun i : Fin 8 => (payload.openingIndices i, 0))
    (fun i : Fin 3 => (payload.tagIndices i, 1)) position

def Payload.values (payload : Payload) : Fin 11 → Value :=
  fun position => Fin.addCases (motive := fun _ => Value)
    (fun i : Fin 8 => .inl (payload.openingBytes i))
    (fun i : Fin 3 => .inr (payload.tagBytes i)) position

/-- The encoded bytes are the actual original frame openings and witness tags. -/
def Payload.Matches (payload : Payload) (frames : List Frame) (witness : Stack) : Prop :=
  (∀ i : Fin 8, ∃ frame, frames[i.val]? = some frame ∧ payload.openingBytes i = frame.opening) ∧
  (∀ i : Fin 3, witness[42 - i.val]? = some (payload.tagBytes i))

def componentDepth : Fin 11 → Fin 2 :=
  fun position => Fin.addCases (motive := fun _ => Fin 2)
    (fun _ : Fin 8 => 0) (fun _ : Fin 3 => 1) position

/-- Requests at opening positions must name roots; tag positions must name tags.
The final admissibility check separately enforces the 113/422 arrangement. -/
def allowed (_ : Fin 11 → Option Entry) (position : Fin 11) (entry : Entry) : Bool :=
  decide (entry.2 = componentDepth position)

def admissible (entries : Fin 11 → Entry) : Bool :=
  decide ((∀ i : Fin 8, (entries (i.castAdd 3)).2 = 0) ∧
    (∀ i : Fin 3, (entries (i.natAdd 8)).2 = 1) ∧
    PQSB.TagAccepts 113 (fun i => (entries (i.castAdd 3)).1) (fun i => (entries (i.natAdd 8)).1))

/-- Literal upstream scheme, parameterized by an arbitrary secret distribution.
No uniform sampler on the infinite byte-list type is installed. -/
def base (secretSampler : ProbComp (Fin 113 → Bytes)) :=
  HashChain.scheme (X := Bytes) (V := Bytes) (N := 113) (d := 1) (t := 11)
    secretSampler allowed admissible (by decide : 0 < 11)

theorem admissible_payload (payload : Payload) :
    admissible payload.selections = decide (PQSB.TagAccepts 113 payload.openingIndices payload.tagIndices) := by
  simp [admissible, Payload.selections]

theorem forall_components (payload : Payload) (property : Entry → Value → Prop) :
    (∀ i, property (payload.selections i) (payload.values i)) ↔
      (∀ i, property (payload.openingIndices i, 0) (.inl (payload.openingBytes i))) ∧
      (∀ i, property (payload.tagIndices i, 1) (.inr (payload.tagBytes i))) := by
  constructor
  · intro all
    exact ⟨fun i => by simpa [Payload.selections, Payload.values] using all (i.castAdd 3),
      fun i => by simpa [Payload.selections, Payload.values] using all (i.natAdd 8)⟩
  · rintro ⟨openings, tags⟩ i
    refine Fin.addCases (m := 8) (n := 3) (fun j => ?_) (fun j => ?_) i
    · simpa [Payload.selections, Payload.values] using openings j
    · simpa [Payload.selections, Payload.values] using tags j

/-- Upstream base verification checks exactly the selected-byte hashes and the
same accepted arrangement, with no reinterpretation of frame or tag values. -/
theorem payload_verify_iff (secretSampler : ProbComp (Fin 113 → Bytes))
    (pool : Fin 113 → Bytes) (payload : Payload) :
    (base secretSampler).verify oracle pool payload.selections payload.values = true ↔
      PQSB.TagAccepts 113 payload.openingIndices payload.tagIndices ∧
      (∀ i, List.ofFn (Hash.scriptHash true (payload.openingBytes i)) = pool (payload.openingIndices i)) ∧
      (∀ i, List.ofFn (Hash.scriptHash false (payload.tagBytes i)) = pool (payload.tagIndices i)) := by
  unfold base
  rw [HashChain.verify_iff, admissible_payload, decide_eq_true_eq,
    forall_components payload (fun entry value => HashChain.checkOpening oracle pool entry value = true)]
  simp only [checkOpening_zero, checkOpening_one, decide_eq_true_eq]

/-- Actual byte-level hash checks suffice for base validity, including before
reference authentication has ruled out commitment-hash collisions. -/
theorem payload_verified_of_bounds (secretSampler : ProbComp (Fin 113 → Bytes))
    (pool : Fin 113 → Bytes) (payload : Payload) {frames : List Frame} {witness : Stack}
    {selectedOpenings : Fin 8 → Bytes} {selectedTags : Fin 3 → Bytes}
    (accepted : PQSB.TagAccepts 113 payload.openingIndices payload.tagIndices)
    (corresponds : payload.Matches frames witness)
    (openingValues : ∀ i, selectedOpenings i = pool (payload.openingIndices i))
    (tagValues : ∀ i, selectedTags i = pool (payload.tagIndices i))
    (openings : OpeningsBound (fun mode bytes => List.ofFn (Hash.scriptHash mode bytes))
      witness frames selectedOpenings)
    (tags : TagsBound (fun mode bytes => List.ofFn (Hash.scriptHash mode bytes)) witness selectedTags) :
    (base secretSampler).verify oracle pool payload.selections payload.values = true := by
  apply (payload_verify_iff secretSampler pool payload).mpr
  refine ⟨accepted, ?_, ?_⟩
  · intro i
    obtain ⟨frame, atFrame, _, checked⟩ := openings i
    obtain ⟨actual, atActual, same⟩ := corresponds.1 i
    have equality : actual = frame := Option.some.inj (atActual.symm.trans atFrame)
    subst actual
    rw [same]
    exact checked.trans (openingValues i)
  · intro i
    obtain ⟨tag, atTag, checked⟩ := tags i
    have equality : tag = payload.tagBytes i := Option.some.inj (atTag.symm.trans (corresponds.2 i))
    rw [← equality]
    exact checked.trans (tagValues i)

/-- Extract a payload containing the original spending values directly from
the checked frame/tag slots and the exact indexed pool selection. -/
theorem exists_verified_payload (secretSampler : ProbComp (Fin 113 → Bytes))
    (pool : Fin 113 → Bytes) (openingIndices : Fin 8 → Fin 113) (tagIndices : Fin 3 → Fin 113)
    {frames : List Frame} {witness : Stack}
    {selectedOpenings : Fin 8 → Bytes} {selectedTags : Fin 3 → Bytes}
    (accepted : PQSB.TagAccepts 113 openingIndices tagIndices)
    (openingValues : ∀ i, selectedOpenings i = pool (openingIndices i))
    (tagValues : ∀ i, selectedTags i = pool (tagIndices i))
    (openings : OpeningsBound (fun mode bytes => List.ofFn (Hash.scriptHash mode bytes))
      witness frames selectedOpenings)
    (tags : TagsBound (fun mode bytes => List.ofFn (Hash.scriptHash mode bytes)) witness selectedTags) :
    ∃ payload : Payload,
      payload.openingIndices = openingIndices ∧ payload.tagIndices = tagIndices ∧
      payload.Matches frames witness ∧
      (base secretSampler).verify oracle pool payload.selections payload.values = true := by
  classical
  let payload : Payload := ⟨openingIndices, tagIndices,
    fun i => (Classical.choose (openings i)).opening, fun i => Classical.choose (tags i)⟩
  have corresponds : payload.Matches frames witness := by
    constructor
    · intro i
      exact ⟨Classical.choose (openings i), (Classical.choose_spec (openings i)).1, rfl⟩
    · intro i
      exact (Classical.choose_spec (tags i)).1
  exact ⟨payload, rfl, rfl, corresponds,
    payload_verified_of_bounds secretSampler pool payload accepted corresponds openingValues tagValues openings tags⟩

theorem Payload.derivable_iff (payload : Payload) {frames : List Frame} {witness : Stack}
    (corresponds : payload.Matches frames witness) {t : Nat} (transcript : Transcript t) :
    (∀ i, HashChain.Derivable' oracle transcript (payload.selections i).2 (payload.values i)) ↔
      WitnessDerivable transcript frames witness := by
  rw [forall_components payload (fun entry value => HashChain.Derivable' oracle transcript entry.2 value)]
  constructor
  · rintro ⟨openingDerived, tagDerived⟩
    constructor
    · intro i
      obtain ⟨frame, atFrame, same⟩ := corresponds.1 i
      exact ⟨frame, atFrame, by simpa only [same] using openingDerived i⟩
    · intro i
      exact ⟨payload.tagBytes i, corresponds.2 i, tagDerived i⟩
  · rintro ⟨openingDerived, tagDerived⟩
    constructor
    · intro i
      obtain ⟨frame, atFrame, same⟩ := corresponds.1 i
      obtain ⟨actual, atActual, derived⟩ := openingDerived i
      have equality : actual = frame := Option.some.inj (atActual.symm.trans atFrame)
      subst actual
      simpa only [same] using derived
    · intro i
      obtain ⟨tag, atTag, derived⟩ := tagDerived i
      have equality : tag = payload.tagBytes i := Option.some.inj (atTag.symm.trans (corresponds.2 i))
      simpa only [equality] using derived

/-- Literal membership in upstream Mall is verification plus derivability of
all actual witness values. This exposes the exact base-game event boundary. -/
theorem payload_mall_iff (secretSampler : ProbComp (Fin 113 → Bytes))
    (pool : Fin 113 → Bytes) (payload : Payload) {frames : List Frame} {witness : Stack}
    (corresponds : payload.Matches frames witness) (transcript : Transcript 11) :
    (payload.selections, payload.values) ∈ (base secretSampler).mall oracle pool transcript ↔
      (base secretSampler).verify oracle pool payload.selections payload.values = true ∧
        WitnessDerivable transcript frames witness := by
  unfold base
  rw [HashChain.mem_mall_iff, payload.derivable_iff corresponds]

theorem payload_not_mall_of_nonderivable (secretSampler : ProbComp (Fin 113 → Bytes))
    (pool : Fin 113 → Bytes) (payload : Payload) {frames : List Frame} {witness : Stack}
    (corresponds : payload.Matches frames witness) (transcript : Transcript 11)
    (notDerived : ¬ WitnessDerivable transcript frames witness) :
    (payload.selections, payload.values) ∉ (base secretSampler).mall oracle pool transcript :=
  fun member => notDerived ((payload_mall_iff secretSampler pool payload corresponds transcript).mp member).2

/-- Populate an encoded payload from the authenticated reference values; the
separate Matches theorem proves these are the actual spending bytes. -/
def referencePayload (references : Fin 113 → ReferenceOpening)
    (openingIndices : Fin 8 → Fin 113) (tagIndices : Fin 3 → Fin 113) : Payload where
  openingIndices := openingIndices
  tagIndices := tagIndices
  openingBytes := fun i => (references (openingIndices i)).bytes
  tagBytes := fun i => referenceTag (references (tagIndices i))

theorem referencePayload_matches (references : Fin 113 → ReferenceOpening)
    (openingIndices : Fin 8 → Fin 113) (tagIndices : Fin 3 → Fin 113)
    {frames : List Frame} {witness : Stack}
    (openingOrigins : OpeningReferencesAt references frames openingIndices)
    (tagOrigins : TagReferencesAt references witness tagIndices) :
    (referencePayload references openingIndices tagIndices).Matches frames witness := by
  constructor
  · intro i
    obtain ⟨frame, atFrame, same⟩ := openingOrigins i
    exact ⟨frame, atFrame, same.symm⟩
  · exact tagOrigins

theorem referencePayload_verified (secretSampler : ProbComp (Fin 113 → Bytes))
    (references : Fin 113 → ReferenceOpening)
    (openingIndices : Fin 8 → Fin 113) (tagIndices : Fin 3 → Fin 113)
    (accepted : PQSB.TagAccepts 113 openingIndices tagIndices) :
    (base secretSampler).verify oracle
      (fun i => List.ofFn (referencePool Hash.scriptHash references i))
      (referencePayload references openingIndices tagIndices).selections
      (referencePayload references openingIndices tagIndices).values = true := by
  apply (payload_verify_iff secretSampler _ _).mpr
  refine ⟨accepted, fun _ => rfl, ?_⟩
  intro i
  simp only [referencePayload, referencePool, referenceTag, Hash.scriptHash_false,
    Hash.scriptHash_true, Hash.hash160]

end PQSBImprove.Security.ChainAdapter
