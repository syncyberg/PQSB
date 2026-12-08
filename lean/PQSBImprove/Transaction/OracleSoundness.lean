/- Raw native-P2WSH soundness for a consistent pair of hash algorithms.
SHA256d, HASH160 and script hashing are composed from these same two functions.
The parser, UTXO lookup, DER checks, secp256k1 arithmetic and indexed execution
remain concrete. This deterministic theorem applies to arbitrary supplied
functions; it assigns no probability distribution to them. -/
import PQSBImprove.Transaction.Generated

namespace PQSBImprove.Transaction.OracleSoundness
open Selection Segwit ECDSA

/-- Output widths are part of the interface, while input bytes are unrestricted. -/
structure Algorithms where
  sha256 : Bytes → Fin 32 → UInt8
  ripemd160 : Bytes → Fin 20 → UInt8

def Algorithms.sha256Bytes (algorithms : Algorithms) (input : Bytes) : Bytes :=
  List.ofFn (algorithms.sha256 input)

def Algorithms.hash256 (algorithms : Algorithms) (input : Bytes) : Fin 32 → UInt8 :=
  algorithms.sha256 (algorithms.sha256Bytes input)

def Algorithms.hash160 (algorithms : Algorithms) (input : Bytes) : Fin 20 → UInt8 :=
  algorithms.ripemd160 (algorithms.sha256Bytes input)

def Algorithms.scriptHash (algorithms : Algorithms) (mode : Bool) (input : Bytes) : Fin 20 → UInt8 :=
  if mode then algorithms.hash160 input else algorithms.ripemd160 input

def Algorithms.environment (algorithms : Algorithms) (context : Sighash.Context) :
    Environment Curve.Point := Curve.environment algorithms.scriptHash algorithms.hash256 context

def concreteAlgorithms : Algorithms := ⟨Hash.sha256, Hash.ripemd160⟩

@[simp] theorem concrete_sha256Bytes (input : Bytes) :
    concreteAlgorithms.sha256Bytes input = Hash.SHA256.digestBytes input := Hash.sha256_bytes input

@[simp] theorem concrete_hash256 : concreteAlgorithms.hash256 = Hash.hash256 := by
  funext input
  change Hash.sha256 (List.ofFn (Hash.sha256 input)) = Hash.sha256 (Hash.SHA256.digestBytes input)
  rw [Hash.sha256_bytes]

@[simp] theorem concrete_hash160 : concreteAlgorithms.hash160 = Hash.hash160 := by
  funext input
  change Hash.ripemd160 (List.ofFn (Hash.sha256 input)) = Hash.ripemd160 (Hash.SHA256.digestBytes input)
  rw [Hash.sha256_bytes]

@[simp] theorem concrete_scriptHash : concreteAlgorithms.scriptHash = Hash.scriptHash := by
  funext mode input
  unfold Algorithms.scriptHash
  rw [concrete_hash160]
  rfl

@[simp] theorem concrete_environment (context : Sighash.Context) :
    concreteAlgorithms.environment context = concreteEnvironment context := by
  simp only [Algorithms.environment, concrete_scriptHash, concrete_hash256, concreteEnvironment]

def verify (algorithms : Algorithms) (pool : Bytecode.CommitmentPool) (first : Nat)
    (pub raw : Bytes) (index : Nat) (coins : UtxoSet) : Bool :=
  verifyPQSB algorithms.sha256 algorithms.scriptHash algorithms.hash256 pool first pub raw index coins

/-- The independent source-shaped script generator is retained in this checker. -/
def verifyGenerated (algorithms : Algorithms) (pool : Bytecode.CommitmentPool) (first : Nat)
    (pub raw : Bytes) (index : Nat) (coins : UtxoSet) : Bool :=
  match Generator.Source.script (Bytecode.poolBytes pool) pub (limits first) with
  | none => false
  | some expected =>
    match prepare raw index coins with
    | none => false
    | some prepared =>
      decide (prepared.output.script = p2wsh algorithms.sha256 expected) &&
        verifyNative algorithms.sha256 (algorithms.environment prepared.context).backend.crypto
          prepared.input.scriptSig prepared.output.script prepared.wire

theorem verifyGenerated_eq_verify (algorithms : Algorithms) (pool : Bytecode.CommitmentPool)
    {first : Nat} (supported : first ∈ [55, 56, 57, 58]) (pub : Bytes) (pubBound : pub.length ≤ 75)
    (raw : Bytes) (index : Nat) (coins : UtxoSet) :
    verifyGenerated algorithms pool first pub raw index coins =
      verify algorithms pool first pub raw index coins := by
  unfold verifyGenerated
  rw [Generator.script_eq_fullBytes pool supported pub pubBound]
  rfl

@[simp] theorem concrete_verify (pool : Bytecode.CommitmentPool) (first : Nat)
    (pub raw : Bytes) (index : Nat) (coins : UtxoSet) :
    verify concreteAlgorithms pool first pub raw index coins =
      verifyConcrete pool first pub raw index coins := by
  unfold verify
  rw [concrete_scriptHash, concrete_hash256]
  rfl

@[simp] theorem concrete_verifyGenerated (pool : Bytecode.CommitmentPool) (first : Nat)
    (pub raw : Bytes) (index : Nat) (coins : UtxoSet) :
    verifyGenerated concreteAlgorithms pool first pub raw index coins =
      Transaction.verifyGenerated pool first pub raw index coins := by
  unfold verifyGenerated Transaction.verifyGenerated
  simp only [concrete_environment]
  rw [show concreteAlgorithms.sha256 = Hash.sha256 from rfl]
  cases Generator.Source.script (Bytecode.poolBytes pool) pub (limits first) with
  | none => rfl
  | some expected =>
    cases prepare raw index coins <;> rfl

/-- Acceptance retains the same decoded transaction, UTXO-derived context,
actual witness script and full fixed-construction conclusion. A differing
executed script is exposed as an explicit collision in the supplied SHA256. -/
theorem spend_sound (algorithms : Algorithms) (pool : Bytecode.CommitmentPool) {first : Nat}
    (supported : first ∈ [55, 56, 57, 58]) (pub : Bytes) (pubSize : pub.length ≤ 75)
    (raw : Bytes) (index : Nat) (coins : UtxoSet)
    (accepted : verify algorithms pool first pub raw index coins = true) :
    ∃ prepared : Prepared raw index coins,
      prepare raw index coins = some prepared ∧
      prepared.output.script = p2wsh algorithms.sha256 (fullBytes pool first pub) ∧
      ((∃ (actual : Bytes) (stack : Stack), prepared.wire = stack.reverse ++ [actual] ∧
          actual.length ≤ 10000 ∧ prepared.input.scriptSig = [] ∧
          HashCollision algorithms.sha256 (fullBytes pool first pub) actual) ∨
        ∃ witness : Stack, prepared.wire = witness.reverse ++ [fullBytes pool first pub] ∧
          prepared.input.scriptSig = [] ∧ prepared.wire.length = 45 ∧
          (∀ item ∈ witness, item.length ≤ 520) ∧
          FixedSoundness (algorithms.environment prepared.context) pool first pub witness) := by
  obtain ⟨prepared, found, locking, checked⟩ :=
    verifyPQSB_prepared algorithms.sha256 algorithms.scriptHash algorithms.hash256
      pool first pub raw index coins accepted
  refine ⟨prepared, found, locking, ?_⟩
  rcases native_expected_script_or_collision algorithms.sha256
      (algorithms.environment prepared.context).backend.crypto (fullBytes pool first pub)
      prepared.input.scriptSig prepared.wire checked with collision | same
  · exact Or.inl collision
  · obtain ⟨witness, wireEq, envelope, ran⟩ := same
    have sound : FixedSoundness (algorithms.environment prepared.context) pool first pub witness :=
      secp256k1_full_script_sound algorithms.scriptHash algorithms.hash256 prepared.context
        pool supported pub pubSize witness ran
    refine Or.inr ⟨witness, wireEq, envelope.1, ?_, envelope.2.2.2, sound⟩
    simp [wireEq, sound.witness_length]

/-- The trace remains tied to the same prepared context and original witness.
All 33 ECV checks and the ordinary spend signature are retained in Valid. -/
theorem spend_trace (algorithms : Algorithms) (pool : Bytecode.CommitmentPool) {first : Nat}
    (supported : first ∈ [55, 56, 57, 58]) (pub : Bytes) (pubSize : pub.length ≤ 75)
    (raw : Bytes) (index : Nat) (coins : UtxoSet)
    (accepted : verify algorithms pool first pub raw index coins = true) :
    ∃ prepared : Prepared raw index coins,
      prepare raw index coins = some prepared ∧
      prepared.output.script = p2wsh algorithms.sha256 (fullBytes pool first pub) ∧
      ((∃ (actual : Bytes) (stack : Stack), prepared.wire = stack.reverse ++ [actual] ∧
          actual.length ≤ 10000 ∧ prepared.input.scriptSig = [] ∧
          HashCollision algorithms.sha256 (fullBytes pool first pub) actual) ∨
        ∃ witness : Stack, prepared.wire = witness.reverse ++ [fullBytes pool first pub] ∧
          prepared.input.scriptSig = [] ∧ prepared.wire.length = 45 ∧
          (∀ item ∈ witness, item.length ≤ 520) ∧
          ∃ trace : WitnessTrace,
            trace.Valid (algorithms.environment prepared.context) pool first pub witness) := by
  obtain ⟨prepared, found, locking, cases⟩ := spend_sound algorithms pool supported pub pubSize
    raw index coins accepted
  refine ⟨prepared, found, locking, ?_⟩
  rcases cases with collision | sound
  · exact Or.inl collision
  · obtain ⟨witness, wire, empty, length, items, sound⟩ := sound
    exact Or.inr ⟨witness, wire, empty, length, items, sound.trace⟩

theorem resource_limits (algorithms : Algorithms) (trace : WitnessTrace) (context : Sighash.Context)
    (pool : Bytecode.CommitmentPool) {first : Nat} (supported : first ∈ [55, 56, 57, 58])
    (pub : Bytes) (pubBound : pub.length ≤ 75) (witness : Stack)
    (valid : trace.Valid (algorithms.environment context) pool first pub witness)
    (items : Resources.ItemsBounded witness) {code : List Token}
    (decoded : Segwit.decode (fullBytes pool first pub) = some code) (count : Nat) {output : State}
    (accepted : run (algorithms.environment context).backend.crypto (code.take count)
      ⟨witness, fullBytes pool first pub⟩ = some output) :
    (fullBytes pool first pub).length < 10000 ∧
      Resources.tokenOpcodeCount (code.take count) ≤ 201 ∧
      output.stack.length ≤ 1000 ∧ Resources.ItemsBounded output.stack := by
  apply Resources.full_prefix_limits _ ?_ pool supported pub pubBound witness valid.2.1
    items decoded count accepted
  intro mode bytes
  change (List.ofFn (algorithms.scriptHash mode bytes)).length ≤ 520
  simp

def referenceTag (algorithms : Algorithms) (reference : ReferenceOpening) : Bytes :=
  algorithms.sha256Bytes reference.bytes

def TagReferencesAt (algorithms : Algorithms) (references : Fin 113 → ReferenceOpening)
    (witness : Stack) (indices : Fin 3 → Fin 113) : Prop :=
  ∀ i : Fin 3, witness[42 - i.val]? = some (referenceTag algorithms (references (indices i)))

/-- A collision identifies the actual original witness tag and the selected
reference's SHA256 tag, with their unequal bytes and equal RIPEMD160 replies. -/
def TagCollision (algorithms : Algorithms) (references : Fin 113 → ReferenceOpening)
    (witness : Stack) : Prop :=
  ∃ i : Fin 3, ∃ j : Fin 113, ∃ tag,
    witness[42 - i.val]? = some tag ∧ tag ≠ referenceTag algorithms (references j) ∧
      algorithms.ripemd160 tag = algorithms.ripemd160 (referenceTag algorithms (references j))

@[simp] theorem concrete_referenceTag (reference : ReferenceOpening) :
    referenceTag concreteAlgorithms reference = Segwit.referenceTag reference :=
  concrete_sha256Bytes reference.bytes

@[simp] theorem concrete_tagReferencesAt (references : Fin 113 → ReferenceOpening)
    (witness : Stack) (indices : Fin 3 → Fin 113) :
    TagReferencesAt concreteAlgorithms references witness indices ↔
      Segwit.TagReferencesAt references witness indices := by
  simp only [TagReferencesAt, concrete_referenceTag, Segwit.TagReferencesAt]

@[simp] theorem concrete_tagCollision (references : Fin 113 → ReferenceOpening) (witness : Stack) :
    TagCollision concreteAlgorithms references witness ↔ Segwit.TagCollision references witness := by
  simp only [TagCollision, concrete_referenceTag, Segwit.TagCollision]
  rfl

/-- Authentication reuses the exact indexed selection, even for repeated pool
commitments. It requires no injectivity or collision-resistance assumption. -/
theorem indexed_references_or_collision (algorithms : Algorithms)
    (references : Fin 113 → ReferenceOpening)
    {witness : Stack} {frames : List Frame} {es : Fin 8 → Bytes} {ts : Fin 3 → Bytes}
    (openingIndices : Fin 8 → Fin 113) (tagIndices : Fin 3 → Fin 113)
    (openingValues : ∀ i, es i = List.ofFn (algorithms.scriptHash true (references (openingIndices i)).bytes))
    (tagValues : ∀ i, ts i = List.ofFn (algorithms.scriptHash true (references (tagIndices i)).bytes))
    (openings : OpeningsBound (fun mode bytes => List.ofFn (algorithms.scriptHash mode bytes)) witness frames es)
    (tags : TagsBound (fun mode bytes => List.ofFn (algorithms.scriptHash mode bytes)) witness ts) :
    (OpeningReferencesAt references frames openingIndices ∧
      TagReferencesAt algorithms references witness tagIndices) ∨
      OpeningCollision algorithms.scriptHash references frames ∨ TagCollision algorithms references witness := by
  classical
  by_cases openingCollision : OpeningCollision algorithms.scriptHash references frames
  · exact Or.inr (Or.inl openingCollision)
  by_cases tagCollision : TagCollision algorithms references witness
  · exact Or.inr (Or.inr tagCollision)
  left
  constructor
  · intro i
    obtain ⟨frame, atFrame, _, checked⟩ := openings i
    have equalHashes : algorithms.scriptHash true frame.opening =
        algorithms.scriptHash true (references (openingIndices i)).bytes :=
      List.ofFn_inj.mp (checked.trans (openingValues i))
    refine ⟨frame, atFrame, ?_⟩
    by_contra different
    exact openingCollision ⟨i, openingIndices i, frame, atFrame, different, equalHashes⟩
  · intro i
    obtain ⟨tag, atTag, checked⟩ := tags i
    have equalHashes : algorithms.ripemd160 tag =
        algorithms.ripemd160 (referenceTag algorithms (references (tagIndices i))) :=
      List.ofFn_inj.mp (checked.trans (tagValues i))
    have same : tag = referenceTag algorithms (references (tagIndices i)) := by
      by_contra different
      exact tagCollision ⟨i, tagIndices i, tag, atTag, different, equalHashes⟩
    simpa only [same] using atTag

theorem indexed_authentication_or_collision (algorithms : Algorithms)
    (references : Fin 113 → ReferenceOpening)
    {witness rest : Stack} {frames : List Frame} {depths : Fin 8 → Nat}
    {es : Fin 8 → Bytes} {ts : Fin 3 → Bytes}
    (selected : PQSB.tagPoolRunDepth (Bytecode.poolBytes (referencePool algorithms.scriptHash references)) depths =
      some (es, ts, rest))
    (openings : OpeningsBound (fun mode bytes => List.ofFn (algorithms.scriptHash mode bytes)) witness frames es)
    (tags : TagsBound (fun mode bytes => List.ofFn (algorithms.scriptHash mode bytes)) witness ts) :
    ∃ openingIndices : Fin 8 → Fin 113, ∃ tagIndices : Fin 3 → Fin 113,
      ∃ remaining : List (Fin 113),
        PQSB.tagPoolRunDepth (List.finRange 113) depths = some (openingIndices, tagIndices, remaining) ∧
        PQSB.TagAccepts 113 openingIndices tagIndices ∧
        ((OpeningReferencesAt references frames openingIndices ∧
          TagReferencesAt algorithms references witness tagIndices) ∨
          OpeningCollision algorithms.scriptHash references frames ∨ TagCollision algorithms references witness) := by
  obtain ⟨openingIndices, tagIndices, remaining, indexed, accepted, _, _, _, openingValues, tagValues, _⟩ :=
    indexed_tag_selection (referencePool algorithms.scriptHash references) selected
  exact ⟨openingIndices, tagIndices, remaining, indexed, accepted,
    indexed_references_or_collision algorithms references openingIndices tagIndices
      openingValues tagValues openings tags⟩

attribute [local irreducible] PQSB.pairsD
attribute [local irreducible] Curve.affineFiber Curve.reducedFiber Curve.curveData
attribute [local irreducible] PQSB.tagArrangementCount PQSB.arrNum PQSB.IsTagArrangement PQSB.RelaxedAccepts

/-- The same original positions authenticate openings and tags, and the same
transaction/separator contexts supply the nine canonical and alternative digests. -/
def Authenticated (algorithms : Algorithms) (trace : WitnessTrace) (context : Sighash.Context)
    (references : Fin 113 → ReferenceOpening) (first : Nat) (pub : Bytes) (witness : Stack) : Prop :=
  ∃ openingIndices : Fin 8 → Fin 113, ∃ tagIndices : Fin 3 → Fin 113,
    ∃ remaining : List (Fin 113),
      PQSB.tagPoolRunDepth (List.finRange 113) trace.depths = some (openingIndices, tagIndices, remaining) ∧
      PQSB.TagAccepts 113 openingIndices tagIndices ∧
      OpeningReferencesAt references trace.frames openingIndices ∧
      TagReferencesAt algorithms references witness tagIndices ∧
      let before := fullBytes (referencePool algorithms.scriptHash references) first pub
      let tail := encode (finalCode pub)
      let openings := Finset.univ.image openingIndices
      let tags := Finset.univ.image tagIndices
      canonicalGateMessages (algorithms.environment context) first before tail ∈
        countedDigests (algorithms.environment context) references first before tail openings tags ∧
      (countedDigests (algorithms.environment context) references first before tail openings tags).card ≤
        PQSB.arrNum (PQSB.tagArrangementCount 113 openings tags) (gateLimit first)

theorem authenticate_or_collision (algorithms : Algorithms) (trace : WitnessTrace) (context : Sighash.Context)
    (references : Fin 113 → ReferenceOpening) {first : Nat}
    (supported : first ∈ [55, 56, 57, 58]) (pub : Bytes) (witness : Stack)
    (valid : trace.Valid (algorithms.environment context) (referencePool algorithms.scriptHash references)
      first pub witness) :
    Authenticated algorithms trace context references first pub witness ∨
      OpeningCollision algorithms.scriptHash references trace.frames ∨ TagCollision algorithms references witness := by
  classical
  obtain ⟨_, _, _, checks, _, _, _, selected, _, openings, tags⟩ := valid
  obtain ⟨openingIndices, tagIndices, remaining, indexed, accepted, origins⟩ :=
    indexed_authentication_or_collision algorithms references selected openings tags
  rcases origins with ⟨openingOrigins, tagOrigins⟩ | collision
  · left
    refine ⟨openingIndices, tagIndices, remaining, indexed, accepted, openingOrigins, tagOrigins, ?_, ?_⟩
    · simp only [countedDigests, Curve.TaggedDigestSet, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact indexed_tagged_predicate algorithms.scriptHash algorithms.hash256 context references
        openingIndices tagIndices accepted checks openingOrigins
    · exact countedDigests_bound (algorithms.environment context) references supported _ _ _ _
  · exact Or.inr collision

/-- The raw-spend result keeps the full trace even when authentication exposes
an opening/tag collision. The P2WSH collision branch remains distinct. -/
def SpendResult (algorithms : Algorithms) (references : Fin 113 → ReferenceOpening)
    (first : Nat) (pub raw : Bytes) (index : Nat) (coins : UtxoSet) : Prop :=
  ∃ prepared : Prepared raw index coins,
    prepare raw index coins = some prepared ∧
    prepared.output.script = p2wsh algorithms.sha256
      (fullBytes (referencePool algorithms.scriptHash references) first pub) ∧
    ((∃ (actual : Bytes) (stack : Stack), prepared.wire = stack.reverse ++ [actual] ∧
        actual.length ≤ 10000 ∧ prepared.input.scriptSig = [] ∧
        HashCollision algorithms.sha256 (fullBytes (referencePool algorithms.scriptHash references) first pub) actual) ∨
      ∃ witness : Stack, prepared.wire = witness.reverse ++
          [fullBytes (referencePool algorithms.scriptHash references) first pub] ∧
        prepared.input.scriptSig = [] ∧ prepared.wire.length = 45 ∧
        (∀ item ∈ witness, item.length ≤ 520) ∧
        ∃ trace : WitnessTrace,
          trace.Valid (algorithms.environment prepared.context) (referencePool algorithms.scriptHash references)
            first pub witness ∧
          (Authenticated algorithms trace prepared.context references first pub witness ∨
            OpeningCollision algorithms.scriptHash references trace.frames ∨ TagCollision algorithms references witness))

theorem spend_authenticated (algorithms : Algorithms) (references : Fin 113 → ReferenceOpening) {first : Nat}
    (supported : first ∈ [55, 56, 57, 58]) (pub : Bytes) (pubSize : pub.length ≤ 75)
    (raw : Bytes) (index : Nat) (coins : UtxoSet)
    (accepted : verify algorithms (referencePool algorithms.scriptHash references) first pub raw index coins = true) :
    SpendResult algorithms references first pub raw index coins := by
  obtain ⟨prepared, found, locking, cases⟩ := spend_trace algorithms
    (referencePool algorithms.scriptHash references) supported pub pubSize raw index coins accepted
  refine ⟨prepared, found, locking, ?_⟩
  rcases cases with collision | sound
  · exact Or.inl collision
  · obtain ⟨witness, wire, empty, length, items, trace, valid⟩ := sound
    exact Or.inr ⟨witness, wire, empty, length, items, trace, valid,
      authenticate_or_collision algorithms trace prepared.context references supported pub witness valid⟩

theorem generated_spend_authenticated (algorithms : Algorithms) (references : Fin 113 → ReferenceOpening)
    {first : Nat} (supported : first ∈ [55, 56, 57, 58]) (pub : Bytes) (pubSize : pub.length ≤ 75)
    (raw : Bytes) (index : Nat) (coins : UtxoSet)
    (accepted : verifyGenerated algorithms (referencePool algorithms.scriptHash references)
      first pub raw index coins = true) : SpendResult algorithms references first pub raw index coins := by
  rw [verifyGenerated_eq_verify algorithms _ supported pub pubSize] at accepted
  exact spend_authenticated algorithms references supported pub pubSize raw index coins accepted

end PQSBImprove.Transaction.OracleSoundness
