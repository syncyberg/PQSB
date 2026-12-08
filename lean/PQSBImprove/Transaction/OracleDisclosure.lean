/- Literal typed hash-chain derivability at the same accepted raw-spend trace.
The restriction of the supplied algorithms determines every commitment and
honest reply. Terminal-commitment ambiguity is an explicit setup branch;
no global oracle injectivity or acceptance-to-security implication is assumed. -/
import PQSBImprove.Transaction.OracleSoundness
import PQSBImprove.Transaction.QueryBridge
import PQSBImprove.Security.Payload
import PQSBImprove.Security.DerivableIndices

namespace PQSBImprove.Transaction.OracleDisclosure
open Selection Segwit ECDSA Encoding OracleComp OracleSpec Introspection.Malleable
open Security.TypedHashChain OracleSoundness Security.FixedQueries Curve.DigestSampling

def tables (algorithms : Algorithms) : Tables :=
  (fun item => algorithms.sha256 (bytes item), fun item => algorithms.ripemd160 (bytes item))

def secrets (references : Fin 113 → ReferenceOpening) : Fin 113 → Item :=
  fun index => referenceItem (references index)

theorem commit_eq (algorithms : Algorithms) (references : Fin 113 → ReferenceOpening) :
    HashChain.commit (liftTable (tables algorithms)) (secrets references) =
      fun index => embedTerminal (referencePool algorithms.scriptHash references index) := by
  funext index
  rfl

theorem commit_bytes (algorithms : Algorithms) (references : Fin 113 → ReferenceOpening)
    (index : Fin 113) :
    bytes (HashChain.commit (liftTable (tables algorithms)) (secrets references) index) =
      List.ofFn (referencePool algorithms.scriptHash references index) := by
  rw [commit_eq]
  rfl

@[simp] theorem concrete_tables : tables concreteAlgorithms = Security.TypedHashChain.concrete := rfl

structure Payload where
  openingIndices : Fin 8 → Fin 113
  tagIndices : Fin 3 → Fin 113
  openingItems : Fin 8 → Item
  tagItems : Fin 3 → Item

def Payload.selections (payload : Payload) : Fin 11 → HashChain.Sel 113 1 :=
  fun position => Fin.addCases (motive := fun _ => HashChain.Sel 113 1)
    (fun index : Fin 8 => (payload.openingIndices index, 0))
    (fun index : Fin 3 => (payload.tagIndices index, 1)) position

def Payload.values (payload : Payload) : Fin 11 → HashChain.Val Item Item :=
  fun position => Fin.addCases (motive := fun _ => HashChain.Val Item Item)
    (fun index : Fin 8 => .inl (payload.openingItems index))
    (fun index : Fin 3 => .inr (payload.tagItems index)) position

def Payload.Matches (payload : Payload) (trace : WitnessTrace) (witness : Stack) : Prop :=
  (∀ index : Fin 8, ∃ frame, trace.frames[index.val]? = some frame ∧
    bytes (payload.openingItems index) = frame.opening) ∧
  (∀ index : Fin 3, witness[42 - index.val]? = some (bytes (payload.tagItems index)))

def Payload.Derivable (payload : Payload) (algorithms : Algorithms) {count : Nat}
    (transcript : Requests (HashChain.Sel 113 1) (HashChain.Val Item Item) count) : Prop :=
  ∀ position, HashChain.Derivable' (liftTable (tables algorithms)) transcript
    (payload.selections position).2 (payload.values position)

theorem forall_components (payload : Payload)
    (property : HashChain.Sel 113 1 → HashChain.Val Item Item → Prop) :
    (∀ position, property (payload.selections position) (payload.values position)) ↔
      (∀ index, property (payload.openingIndices index, 0) (.inl (payload.openingItems index))) ∧
      (∀ index, property (payload.tagIndices index, 1) (.inr (payload.tagItems index))) := by
  constructor
  · intro all
    exact ⟨fun index => by simpa [Payload.selections, Payload.values] using all (index.castAdd 3),
      fun index => by simpa [Payload.selections, Payload.values] using all (index.natAdd 8)⟩
  · rintro ⟨openings, tags⟩ position
    refine Fin.addCases (m := 8) (n := 3) (fun index => ?_) (fun index => ?_) position
    · simpa [Payload.selections, Payload.values] using openings index
    · simpa [Payload.selections, Payload.values] using tags index

def referencePayload (algorithms : Algorithms) (references : Fin 113 → ReferenceOpening)
    (openingIndices : Fin 8 → Fin 113) (tagIndices : Fin 3 → Fin 113) : Payload :=
  ⟨openingIndices, tagIndices, fun index => referenceItem (references (openingIndices index)),
    fun index => embedMiddle (algorithms.sha256 (references (tagIndices index)).bytes)⟩

theorem referencePayload_matches (algorithms : Algorithms) (references : Fin 113 → ReferenceOpening)
    (openingIndices : Fin 8 → Fin 113) (tagIndices : Fin 3 → Fin 113)
    (trace : WitnessTrace) (witness : Stack)
    (openingOrigins : OpeningReferencesAt references trace.frames openingIndices)
    (tagOrigins : OracleSoundness.TagReferencesAt algorithms references witness tagIndices) :
    (referencePayload algorithms references openingIndices tagIndices).Matches trace witness := by
  constructor
  · intro index
    obtain ⟨frame, atFrame, same⟩ := openingOrigins index
    exact ⟨frame, atFrame, same.symm⟩
  · exact tagOrigins

def scheme (secretSampler : ProbComp (Fin 113 → Item)) :=
  HashChain.scheme (X := Item) (V := Item) (N := 113) (d := 1) (t := 11)
    secretSampler Security.ChainAdapter.allowed Security.ChainAdapter.admissible
    (by decide : 0 < 11)

theorem referencePayload_checks (algorithms : Algorithms) (references : Fin 113 → ReferenceOpening)
    (openingIndices : Fin 8 → Fin 113) (tagIndices : Fin 3 → Fin 113) :
    ∀ position, HashChain.checkOpening (liftTable (tables algorithms))
      (HashChain.commit (liftTable (tables algorithms)) (secrets references))
      ((referencePayload algorithms references openingIndices tagIndices).selections position)
      ((referencePayload algorithms references openingIndices tagIndices).values position) = true := by
  apply (forall_components _ (fun entry value => HashChain.checkOpening
    (liftTable (tables algorithms)) (HashChain.commit (liftTable (tables algorithms)) (secrets references))
      entry value = true)).mpr
  constructor
  · intro index
    rw [commit_eq, checkOpening_root]
    rw [decide_eq_true_eq]
    rfl
  · intro index
    rw [commit_eq, checkOpening_tag]
    rw [decide_eq_true_eq]
    rfl

/-- The sampler is irrelevant to deterministic verification and Mall. These
are the literal upstream scheme operations used by the proved game bound. -/
theorem referencePayload_verified (algorithms : Algorithms) (references : Fin 113 → ReferenceOpening)
    (openingIndices : Fin 8 → Fin 113) (tagIndices : Fin 3 → Fin 113)
    (accepted : PQSB.TagAccepts 113 openingIndices tagIndices)
    (secretSampler : ProbComp (Fin 113 → Item)) :
    (scheme secretSampler).verify (liftTable (tables algorithms))
      (HashChain.commit (liftTable (tables algorithms)) (secrets references))
      (referencePayload algorithms references openingIndices tagIndices).selections
      (referencePayload algorithms references openingIndices tagIndices).values = true := by
  rw [scheme, HashChain.verify_iff]
  refine ⟨?_, referencePayload_checks algorithms references openingIndices tagIndices⟩
  simpa [Security.ChainAdapter.admissible, Payload.selections, referencePayload] using accepted

theorem Payload.mall_iff (payload : Payload) (algorithms : Algorithms)
    (publicKey : Fin 113 → Item) (secretSampler : ProbComp (Fin 113 → Item))
    (transcript : Requests (HashChain.Sel 113 1) (HashChain.Val Item Item) 11) :
    (payload.selections, payload.values) ∈ (scheme secretSampler).mall
      (liftTable (tables algorithms)) publicKey transcript ↔
      (scheme secretSampler).verify (liftTable (tables algorithms)) publicKey
        payload.selections payload.values = true ∧ payload.Derivable algorithms transcript := by
  unfold scheme
  rw [HashChain.mem_mall_iff]
  rfl

theorem Payload.not_mall_of_nonderivable (payload : Payload) (algorithms : Algorithms)
    (publicKey : Fin 113 → Item) (secretSampler : ProbComp (Fin 113 → Item))
    (transcript : Requests (HashChain.Sel 113 1) (HashChain.Val Item Item) 11)
    (notDerived : ¬ payload.Derivable algorithms transcript) :
    (payload.selections, payload.values) ∉ (scheme secretSampler).mall
      (liftTable (tables algorithms)) publicKey transcript :=
  fun member => notDerived ((payload.mall_iff algorithms publicKey secretSampler transcript).mp member).2

theorem referencePayload_disclosed (algorithms : Algorithms) (references : Fin 113 → ReferenceOpening)
    (openingIndices : Fin 8 → Fin 113) (tagIndices : Fin 3 → Fin 113)
    {count : Nat} (openings tags : Finset (Fin 113))
    (transcript : Requests (HashChain.Sel 113 1) (HashChain.Val Item Item) count)
    (prior : Security.DerivableIndices.PriorRequests (tables algorithms) (secrets references)
      openings tags transcript)
    (unique : Function.Injective (HashChain.commit (liftTable (tables algorithms)) (secrets references)))
    (derived : (referencePayload algorithms references openingIndices tagIndices).Derivable algorithms transcript) :
    DisclosedIndices openings tags openingIndices tagIndices := by
  have checks := (forall_components _ (fun entry value => HashChain.checkOpening
    (liftTable (tables algorithms)) (HashChain.commit (liftTable (tables algorithms)) (secrets references))
      entry value = true)).mp (referencePayload_checks algorithms references openingIndices tagIndices)
  have derivable := (forall_components _ (fun entry value => HashChain.Derivable'
    (liftTable (tables algorithms)) transcript entry.2 value)).mp derived
  exact Security.DerivableIndices.disclosed_indices prior unique openingIndices tagIndices
    _ _ checks.1 checks.2 derivable.1 derivable.2

/-- All 9×256 digest words use the same composed algorithms and actual
separator contexts as the raw spending checker. -/
def queryTable (algorithms : Algorithms) (context : Sighash.Context)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) : Table :=
  fun query => ⟨(algorithms.environment context).messageNat
      (Sighash.actualGateContext pool first pub query.1) query.2,
    (algorithms.environment context).messageNat_lt _ _⟩

theorem queryTable_bytes (algorithms : Algorithms) (context : Sighash.Context)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (query : Query) :
    (queryTable algorithms context pool first pub query).val =
      unsigned (List.ofFn (algorithms.hash256
        (queryBytes algorithms.hash256 context pool first pub query))) := rfl

@[simp] theorem concrete_queryTable (context : Sighash.Context) (pool : Bytecode.CommitmentPool)
    (first : Nat) (pub : Bytes) :
    queryTable concreteAlgorithms context pool first pub = actualQueryTable context pool first pub := by
  exact congrArg (fun environment : Environment Curve.Point => fun query : Query =>
    (⟨environment.messageNat (Sighash.actualGateContext pool first pub query.1) query.2,
      environment.messageNat_lt _ _⟩ : Word)) (concrete_environment context)

theorem queryTable_canonical (algorithms : Algorithms) (context : Sighash.Context)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) :
    reduceVector (allAnswers (queryTable algorithms context pool first pub)) =
      canonicalGateMessages (algorithms.environment context) first
        (fullBytes pool first pub) (encode (finalCode pub)) := rfl

theorem queryTable_alternative (algorithms : Algorithms) (context : Sighash.Context)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (index : Fin 9)
    (hashType : Fin 256) (notAll : hashType ≠ 1) :
    alternativeScalars (alternativeAnswers (queryTable algorithms context pool first pub)) index hashType =
      (algorithms.environment context).message (Sighash.actualGateContext pool first pub index)
        (UInt8.ofNat hashType.val) := by
  have byteNotAll := (hashType_eq_one hashType).not.mpr notAll
  simp only [alternativeScalars, byteNotAll, ↓reduceDIte, alternativeAnswers]
  rfl

noncomputable def priorCandidates (algorithms : Algorithms) (context : Sighash.Context)
    (references : Fin 113 → ReferenceOpening) (first : Nat) (pub : Bytes)
    (openings tags : Finset (Fin 113)) : Finset (Fin 9 → ZMod scalarOrder) :=
  let environment := algorithms.environment context
  let before := fullBytes (referencePool algorithms.scriptHash references) first pub
  let tail := encode (finalCode pub)
  Curve.PriorDigestSet (gateLimit first) (fun index => (references index).signature.s)
    (otherGateMessagesAfter environment first before tail)
    (otherGateMessagesBefore environment first before tail) openings tags

theorem priorCandidates_eq_queryEvents (algorithms : Algorithms) (context : Sighash.Context)
    (references : Fin 113 → ReferenceOpening) (first : Nat) (pub : Bytes)
    (openings tags : Finset (Fin 113)) :
    priorCandidates algorithms context references first pub openings tags =
      queryEvents references first openings tags (alternativeAnswers
        (queryTable algorithms context (referencePool algorithms.scriptHash references) first pub)) := by
  classical
  unfold priorCandidates queryEvents Curve.PriorDigestSet
  apply Finset.biUnion_congr rfl
  intro selected _
  apply taggedDigestSet_congr_nonAll
  · intro index hashType notAll
    exact (queryTable_alternative algorithms context _ first pub index.succ hashType notAll).symm
  · intro index hashType notAll
    exact (queryTable_alternative algorithms context _ first pub index.castSucc hashType notAll).symm

/-- This is deterministic equality with the event already counted by the
ideal fixed-query theorem, not an assumption about its probability here. -/
theorem query_membership (algorithms : Algorithms) (context : Sighash.Context)
    (references : Fin 113 → ReferenceOpening) (first : Nat) (pub : Bytes)
    (openings tags : Finset (Fin 113)) :
    queryTable algorithms context (referencePool algorithms.scriptHash references) first pub ∈
      successes (queryEvents references first openings tags) ↔
    canonicalGateMessages (algorithms.environment context) first
        (fullBytes (referencePool algorithms.scriptHash references) first pub) (encode (finalCode pub)) ∈
      priorCandidates algorithms context references first pub openings tags := by
  classical
  simp only [successes, Finset.mem_filter, Finset.mem_univ, true_and, queryTable_canonical,
    priorCandidates_eq_queryEvents]

attribute [local irreducible] successes queryEvents priorCandidates
attribute [local irreducible] PQSB.pairsD Curve.affineFiber Curve.reducedFiber Curve.curveData
attribute [local irreducible] PQSB.tagArrangementCount PQSB.arrNum PQSB.IsTagArrangement PQSB.RelaxedAccepts

/-- A concrete payload is bound to the same execution and original selected
indices. For every honest prior transcript, it is nonderivable, setup has
duplicate commitments, or the same digest table belongs to the prior event. -/
def Outcome (algorithms : Algorithms) (trace : WitnessTrace) (context : Sighash.Context)
    (references : Fin 113 → ReferenceOpening) (first : Nat) (pub : Bytes) (witness : Stack) : Prop :=
  ∃ payload : Payload, ∃ remaining : List (Fin 113),
    payload.Matches trace witness ∧
    PQSB.tagPoolRunDepth (List.finRange 113) trace.depths =
      some (payload.openingIndices, payload.tagIndices, remaining) ∧
    PQSB.TagAccepts 113 payload.openingIndices payload.tagIndices ∧
    (∀ secretSampler : ProbComp (Fin 113 → Item),
      (scheme secretSampler).verify (liftTable (tables algorithms))
        (HashChain.commit (liftTable (tables algorithms)) (secrets references))
        payload.selections payload.values = true) ∧
    ∀ (count : Nat) (openings tags : Finset (Fin 113))
      (transcript : Requests (HashChain.Sel 113 1) (HashChain.Val Item Item) count),
      Security.DerivableIndices.PriorRequests (tables algorithms) (secrets references)
        openings tags transcript →
      (¬ payload.Derivable algorithms transcript) ∨
        (¬ Function.Injective (HashChain.commit (liftTable (tables algorithms)) (secrets references))) ∨
        (queryTable algorithms context (referencePool algorithms.scriptHash references) first pub ∈
          successes (queryEvents references first openings tags) ∧
          tableProbability (queryEvents references first openings tags) ≤
            (priorCount first openings tags : ℚ) / (scalarOrder : ℚ) ^ 9 + Curve.WordCounting.reductionBias)

theorem authenticated_outcome (algorithms : Algorithms) (trace : WitnessTrace) (context : Sighash.Context)
    (references : Fin 113 → ReferenceOpening) {first : Nat}
    (supported : first ∈ [55, 56, 57, 58]) (pub : Bytes) (witness : Stack)
    (valid : trace.Valid (algorithms.environment context) (referencePool algorithms.scriptHash references)
      first pub witness)
    (authenticated : Authenticated algorithms trace context references first pub witness) :
    Outcome algorithms trace context references first pub witness := by
  classical
  obtain ⟨openingIndices, tagIndices, remaining, indexed, accepted, openingOrigins, tagOrigins, _⟩ := authenticated
  let payload := referencePayload algorithms references openingIndices tagIndices
  refine ⟨payload, remaining,
    referencePayload_matches algorithms references openingIndices tagIndices trace witness openingOrigins tagOrigins,
    indexed, accepted, referencePayload_verified algorithms references openingIndices tagIndices accepted, ?_⟩
  intro count openings tags transcript prior
  by_cases derived : payload.Derivable algorithms transcript
  · by_cases unique : Function.Injective (HashChain.commit (liftTable (tables algorithms)) (secrets references))
    · have disclosed := referencePayload_disclosed algorithms references openingIndices tagIndices
        openings tags transcript prior unique derived
      have member : canonicalGateMessages (algorithms.environment context) first
          (fullBytes (referencePool algorithms.scriptHash references) first pub) (encode (finalCode pub)) ∈
          priorCandidates algorithms context references first pub openings tags := by
        unfold priorCandidates
        exact prior_digest algorithms.scriptHash algorithms.hash256 context references openings tags
          accepted valid.2.2.2.1 openingOrigins disclosed
      exact Or.inr (Or.inr ⟨(query_membership algorithms context references first pub openings tags).mpr member,
        queryEvents_probability_le references supported openings tags⟩)
    · exact Or.inr (Or.inl unique)
  · exact Or.inl derived

/-- Full raw acceptance with the typed payload and prior-event alternatives.
Every conclusion is attached to the same Prepared object and witness trace. -/
def RawResult (algorithms : Algorithms) (references : Fin 113 → ReferenceOpening)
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
          ((Authenticated algorithms trace prepared.context references first pub witness ∧
              Outcome algorithms trace prepared.context references first pub witness) ∨
            OpeningCollision algorithms.scriptHash references trace.frames ∨
              OracleSoundness.TagCollision algorithms references witness))

theorem generated_spend_sound (algorithms : Algorithms) (references : Fin 113 → ReferenceOpening)
    {first : Nat} (supported : first ∈ [55, 56, 57, 58]) (pub : Bytes) (pubSize : pub.length ≤ 75)
    (raw : Bytes) (index : Nat) (coins : UtxoSet)
    (accepted : OracleSoundness.verifyGenerated algorithms (referencePool algorithms.scriptHash references)
      first pub raw index coins = true) : RawResult algorithms references first pub raw index coins := by
  obtain ⟨prepared, found, locking, cases⟩ := generated_spend_authenticated algorithms references
    supported pub pubSize raw index coins accepted
  refine ⟨prepared, found, locking, ?_⟩
  rcases cases with collision | sound
  · exact Or.inl collision
  · obtain ⟨witness, wire, empty, length, items, trace, valid, cases⟩ := sound
    refine Or.inr ⟨witness, wire, empty, length, items, trace, valid, ?_⟩
    rcases cases with authenticated | collision
    · exact Or.inl ⟨authenticated,
        authenticated_outcome algorithms trace prepared.context references supported pub witness valid authenticated⟩
    · exact Or.inr collision

theorem concrete_generated_spend_sound (references : Fin 113 → ReferenceOpening)
    {first : Nat} (supported : first ∈ [55, 56, 57, 58]) (pub : Bytes) (pubSize : pub.length ≤ 75)
    (raw : Bytes) (index : Nat) (coins : UtxoSet)
    (accepted : Transaction.verifyGenerated (referencePool Hash.scriptHash references)
      first pub raw index coins = true) : RawResult concreteAlgorithms references first pub raw index coins := by
  apply generated_spend_sound concreteAlgorithms references supported pub pubSize raw index coins
  simpa only [concrete_scriptHash, concrete_verifyGenerated] using accepted

end PQSBImprove.Transaction.OracleDisclosure
