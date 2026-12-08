/- A general forged payload with independently chosen ordered tag entries.
Only the honest-output embedding uses the source's first tag plan. Actual
accepted raw payloads embed with their original opening/tag indices and
bytes, without imposing a first-plan restriction on the adversary.

Construction and simulator transport below preserve the honest search and
all actual request replies while allowing an arbitrary checker on the larger
payload space. They deliberately do not transport ForgerBound: establishing
the puzzle bound for every general forged payload is a separate obligation.
Curve/ECV evidence remains in the raw trace or the supplied puzzle predicate,
not in an assumed validity proof stored inside the payload. -/
import PQSBImprove.Security.ConstructionRequests
import PQSBImprove.Transaction.OracleDisclosure

namespace PQSBImprove.Security.GeneralPayload
open Selection Segwit Generator TypedHashChain OracleComp OracleSpec
open Introspection.Script Introspection.Malleable

structure Payload where
  openingIndices : Fin 8 → Fin 113
  tagIndices : Fin 3 → Fin 113
  signs : Fin 8 → Bool
  values : Fin 11 → ConstructionRequests.Value

def Payload.assignment (payload : Payload) : SigningFibers.Assignment :=
  fun index => (payload.signs index, payload.openingIndices index)

def Payload.selections (payload : Payload) : Fin 11 → ConstructionRequests.Entry :=
  fun position => Fin.addCases (motive := fun _ => ConstructionRequests.Entry)
    (fun index : Fin 8 => (payload.openingIndices index, 0))
    (fun index : Fin 3 => (payload.tagIndices index, 1)) position

def Payload.baseOf (payload : Payload) :
    (Fin 11 → ConstructionRequests.Entry) × (Fin 11 → ConstructionRequests.Value) :=
  (payload.selections, payload.values)

def Payload.full (payload : Payload) : Requests ConstructionRequests.Entry ConstructionRequests.Value 11 :=
  fun slot => some (payload.selections slot, payload.values slot)

@[simp] theorem selections_opening (payload : Payload) (index : Fin 8) :
    payload.selections (index.castAdd 3) = (payload.openingIndices index, 0) := by
  simp only [Payload.selections, Fin.addCases_left]

@[simp] theorem selections_tag (payload : Payload) (index : Fin 3) :
    payload.selections (index.natAdd 8) = (payload.tagIndices index, 1) := by
  simp only [Payload.selections, Fin.addCases_right]

/-- This is a property of any independently selected tag triple. It is not
an equality to the honest source's first solution. -/
theorem admissible_iff (payload : Payload) :
    ChainAdapter.admissible payload.selections = true ↔
      PQSB.TagAccepts 113 payload.openingIndices payload.tagIndices := by
  simp [ChainAdapter.admissible, Payload.selections]

def embed (payload : ConstructionRequests.Payload) : Payload where
  openingIndices := ConstructionRequests.openings payload.assignment
  tagIndices := ConstructionRequests.tags payload.assignment
  signs := fun index => (payload.assignment index).1
  values := payload.values

@[simp] theorem embed_assignment (payload : ConstructionRequests.Payload) :
    (embed payload).assignment = payload.assignment := by
  funext index
  exact Prod.eta (payload.assignment index)

@[simp] theorem embed_baseOf (payload : ConstructionRequests.Payload) :
    (embed payload).baseOf = payload.baseOf := rfl

@[simp] theorem embed_full (payload : ConstructionRequests.Payload) :
    (embed payload).full = payload.full := rfl

theorem embed_injective : Function.Injective embed := by
  intro left right same
  cases left with
  | mk leftAssignment leftValues =>
    cases right with
    | mk rightAssignment rightValues =>
      have assignments := congrArg Payload.assignment same
      have values := congrArg Payload.values same
      simp only [embed_assignment] at assignments
      cases assignments
      cases values
      rfl

/-- The existing typed raw-trace payload already permits every selected
tag triple. Its byte values and entry order are retained literally. Signs
are independent metadata, to be constrained by the actual puzzle checker. -/
def ofTyped (payload : Transaction.OracleDisclosure.Payload) (signs : Fin 8 → Bool) : Payload :=
  ⟨payload.openingIndices, payload.tagIndices, signs, payload.values⟩

@[simp] theorem ofTyped_baseOf (payload : Transaction.OracleDisclosure.Payload) (signs : Fin 8 → Bool) :
    (ofTyped payload signs).baseOf = (payload.selections, payload.values) := rfl

/-- Match the same original frame openings and witness tag slots. Wrong
sum constructors remain expressible but cannot satisfy this relation. -/
def Payload.Matches (payload : Payload) (trace : Transaction.WitnessTrace) (witness : Stack) : Prop :=
  (∀ index : Fin 8, ∃ frame item, trace.frames[index.val]? = some frame ∧
    payload.values (index.castAdd 3) = .inl item ∧ bytes item = frame.opening) ∧
  (∀ index : Fin 3, ∃ item, payload.values (index.natAdd 8) = .inr item ∧
    witness[42 - index.val]? = some (bytes item))

theorem ofTyped_matches (payload : Transaction.OracleDisclosure.Payload) (signs : Fin 8 → Bool)
    (trace : Transaction.WitnessTrace) (witness : Stack) :
    (ofTyped payload signs).Matches trace witness ↔ payload.Matches trace witness := by
  simp only [Payload.Matches, ofTyped, Transaction.OracleDisclosure.Payload.values,
    Fin.addCases_left, Fin.addCases_right, Sum.inl.injEq, Sum.inr.injEq,
    exists_and_left, exists_eq_left', Transaction.OracleDisclosure.Payload.Matches]

theorem ofTyped_verified (payload : Transaction.OracleDisclosure.Payload) (signs : Fin 8 → Bool)
    (secretSampler : ProbComp (Fin 113 → Item)) (oracle : UpstreamTable) (publicKey : Fin 113 → Item) :
    (ConstructionRequests.base secretSampler).verify oracle publicKey
      (ofTyped payload signs).baseOf.1 (ofTyped payload signs).baseOf.2 =
    (Transaction.OracleDisclosure.scheme secretSampler).verify oracle publicKey
      payload.selections payload.values := rfl

theorem ofTyped_mall (payload : Transaction.OracleDisclosure.Payload) (signs : Fin 8 → Bool)
    (secretSampler : ProbComp (Fin 113 → Item)) (oracle : UpstreamTable) (publicKey : Fin 113 → Item)
    (transcript : Requests ConstructionRequests.Entry ConstructionRequests.Value 11) :
    (ofTyped payload signs).baseOf ∈ (ConstructionRequests.base secretSampler).mall oracle publicKey transcript ↔
      (payload.selections, payload.values) ∈
        (Transaction.OracleDisclosure.scheme secretSampler).mall oracle publicKey transcript := Iff.rfl

/-- Every already authenticated raw-trace outcome has a general payload
with the exact original selections, values, and same literal base validity.
All nonderivability/collision/counting branches in that outcome remain in
the source theorem; no curve validity is inferred from this embedding alone. -/
theorem raw_outcome_payload (algorithms : Transaction.OracleSoundness.Algorithms)
    (trace : Transaction.WitnessTrace) (context : Sighash.Context) (references : Fin 113 → ReferenceOpening)
    (first : Nat) (pub : Bytes) (witness : Stack) (signs : Fin 8 → Bool)
    (outcome : Transaction.OracleDisclosure.Outcome algorithms trace context references first pub witness) :
    ∃ payload : Payload, ∃ remaining : List (Fin 113),
      payload.Matches trace witness ∧
      PQSB.tagPoolRunDepth (List.finRange 113) trace.depths =
        some (payload.openingIndices, payload.tagIndices, remaining) ∧
      PQSB.TagAccepts 113 payload.openingIndices payload.tagIndices ∧
      ∀ secretSampler : ProbComp (Fin 113 → Item),
        (ConstructionRequests.base secretSampler).verify
          (liftTable (Transaction.OracleDisclosure.tables algorithms))
          (HashChain.commit (liftTable (Transaction.OracleDisclosure.tables algorithms))
            (Transaction.OracleDisclosure.secrets references))
          payload.baseOf.1 payload.baseOf.2 = true := by
  obtain ⟨original, remaining, corresponds, indexed, accepted, verified, _⟩ := outcome
  exact ⟨ofTyped original signs, remaining, (ofTyped_matches original signs trace witness).mpr corresponds,
    indexed, accepted, verified⟩

section Transport
variable {X V K P N S W G Target A B : Type} {count : Nat}

/-- Change only the final result of a request tree. Every oracle access,
request slot, selected entry, and continuation response is preserved. -/
def mapTree (transform : A → B) : SimTree X V N S count A → SimTree X V N S count B
  | .done result => .done (transform result)
  | .query input next => .query input (fun value => mapTree transform (next value))
  | .request index entry next => .request index entry (fun value => mapTree transform (next value))

theorem mapTree_run (scheme : Scheme X V K P N S count) (oracle : X → V) (key : K)
    (transform : A → B) (tree : SimTree X V N S count A) (transcript : Requests N S count) :
    (mapTree transform tree).run scheme oracle key transcript =
      (tree.run scheme oracle key transcript).map (fun result => (transform result.1, result.2)) := by
  induction tree generalizing transcript with
  | done result => rfl
  | query input next ih => exact ih (oracle input) transcript
  | request index entry next ih =>
    simp only [mapTree, SimTree.run]
    split
    next allowed => exact ih _ _
    next rejected => rfl

theorem mapTree_within (transform : A → B) (tree : SimTree X V N S count A) (queries : Nat)
    (bounded : tree.Within queries) : (mapTree transform tree).Within queries := by
  induction bounded with
  | done result queries => exact .done _ _
  | query input next queries bounded ih => exact .query _ _ _ ih
  | request index entry next queries bounded ih => exact .request _ _ _ _ ih

def outputMap (encode : G → Target) (result : G × W) : Target × W := (encode result.1, result.2)

/-- Only honest outputs are embedded. The target checker can accept forged
payloads outside that image; it is not defined by decoding back to G. -/
def enlarge (construction : Construction X V K P N S count W G) (encode : G → Target)
    (projection : Target → (Fin count → N) × (Fin count → S))
    (preserves : ∀ payload, projection (encode payload) = construction.baseOf payload)
    (checker : P → W → Target → Bool) : Construction X V K P N S count W Target where
  base := construction.base
  search := fun oracle key words => encode <$> construction.search oracle key words
  baseOf := projection
  check := checker
  search_sign := by
    intro oracle key words target returned
    obtain ⟨original, found, same⟩ := Option.map_eq_some_iff.mp returned
    subst target
    rw [preserves]
    exact construction.search_sign oracle key words original found

def liftSimulator (encode : G → Target) (simulator : Simulator X V P N S count G W) :
    Simulator X V P N S count Target W :=
  fun publicKey => mapTree (outputMap encode) <$> simulator publicKey

theorem enlarge_base (construction : Construction X V K P N S count W G) (encode : G → Target)
    (projection : Target → (Fin count → N) × (Fin count → S))
    (preserves : ∀ payload, projection (encode payload) = construction.baseOf payload)
    (checker : P → W → Target → Bool) :
    (enlarge construction encode projection preserves checker).base = construction.base := rfl

theorem enlarge_full (construction : Construction X V K P N S count W G) (encode : G → Target)
    (projection : Target → (Fin count → N) × (Fin count → S))
    (preserves : ∀ payload, projection (encode payload) = construction.baseOf payload)
    (checker : P → W → Target → Bool) (payload : G) :
    (enlarge construction encode projection preserves checker).full (encode payload) = construction.full payload := by
  funext index
  simp only [Construction.full, enlarge, preserves]

theorem enlarge_simOut (construction : Construction X V K P N S count W G) (encode : G → Target)
    (projection : Target → (Fin count → N) × (Fin count → S))
    (preserves : ∀ payload, projection (encode payload) = construction.baseOf payload)
    (checker : P → W → Target → Bool) (oracle : X → V) (key : K)
    (tree : SimTree X V N S count (G × W)) :
    (enlarge construction encode projection preserves checker).simOut oracle key
      (mapTree (outputMap encode) tree) = (construction.simOut oracle key tree).map (outputMap encode) := by
  simp only [Construction.simOut, enlarge, mapTree_run, Option.map_map]
  rfl

theorem enlarge_search_event (construction : Construction X V K P N S count W G) (encode : G → Target)
    (projection : Target → (Fin count → N) × (Fin count → S))
    (preserves : ∀ payload, projection (encode payload) = construction.baseOf payload)
    (checker : P → W → Target → Bool) (oracle : X → V) (key : K)
    (event : Set (Target × W)) (words : W) :
    (∃ payload, (enlarge construction encode projection preserves checker).search oracle key words = some payload ∧
      (payload, words) ∈ event) ↔
    ∃ payload, construction.search oracle key words = some payload ∧ outputMap encode (payload, words) ∈ event := by
  constructor
  · rintro ⟨target, returned, accepted⟩
    obtain ⟨original, found, same⟩ := Option.map_eq_some_iff.mp returned
    subst target
    exact ⟨original, found, accepted⟩
  · rintro ⟨original, found, accepted⟩
    exact ⟨encode original, by simp only [enlarge, found, Functor.map, Option.map_some], accepted⟩

theorem enlarge_search_success (construction : Construction X V K P N S count W G) (encode : G → Target)
    (projection : Target → (Fin count → N) × (Fin count → S))
    (preserves : ∀ payload, projection (encode payload) = construction.baseOf payload)
    (checker : P → W → Target → Bool) (oracle : X → V) (key : K) (words : W) :
    ((enlarge construction encode projection preserves checker).search oracle key words).isSome =
      (construction.search oracle key words).isSome := by
  simp only [enlarge, Functor.map, Option.isSome_map]

private theorem option_map_event (encode : G → Target) (value : Option (G × W))
    (event : Set (Target × W)) :
    (∃ output ∈ value.map (outputMap encode), output ∈ event) ↔
      ∃ output ∈ value, outputMap encode output ∈ event := by
  cases value <;> simp

/-- Full source-output event transport preserves literal Simulatable
requests and domination with exactly the same loss. The target checker is
arbitrary because simulation controls the honest search distribution only.
No forger bound on the enlarged payload space follows from this theorem. -/
theorem enlarge_simulatable [SampleableType W]
    (construction : Construction X V K P N S count W G) (encode : G → Target)
    (projection : Target → (Fin count → N) × (Fin count → S))
    (preserves : ∀ payload, projection (encode payload) = construction.baseOf payload)
    (checker : P → W → Target → Bool) (simulator : Simulator X V P N S count G W)
    (factor : ENNReal) (simulated : construction.Simulatable simulator factor) :
    (enlarge construction encode projection preserves checker).Simulatable
      (liftSimulator encode simulator) factor := by
  constructor
  · intro oracle key tree member
    simp only [liftSimulator, support_map, Set.mem_image] at member
    obtain ⟨originalTree, present, rfl⟩ := member
    obtain ⟨payload, words, ran⟩ := simulated.requests oracle key originalTree present
    refine ⟨encode payload, words, ?_⟩
    change (mapTree (outputMap encode) originalTree).run construction.base oracle key Requests.empty = _
    rw [mapTree_run, ran, Option.map_some,
      enlarge_full construction encode projection preserves checker payload]
    rfl
  · intro oracle key event
    have original := simulated.dominates oracle key {result | outputMap encode result ∈ event}
    simpa only [enlarge_search_event, enlarge_search_success, liftSimulator, prEvent_map,
      enlarge_simOut, option_map_event, Set.mem_ofPred_eq, enlarge_base] using original

theorem liftSimulator_within (encode : G → Target) (simulator : Simulator X V P N S count G W)
    (publicKey : P) (queries : Nat)
    (bounded : ∀ tree ∈ support (simulator publicKey), tree.Within queries)
    (tree : SimTree X V N S count (Target × W))
    (present : tree ∈ support (liftSimulator encode simulator publicKey)) : tree.Within queries := by
  simp only [liftSimulator, support_map, Set.mem_image] at present
  obtain ⟨original, member, rfl⟩ := present
  exact mapTree_within (outputMap encode) original queries (bounded original member)

end Transport

/-- Concrete enlargement from the honest source payload to all independently
chosen ordered tags and values. The larger checker is a genuine parameter. -/
def construction
    (honest : Construction UpstreamInput Item ConstructionRequests.Key (Fin 113 → Item)
      ConstructionRequests.Entry ConstructionRequests.Value 11 SigningWordFibers.WordBlock ConstructionRequests.Payload)
    (sameProjection : honest.baseOf = ConstructionRequests.Payload.baseOf)
    (checker : (Fin 113 → Item) → SigningWordFibers.WordBlock → Payload → Bool) :
    Construction UpstreamInput Item ConstructionRequests.Key (Fin 113 → Item)
      ConstructionRequests.Entry ConstructionRequests.Value 11 SigningWordFibers.WordBlock Payload :=
  enlarge honest embed Payload.baseOf (fun payload => by rw [sameProjection]; exact embed_baseOf payload) checker

theorem construction_simulatable
    (honest : Construction UpstreamInput Item ConstructionRequests.Key (Fin 113 → Item)
      ConstructionRequests.Entry ConstructionRequests.Value 11 SigningWordFibers.WordBlock ConstructionRequests.Payload)
    (sameProjection : honest.baseOf = ConstructionRequests.Payload.baseOf)
    (checker : (Fin 113 → Item) → SigningWordFibers.WordBlock → Payload → Bool)
    (simulator : Simulator UpstreamInput Item (Fin 113 → Item) ConstructionRequests.Entry
      ConstructionRequests.Value 11 ConstructionRequests.Payload SigningWordFibers.WordBlock)
    (factor : ENNReal) (simulated : honest.Simulatable simulator factor) :
    (construction honest sameProjection checker).Simulatable (liftSimulator embed simulator) factor :=
  enlarge_simulatable honest embed Payload.baseOf _ checker simulator factor simulated

end PQSBImprove.Security.GeneralPayload
