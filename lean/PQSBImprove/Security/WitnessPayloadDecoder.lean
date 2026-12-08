/- Decode a base payload from public commitments and actual witness slots.
The unique-pool guard identifies indices without secret reference openings. -/
import PQSBImprove.Security.OraclePrimitives

namespace PQSBImprove.Security.WitnessPayloadDecoder
open OracleComp OracleSpec Selection Segwit Transaction OracleSoundness
open TypedHashChain Introspection.Malleable

def locate (pool : Bytecode.CommitmentPool) (value : Terminal) : Fin 113 :=
  ((List.finRange 113).find? (fun index => decide (pool index = value))).getD 0

theorem locate_at (pool : Bytecode.CommitmentPool) (unique : Function.Injective pool) (index : Fin 113) :
    locate pool (pool index) = index := by
  unfold locate
  cases found : (List.finRange 113).find? (fun other => decide (pool other = pool index)) with
  | none =>
    have impossible := List.find?_eq_none.mp found index (by simp)
    simp only [decide_true, not_true_eq_false] at impossible
  | some other =>
    have foundValue := List.find?_some (p := fun other => decide (pool other = pool index)) found
    have same : pool other = pool index := of_decide_eq_true foundValue
    rw [unique same]
    rfl

def item (input : Bytes) : Item :=
  if fits : input.length ≤ 520 then ofBytes input fits else emptyItem

theorem item_bytes (input : Bytes) (fits : input.length ≤ 520) : bytes (item input) = input := by
  simp only [item, fits, dite_true, bytes_ofBytes]

def slot (witness : Stack) (position : Nat) : Item := item ((witness[position]?).getD [])

theorem slot_bytes (witness : Stack) (position : Nat) (value : Bytes)
    (present : witness[position]? = some value) (fits : value.length ≤ 520) :
    bytes (slot witness position) = value := by
  simp only [slot, present, Option.getD_some, item_bytes value fits]

def opening (witness : Stack) (index : Fin 8) : Item := slot witness (5 * index.val + 2)
def tag (witness : Stack) (index : Fin 3) : Item := slot witness (42 - index.val)

def assemble (pool : Bytecode.CommitmentPool) (witness : Stack)
    (openingHashes : Fin 8 → Terminal) (tagHashes : Fin 3 → Terminal) : OracleDisclosure.Payload where
  openingIndices := fun index => locate pool (openingHashes index)
  tagIndices := fun index => locate pool (tagHashes index)
  openingItems := opening witness
  tagItems := tag witness

def decode (algorithms : Algorithms) (pool : Bytecode.CommitmentPool) (witness : Stack) :
    OracleDisclosure.Payload :=
  assemble pool witness
    (fun index => algorithms.scriptHash true (bytes (opening witness index)))
    (fun index => algorithms.scriptHash false (bytes (tag witness index)))

def Bounded (witness : Stack) : Prop :=
  ∀ (position : Nat) (value : Bytes), witness[position]? = some value → value.length ≤ 520

theorem bounded_of_items (witness : Stack) (bounded : ∀ value ∈ witness, value.length ≤ 520) :
    Bounded witness := by
  intro position value present
  exact bounded value (List.mem_of_getElem? present)

theorem decoded_spec (algorithms : Algorithms) (pool : Bytecode.CommitmentPool)
    (unique : Function.Injective pool) (context : Sighash.Context) (first : Nat) (pub : Bytes)
    (witness : Stack) (bounded : Bounded witness) (trace : WitnessTrace)
    (valid : trace.Valid (algorithms.environment context) pool first pub witness) :
    let payload := decode algorithms pool witness
    payload.Matches trace witness ∧
      PQSB.TagAccepts 113 payload.openingIndices payload.tagIndices ∧
      (∀ index, algorithms.scriptHash true (bytes (payload.openingItems index)) = pool (payload.openingIndices index)) ∧
      (∀ index, algorithms.scriptHash false (bytes (payload.tagItems index)) = pool (payload.tagIndices index)) := by
  obtain ⟨_, _, _, _, _, _, _, selected, _, openings, tags⟩ := valid
  obtain ⟨openingIndices, tagIndices, _, _, accepted, _, _, _, openingValues, tagValues, _⟩ :=
    indexed_tag_selection pool selected
  have openingChecks (index : Fin 8) :
      algorithms.scriptHash true (bytes (opening witness index)) = pool (openingIndices index) := by
    obtain ⟨frame, _, atSlot, checked⟩ := openings index
    rw [opening, slot_bytes witness _ _ atSlot (bounded _ _ atSlot)]
    exact List.ofFn_inj.mp (checked.trans (openingValues index))
  have tagChecks (index : Fin 3) :
      algorithms.scriptHash false (bytes (tag witness index)) = pool (tagIndices index) := by
    obtain ⟨value, atSlot, checked⟩ := tags index
    rw [tag, slot_bytes witness _ _ atSlot (bounded _ _ atSlot)]
    exact List.ofFn_inj.mp (checked.trans (tagValues index))
  have decodedOpenings : (decode algorithms pool witness).openingIndices = openingIndices := by
    funext index
    exact (congrArg (locate pool) (openingChecks index)).trans (locate_at pool unique _)
  have decodedTags : (decode algorithms pool witness).tagIndices = tagIndices := by
    funext index
    exact (congrArg (locate pool) (tagChecks index)).trans (locate_at pool unique _)
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro index
    obtain ⟨frame, atFrame, atSlot, _⟩ := openings index
    exact ⟨frame, atFrame, slot_bytes witness _ _ atSlot (bounded _ _ atSlot)⟩
  · intro index
    obtain ⟨value, atSlot, _⟩ := tags index
    change witness[42 - index.val]? = some (bytes (slot witness (42 - index.val)))
    rw [slot_bytes witness _ _ atSlot (bounded _ _ atSlot)]
    exact atSlot
  · rw [decodedOpenings, decodedTags]
    exact accepted
  · intro index
    rw [decodedOpenings]
    exact openingChecks index
  · intro index
    rw [decodedTags]
    exact tagChecks index

/-- Actual witness bytes suffice under the explicit unique-pool guard. -/
theorem verified (algorithms : Algorithms) (pool : Bytecode.CommitmentPool)
    (unique : Function.Injective pool) (context : Sighash.Context) (first : Nat) (pub : Bytes)
    (witness : Stack) (bounded : Bounded witness) (trace : WitnessTrace)
    (valid : trace.Valid (algorithms.environment context) pool first pub witness)
    (secrets : ProbComp (Fin 113 → Item)) :
    let payload := decode algorithms pool witness
    (OracleDisclosure.scheme secrets).verify (liftTable (OracleDisclosure.tables algorithms))
      (fun index => embedTerminal (pool index)) payload.selections payload.values = true := by
  obtain ⟨_, arranged, openingChecks, tagChecks⟩ := decoded_spec algorithms pool unique context first pub witness bounded trace valid
  rw [OracleDisclosure.scheme, HashChain.verify_iff]
  refine ⟨?_, (OracleDisclosure.forall_components (decode algorithms pool witness)
    (fun entry value => HashChain.checkOpening (liftTable (OracleDisclosure.tables algorithms))
      (fun index => embedTerminal (pool index)) entry value = true)).mpr ⟨?_, ?_⟩⟩
  · simpa [ChainAdapter.admissible, OracleDisclosure.Payload.selections] using arranged
  · intro index
    rw [checkOpening_root, decide_eq_true_eq]
    exact openingChecks index
  · intro index
    rw [checkOpening_tag, decide_eq_true_eq]
    exact tagChecks index

/-- Matching one actual witness fixes every payload value. Commitment indices
need not agree: derivability depends on the values and their chain depths. -/
theorem matched_items (left right : OracleDisclosure.Payload)
    (trace : WitnessTrace) (witness : Stack)
    (leftMatches : left.Matches trace witness) (rightMatches : right.Matches trace witness) :
    left.openingItems = right.openingItems ∧ left.tagItems = right.tagItems := by
  constructor
  · funext index
    obtain ⟨leftFrame, leftAt, leftBytes⟩ := leftMatches.1 index
    obtain ⟨rightFrame, rightAt, rightBytes⟩ := rightMatches.1 index
    have same : leftFrame = rightFrame := Option.some.inj (leftAt.symm.trans rightAt)
    apply bytes_injective 520
    exact leftBytes.trans (same ▸ rightBytes.symm)
  · funext index
    apply bytes_injective 520
    exact Option.some.inj ((leftMatches.2 index).symm.trans (rightMatches.2 index))

theorem matched_values (left right : OracleDisclosure.Payload)
    (trace : WitnessTrace) (witness : Stack)
    (leftMatches : left.Matches trace witness) (rightMatches : right.Matches trace witness) :
    left.values = right.values := by
  obtain ⟨openings, tags⟩ := matched_items left right trace witness leftMatches rightMatches
  funext position
  refine Fin.addCases (m := 8) (n := 3) (fun index => ?_) (fun index => ?_) position <;>
    simp [OracleDisclosure.Payload.values, openings, tags]

theorem selection_depths (left right : OracleDisclosure.Payload) (position : Fin 11) :
    (left.selections position).2 = (right.selections position).2 := by
  refine Fin.addCases (m := 8) (n := 3) (fun index => ?_) (fun index => ?_) position <;>
    simp [OracleDisclosure.Payload.selections]

theorem matched_derivable (left right : OracleDisclosure.Payload)
    (trace : WitnessTrace) (witness : Stack)
    (leftMatches : left.Matches trace witness) (rightMatches : right.Matches trace witness)
    (algorithms : Algorithms) {count : Nat}
    (transcript : Requests (HashChain.Sel 113 1) (HashChain.Val Item Item) count) :
    left.Derivable algorithms transcript ↔ right.Derivable algorithms transcript := by
  unfold OracleDisclosure.Payload.Derivable
  apply forall_congr'
  intro position
  rw [selection_depths left right position,
    matched_values left right trace witness leftMatches rightMatches]

/-- A proof witness can establish the branch without becoming an input to
the public decoder or its oracle-query implementation. -/
theorem decoded_nonderivable (algorithms : Algorithms) (pool : Bytecode.CommitmentPool)
    (unique : Function.Injective pool) (context : Sighash.Context) (first : Nat) (pub : Bytes)
    (witness : Stack) (bounded : Bounded witness) (trace : WitnessTrace)
    (valid : trace.Valid (algorithms.environment context) pool first pub witness)
    {count : Nat} (transcript : Requests (HashChain.Sel 113 1) (HashChain.Val Item Item) count)
    (existsPayload : ∃ payload : OracleDisclosure.Payload,
      payload.Matches trace witness ∧ ¬ payload.Derivable algorithms transcript) :
    ¬ (decode algorithms pool witness).Derivable algorithms transcript := by
  obtain ⟨payload, payloadMatches, notDerived⟩ := existsPayload
  have decodedMatches := (decoded_spec algorithms pool unique context first pub witness bounded trace valid).1
  exact fun derived => notDerived ((matched_derivable _ _ trace witness decodedMatches payloadMatches algorithms transcript).mp derived)

section Charged
open ByteOracleDomains
variable {bound : Nat}

def hashItem (mode : Bool) (value : Item) : OracleComp (SharedBaseQueries.RawSpec bound) Terminal :=
  (fun result => result.getD (fun _ => 0)) <$> OraclePrimitives.scriptHash mode (bytes value)

theorem hashItem_eval (enough : 520 ≤ bound) (tables : FullTables bound) (mode : Bool) (value : Item) :
    evalWithAnswerFn (QueryImpl.ofFn (liftFull tables)) (hashItem mode value) =
      (OraclePrimitives.algorithms tables).scriptHash mode (bytes value) := by
  simp only [hashItem, evalWithAnswerFn_map,
    OraclePrimitives.scriptHash_eval (by omega) tables mode (bytes value) ((bytes_bound value).trans enough),
    Option.getD_some]

theorem hashItem_root_bound (value : Item) :
    IsTotalQueryBound (hashItem (bound := bound) true value) 2 :=
  (isQueryBound_map_iff _ _ _ _ _).mpr (OraclePrimitives.scriptHash_budget true (bytes value))

theorem hashItem_tag_bound (value : Item) :
    IsTotalQueryBound (hashItem (bound := bound) false value) 1 :=
  (isQueryBound_map_iff _ _ _ _ _).mpr (OraclePrimitives.ripe_budget (bytes value))

/-- Public pool/witness data construct eight HASH160 and three RIPEMD160
evaluations. No hidden trace or reference-opening equality is an input. -/
def program (pool : Bytecode.CommitmentPool) (witness : Stack) :
    OracleComp (SharedBaseQueries.RawSpec bound) OracleDisclosure.Payload := do
  let openings ← Fin.mOfFn 8 (fun index => hashItem true (opening witness index))
  let tags ← Fin.mOfFn 3 (fun index => hashItem false (tag witness index))
  pure (assemble pool witness openings tags)

theorem program_eval (enough : 520 ≤ bound) (tables : FullTables bound)
    (pool : Bytecode.CommitmentPool) (witness : Stack) :
    evalWithAnswerFn (QueryImpl.ofFn (liftFull tables)) (program pool witness) =
      decode (OraclePrimitives.algorithms tables) pool witness := by
  simp only [program, evalWithAnswerFn_bind, evalWithAnswerFn_fin_mOfFn,
    hashItem_eval enough tables, evalWithAnswerFn_pure]
  rfl

theorem program_bound (pool : Bytecode.CommitmentPool) (witness : Stack) :
    IsTotalQueryBound (program (bound := bound) pool witness) 19 := by
  apply isTotalQueryBound_bind
    (isTotalQueryBound_fin_mOfFn _ (fun index => hashItem_root_bound (opening witness index))) (n₂ := 3)
  intro openings
  apply isTotalQueryBound_bind
    (isTotalQueryBound_fin_mOfFn _ (fun index => hashItem_tag_bound (tag witness index))) (n₂ := 0)
  intro tags
  trivial

end Charged
end PQSBImprove.Security.WitnessPayloadDecoder
