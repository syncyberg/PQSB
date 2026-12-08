/- Bridge the exact parsed gate checks to the upstream relaxed counting predicate. -/
module
public import PQSBImprove.Segwit.OpeningProvenance
public import PQSBImprove.Segwit.TagProvenance
public import PQSBImprove.Curve.Counting

@[expose] public section
namespace PQSBImprove.Segwit
open Selection Encoding ECDSA

attribute [local irreducible] PQSB.pairsD

def messageTable (environment : Environment Curve.Point) (context : Bytes) : Fin 256 → ZMod scalarOrder :=
  fun hashType => environment.message context (UInt8.ofNat hashType.val)

/-- Upstream's alternative-hash-type table exactly recovers the parsed byte's
message. No SIGHASH_ALL restriction is imposed on the short signature. -/
theorem messageTable_dig (environment : Environment Curve.Point) (context : Bytes) (hashType : UInt8) :
    PQSB.dig (messageTable environment context) ⟨hashType.toNat, hashType.toNat_lt⟩
      (environment.message context 1) = environment.message context hashType := by
  unfold PQSB.dig
  split
  next one =>
    have same : hashType = 1 := by
      apply UInt8.toNat_inj.mp
      exact congrArg Fin.val one
    rw [same]
  next => simp only [messageTable, UInt8.ofNat_toNat]

theorem ReferenceOpening.r_cast (reference : ReferenceOpening) :
    (reference.signature.r : ZMod scalarOrder) = Curve.curveData.r := by
  rw [reference.fixedR, ← Curve.curveData_r_val, ZMod.natCast_zmod_val]

/-- The opening reference fixes its original DER bytes, r and hash type. The
short signature keeps its original bounded integers and arbitrary hash byte. -/
theorem ecvGate_relaxed
    (hash : Bool → Bytes → Fin 20 → UInt8) (hash256 : Sighash.Hash256) (transaction : Sighash.Context)
    {before after : Bytes} {limit : Nat} {frame : Frame} (reference : ReferenceOpening)
    (sameOpening : frame.opening = reference.bytes)
    (checks : ECVGate (Curve.environment hash hash256 transaction) before after limit frame) :
    PQSB.RelaxedAccepts Curve.curveData limit (reference.signature.s : ZMod scalarOrder)
      (messageTable (Curve.environment hash hash256 transaction) after)
      (messageTable (Curve.environment hash hash256 transaction) before)
      ((Curve.environment hash hash256 transaction).message after 1)
      ((Curve.environment hash hash256 transaction).message before 1) := by
  obtain ⟨opening, short, a, b, pointA, pointB, openingParsed, _, _, _, _, shortRange,
    _, _, first, second, third, fourth, size, _⟩ := checks
  have openingEq := ReferenceOpening.parsed_eq sameOpening openingParsed
  subst opening
  refine ⟨pointA, pointB, short.r, short.s, ⟨short.hashType.toNat, short.hashType.toNat_lt⟩,
    shortRange.1, shortRange.2.1, shortRange.2.2.1, shortRange.2.2.2, size.le, ?_, ?_, ?_, ?_⟩
  · rw [reference.sighashAll, reference.r_cast] at first
    exact first
  · rw [reference.sighashAll, reference.r_cast] at third
    exact third
  · rw [messageTable_dig]
    exact second
  · rw [messageTable_dig]
    exact fourth

def ReferencedGate (environment : Environment Curve.Point)
    (references : Fin 113 → ReferenceOpening) (before after : Bytes) (limit : Nat) (frame : Frame) : Prop :=
  ∃ j : Fin 113, frame.opening = (references j).bytes ∧
    PQSB.RelaxedAccepts Curve.curveData limit ((references j).signature.s : ZMod scalarOrder)
      (messageTable environment after) (messageTable environment before)
      (environment.message after 1) (environment.message before 1)

/-- The upstream counting predicate at every actual separator context, retaining
the same original gate frames and their committed reference-opening indices. -/
inductive RelaxedGates (environment : Environment Curve.Point)
    (references : Fin 113 → ReferenceOpening) (tail : Bytes) : List Nat → Bytes → List Frame → Prop
  | nil (before : Bytes) : RelaxedGates environment references tail [] before []
  | cons {limit : Nat} {limits : List Nat} {before : Bytes} {frame : Frame} {frames : List Frame}
      (head : ReferencedGate environment references before (afterContext limits tail) limit frame)
      (rest : RelaxedGates environment references tail limits (afterContext limits tail) frames) :
      RelaxedGates environment references tail (limit :: limits) before (frame :: frames)

theorem OpeningReferences.forall_mem {references : Fin 113 → ReferenceOpening} {frames : List Frame}
    (bound : OpeningReferences references frames) (count : frames.length = 8) :
    ∀ frame ∈ frames, ∃ j : Fin 113, frame.opening = (references j).bytes := by
  intro frame member
  obtain ⟨index, atFrame⟩ := List.mem_iff_getElem?.mp member
  have indexBound := (List.getElem?_eq_some_iff.mp atFrame).1
  let i : Fin 8 := ⟨index, by omega⟩
  obtain ⟨j, actual, atActual, same⟩ := bound i
  have frameEq : actual = frame := Option.some.inj (atActual.symm.trans atFrame)
  exact ⟨j, frameEq ▸ same⟩

theorem ecvGates_relaxed
    (hash : Bool → Bytes → Fin 20 → UInt8) (hash256 : Sighash.Hash256) (transaction : Sighash.Context)
    (references : Fin 113 → ReferenceOpening) {tail before : Bytes} {limits : List Nat} {frames : List Frame}
    (checks : ECVGates (Curve.environment hash hash256 transaction) tail limits before frames)
    (origins : ∀ frame ∈ frames, ∃ j : Fin 113, frame.opening = (references j).bytes) :
    RelaxedGates (Curve.environment hash hash256 transaction) references tail limits before frames := by
  induction checks with
  | nil => exact .nil _
  | cons head rest ih =>
    obtain ⟨j, same⟩ := origins _ (List.mem_cons_self ..)
    exact .cons ⟨j, same, ecvGate_relaxed hash hash256 transaction (references j) same head⟩
      (ih fun frame member => origins frame (List.mem_cons_of_mem _ member))

/-- The same depth transcript either exposes a concrete opening collision or
supplies all eight upstream relaxed predicates with exact transaction messages. -/
theorem ecvGates_relaxed_or_collision
    (hash : Bool → Bytes → Fin 20 → UInt8) (hash256 : Sighash.Hash256) (transaction : Sighash.Context)
    (references : Fin 113 → ReferenceOpening)
    {tail before : Bytes} {limits : List Nat} {frames : List Frame} {witness rest : Stack}
    {w : Fin 8 → Nat} {es : Fin 8 → Bytes} {ts : Fin 3 → Bytes}
    (count : frames.length = 8)
    (checks : ECVGates (Curve.environment hash hash256 transaction) tail limits before frames)
    (run : PQSB.tagPoolRunDepth (Bytecode.poolBytes (referencePool hash references)) w = some (es, ts, rest))
    (bound : OpeningsBound (fun mode bytes => List.ofFn (hash mode bytes)) witness frames es) :
    RelaxedGates (Curve.environment hash hash256 transaction) references tail limits before frames ∨
      OpeningCollision hash references frames := by
  rcases openings_reference_or_collision hash references run bound with origins | collision
  · exact Or.inl (ecvGates_relaxed hash hash256 transaction references checks (origins.forall_mem count))
  · exact Or.inr collision

/-- The context before a numbered gate; index eight is the final gate suffix. -/
def gateContextAt (lengths : List Nat) (before tail : Bytes) (index : Nat) : Bytes :=
  if index = 0 then before else afterContext (lengths.drop index) tail

theorem ECVGates.at {environment : Environment Curve.Point} {tail before : Bytes}
    {lengths : List Nat} {frames : List Frame}
    (checks : ECVGates environment tail lengths before frames)
    {index : Nat} {frame : Frame} (present : frames[index]? = some frame) :
    ∃ limit, lengths[index]? = some limit ∧
      ECVGate environment (gateContextAt lengths before tail index)
        (gateContextAt lengths before tail (index + 1)) limit frame := by
  induction checks generalizing index with
  | nil => simp at present
  | cons head rest ih =>
    cases index with
    | zero =>
      have same := Option.some.inj present
      subst frame
      exact ⟨_, rfl, by simpa [gateContextAt] using head⟩
    | succ index =>
      obtain ⟨limit, atLimit, gate⟩ := ih (by simpa using present)
      refine ⟨limit, by simpa using atLimit, ?_⟩
      cases index <;> simpa [gateContextAt] using gate

def gateLimit (first : Nat) (index : Fin 8) : Nat := if index.val = 0 then first else 59

theorem gateLimit_at (first : Nat) (index : Fin 8) :
    (limits first)[index.val]? = some (gateLimit first index) := by
  fin_cases index <;> rfl

theorem gateLimit_le {first : Nat} (supported : first ∈ [55, 56, 57, 58]) (index : Fin 8) :
    gateLimit first index ≤ 59 := by
  simp only [gateLimit]
  split
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at supported
    omega
  · omega

/-- All eight relaxed predicates use the exact distinct opening indices from
the pool run, rather than unrelated choices of equal commitment values. -/
theorem indexed_ecvGates_relaxed
    (hash : Bool → Bytes → Fin 20 → UInt8) (hash256 : Sighash.Hash256) (transaction : Sighash.Context)
    (references : Fin 113 → ReferenceOpening) {tail before : Bytes} {first : Nat} {frames : List Frame}
    (openingIndices : Fin 8 → Fin 113)
    (checks : ECVGates (Curve.environment hash hash256 transaction) tail (limits first) before frames)
    (origins : OpeningReferencesAt references frames openingIndices) :
    ∀ i : Fin 8,
      PQSB.RelaxedAccepts Curve.curveData (gateLimit first i)
        ((references (openingIndices i)).signature.s : ZMod scalarOrder)
        (messageTable (Curve.environment hash hash256 transaction)
          (gateContextAt (limits first) before tail (i.val + 1)))
        (messageTable (Curve.environment hash hash256 transaction)
          (gateContextAt (limits first) before tail i.val))
        ((Curve.environment hash hash256 transaction).message
          (gateContextAt (limits first) before tail (i.val + 1)) 1)
        ((Curve.environment hash hash256 transaction).message
          (gateContextAt (limits first) before tail i.val) 1) := by
  intro i
  obtain ⟨frame, atFrame, same⟩ := origins i
  obtain ⟨limit, atLimit, gate⟩ := checks.at atFrame
  have limitEq : limit = gateLimit first i := Option.some.inj (atLimit.symm.trans (gateLimit_at first i))
  subst limit
  exact ecvGate_relaxed hash hash256 transaction (references (openingIndices i)) same gate

def canonicalGateMessages (environment : Environment Curve.Point) (first : Nat)
    (before tail : Bytes) : Fin 9 → ZMod scalarOrder :=
  fun i => environment.message (gateContextAt (limits first) before tail i.val) 1

def otherGateMessagesAfter (environment : Environment Curve.Point) (first : Nat)
    (before tail : Bytes) : Fin 8 → Fin 256 → ZMod scalarOrder :=
  fun i => messageTable environment (gateContextAt (limits first) before tail (i.val + 1))

def otherGateMessagesBefore (environment : Environment Curve.Point) (first : Nat)
    (before tail : Bytes) : Fin 8 → Fin 256 → ZMod scalarOrder :=
  fun i => messageTable environment (gateContextAt (limits first) before tail i.val)

/-- The actual digest tuple satisfies precisely the predicate counted by the
upstream tagged theorem for these selected disclosure sets. A probability bound
still needs fixed-disclosure and hash-query/security-game arguments. -/
theorem indexed_tagged_predicate
    (hash : Bool → Bytes → Fin 20 → UInt8) (hash256 : Sighash.Hash256) (transaction : Sighash.Context)
    (references : Fin 113 → ReferenceOpening) {tail before : Bytes} {first : Nat} {frames : List Frame}
    (openingIndices : Fin 8 → Fin 113) (tagIndices : Fin 3 → Fin 113)
    (accepted : PQSB.TagAccepts 113 openingIndices tagIndices)
    (checks : ECVGates (Curve.environment hash hash256 transaction) tail (limits first) before frames)
    (origins : OpeningReferencesAt references frames openingIndices) :
    let environment := Curve.environment hash hash256 transaction
    let digests := canonicalGateMessages environment first before tail
    ∃ positions : Fin 8 → Fin 113, ∃ tagPositions : Fin 3 → Fin 113,
      PQSB.IsTagArrangement 113 (Finset.univ.image openingIndices) (Finset.univ.image tagIndices)
        positions tagPositions ∧
      ∀ i, PQSB.RelaxedAccepts Curve.curveData (gateLimit first i)
        ((references (positions i)).signature.s : ZMod scalarOrder)
        (otherGateMessagesAfter environment first before tail i)
        (otherGateMessagesBefore environment first before tail i)
        (digests i.succ) (digests i.castSucc) := by
  refine ⟨openingIndices, tagIndices, arrangement_of_indexed_selection accepted, ?_⟩
  exact indexed_ecvGates_relaxed hash hash256 transaction references openingIndices checks origins

end PQSBImprove.Segwit
