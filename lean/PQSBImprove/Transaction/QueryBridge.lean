/- Place the concrete accepted-spend digests in the exact fixed-query event.
This is deterministic membership, not a uniformity claim for concrete hashes. -/
module
public import PQSBImprove.Transaction.KnowledgeSoundness
public import PQSBImprove.Security.FixedQueries

@[expose] public section
namespace PQSBImprove.Transaction
open Selection Segwit Encoding ECDSA Finset
open Curve.DigestSampling Security.FixedQueries

/-- The actual SHA256d results as 256-bit words, before reduction modulo n. -/
def actualQueryTable (context : Sighash.Context) (pool : Bytecode.CommitmentPool)
    (first : Nat) (pub : Bytes) : Table :=
  fun query =>
    ⟨(concreteEnvironment context).messageNat
        (Sighash.actualGateContext pool first pub query.1) query.2,
      (concreteEnvironment context).messageNat_lt _ _⟩

theorem actualQueryTable_bytes (context : Sighash.Context) (pool : Bytecode.CommitmentPool)
    (first : Nat) (pub : Bytes) (query : Query) :
    (actualQueryTable context pool first pub query).val =
      unsigned (List.ofFn (Hash.hash256 (queryBytes Hash.hash256 context pool first pub query))) := rfl

theorem actualQueryTable_reduce (context : Sighash.Context) (pool : Bytecode.CommitmentPool)
    (first : Nat) (pub : Bytes) (query : Query) :
    reduce (actualQueryTable context pool first pub query) =
      (concreteEnvironment context).message (Sighash.actualGateContext pool first pub query.1) query.2 := rfl

theorem actualQueryTable_canonical (context : Sighash.Context) (pool : Bytecode.CommitmentPool)
    (first : Nat) (pub : Bytes) :
    reduceVector (allAnswers (actualQueryTable context pool first pub)) =
      canonicalGateMessages (concreteEnvironment context) first
        (fullBytes pool first pub) (encode (finalCode pub)) := rfl

/-- The ALL slot of the alternative table is unused by the relaxed predicate. -/
theorem dig_congr_nonAll (left right : Fin 256 → ZMod scalarOrder)
    (same : ∀ hashType, hashType ≠ 1 → left hashType = right hashType)
    (hashType : Fin 256) (canonical : ZMod scalarOrder) :
    PQSB.dig left hashType canonical = PQSB.dig right hashType canonical := by
  unfold PQSB.dig
  split
  · rfl
  next different => exact same hashType different

theorem relaxed_congr_nonAll (limit : Nat) (opening : ZMod scalarOrder)
    (leftAfter leftBefore rightAfter rightBefore : Fin 256 → ZMod scalarOrder)
    (afterSame : ∀ hashType, hashType ≠ 1 → leftAfter hashType = rightAfter hashType)
    (beforeSame : ∀ hashType, hashType ≠ 1 → leftBefore hashType = rightBefore hashType)
    (after before : ZMod scalarOrder) :
    PQSB.RelaxedAccepts Curve.curveData limit opening leftAfter leftBefore after before ↔
      PQSB.RelaxedAccepts Curve.curveData limit opening rightAfter rightBefore after before := by
  simp only [PQSB.RelaxedAccepts,
    dig_congr_nonAll leftAfter rightAfter afterSame,
    dig_congr_nonAll leftBefore rightBefore beforeSame]

theorem taggedDigestSet_congr_nonAll (limits : Fin 8 → Nat)
    (openingS : Fin 113 → ZMod scalarOrder)
    (leftAfter leftBefore rightAfter rightBefore : Fin 8 → Fin 256 → ZMod scalarOrder)
    (afterSame : ∀ i hashType, hashType ≠ 1 → leftAfter i hashType = rightAfter i hashType)
    (beforeSame : ∀ i hashType, hashType ≠ 1 → leftBefore i hashType = rightBefore i hashType)
    (openings tags : Finset (Fin 113)) :
    Curve.TaggedDigestSet limits openingS leftAfter leftBefore openings tags =
      Curve.TaggedDigestSet limits openingS rightAfter rightBefore openings tags := by
  classical
  ext digests
  simp only [Curve.TaggedDigestSet, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨indices, tagIndices, arrangement, accepts⟩
    exact ⟨indices, tagIndices, arrangement, fun i =>
      (relaxed_congr_nonAll _ _ _ _ _ _ (afterSame i) (beforeSame i) _ _).mp (accepts i)⟩
  · rintro ⟨indices, tagIndices, arrangement, accepts⟩
    exact ⟨indices, tagIndices, arrangement, fun i =>
      (relaxed_congr_nonAll _ _ _ _ _ _ (afterSame i) (beforeSame i) _ _).mpr (accepts i)⟩

theorem actualQueryTable_alternative (context : Sighash.Context) (pool : Bytecode.CommitmentPool)
    (first : Nat) (pub : Bytes) (index : Fin 9) (hashType : Fin 256) (notAll : hashType ≠ 1) :
    alternativeScalars (alternativeAnswers (actualQueryTable context pool first pub)) index hashType =
      (concreteEnvironment context).message (Sighash.actualGateContext pool first pub index)
        (UInt8.ofNat hashType.val) := by
  have byteNotAll := (hashType_eq_one hashType).not.mpr notAll
  simp only [alternativeScalars, byteNotAll, ↓reduceDIte, alternativeAnswers]
  rfl

/-- This event is sampled only in the separate ideal fixed-query experiment.
The concrete transaction's table will be proved to belong to it. -/
noncomputable def queryEvents (references : Fin 113 → ReferenceOpening) (first : Nat)
    (openings tags : Finset (Fin 113)) (alternative : AlternativeWords) :
    Finset (Fin 9 → ZMod scalarOrder) :=
  Curve.PriorDigestSet (gateLimit first) (fun j => (references j).signature.s)
    (alternativeAfter alternative) (alternativeBefore alternative) openings tags

theorem priorCandidates_eq_queryEvents (context : Sighash.Context)
    (references : Fin 113 → ReferenceOpening) (first : Nat) (pub : Bytes)
    (openings tags : Finset (Fin 113)) :
    priorCandidates context references first pub openings tags =
      queryEvents references first openings tags (alternativeAnswers
        (actualQueryTable context (referencePool Hash.scriptHash references) first pub)) := by
  classical
  unfold priorCandidates queryEvents Curve.PriorDigestSet
  apply Finset.biUnion_congr rfl
  intro selected _
  apply taggedDigestSet_congr_nonAll
  · intro i hashType notAll
    exact (actualQueryTable_alternative context _ first pub i.succ hashType notAll).symm
  · intro i hashType notAll
    exact (actualQueryTable_alternative context _ first pub i.castSucc hashType notAll).symm

/-- Exact deterministic identification of the concrete prior-count event with
the event whose ideal-table probability was bounded. No random oracle is assumed. -/
theorem concrete_query_membership (context : Sighash.Context)
    (references : Fin 113 → ReferenceOpening) (first : Nat) (pub : Bytes)
    (openings tags : Finset (Fin 113)) :
    actualQueryTable context (referencePool Hash.scriptHash references) first pub ∈
      successes (queryEvents references first openings tags) ↔
    canonicalGateMessages (concreteEnvironment context) first
        (fullBytes (referencePool Hash.scriptHash references) first pub) (encode (finalCode pub)) ∈
      priorCandidates context references first pub openings tags := by
  classical
  simp only [successes, mem_filter, mem_univ, true_and, actualQueryTable_canonical,
    priorCandidates_eq_queryEvents]

theorem queryEvents_probability_le (references : Fin 113 → ReferenceOpening) {first : Nat}
    (supported : first ∈ [55, 56, 57, 58]) (openings tags : Finset (Fin 113)) :
    tableProbability (queryEvents references first openings tags) ≤
      (priorCount first openings tags : ℚ) / (scalarOrder : ℚ) ^ 9 + Curve.WordCounting.reductionBias :=
  Security.FixedQueries.prior_tableProbability_le (gateLimit first) (gateLimit_le supported)
    (fun j => (references j).signature.s) openings tags

/-- One actual authenticated execution either identifies the selected secret or
tag exception, or its concrete full response table lies in the bounded event.
The probability component concerns a separate uniform table, not this point. -/
def WitnessTrace.QueryOutcome (trace : WitnessTrace) (context : Sighash.Context)
    (references : Fin 113 → ReferenceOpening) (first : Nat) (pub : Bytes) (witness : Stack)
    (openings tags : Finset (Fin 113)) : Prop :=
  ∃ openingIndices : Fin 8 → Fin 113, ∃ tagIndices : Fin 3 → Fin 113,
    ∃ remaining : List (Fin 113),
      PQSB.tagPoolRunDepth (List.finRange 113) trace.depths = some (openingIndices, tagIndices, remaining) ∧
      PQSB.TagAccepts 113 openingIndices tagIndices ∧
      OpeningReferencesAt references trace.frames openingIndices ∧
      TagReferencesAt references witness tagIndices ∧
      (SelectedDuplicateSecret references openings tags openingIndices tagIndices ∨
        SelectedTagSHA256Collision references openings tags tagIndices ∨
        actualQueryTable context (referencePool Hash.scriptHash references) first pub ∈
          successes (queryEvents references first openings tags)) ∧
      tableProbability (queryEvents references first openings tags) ≤
        (priorCount first openings tags : ℚ) / (scalarOrder : ℚ) ^ 9 + Curve.WordCounting.reductionBias

attribute [local irreducible] successes queryEvents priorCandidates

theorem WitnessTrace.knowledge_query_outcome (trace : WitnessTrace) (context : Sighash.Context)
    (references : Fin 113 → ReferenceOpening) {first : Nat}
    (supported : first ∈ [55, 56, 57, 58]) (pub : Bytes) (witness : Stack)
    (openings tags : Finset (Fin 113))
    (known : trace.KnowledgeOutcome context references first pub witness openings tags) :
    trace.QueryOutcome context references first pub witness openings tags := by
  classical
  obtain ⟨openingIndices, tagIndices, remaining, indexed, accepted, origins, tagOrigins, cases⟩ := known
  refine ⟨openingIndices, tagIndices, remaining, indexed, accepted, origins, tagOrigins, ?_,
    queryEvents_probability_le references supported openings tags⟩
  rcases cases with duplicate | collision | counted
  · exact Or.inl duplicate
  · exact Or.inr (Or.inl collision)
  · have member : canonicalGateMessages (concreteEnvironment context) first
        (fullBytes (referencePool Hash.scriptHash references) first pub) (encode (finalCode pub)) ∈
          priorCandidates context references first pub openings tags := counted.1
    have queryMember := Iff.mpr (concrete_query_membership context references first pub openings tags) member
    apply Or.inr
    apply Or.inr
    exact queryMember

end PQSBImprove.Transaction
