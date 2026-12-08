/- The accepted raw-spend event is the same actual-byte block event used by
the adaptive-query bound. This is a deterministic connection to that event;
it does not transfer ideal-oracle probability to concrete SHA256d. Context
families, prior disclosure sets, and component hashes retain the restrictions
stated by TransactionBlocks. -/
import PQSBImprove.Transaction.GeneratedKeySoundness
import PQSBImprove.Security.TransactionBlocks

namespace PQSBImprove.Transaction
open Selection Segwit ECDSA Security.ChainAdapter
open Security Curve.DigestSampling

def concreteDigestWord (input : Bytes) : Word :=
  ⟨Encoding.unsigned (List.ofFn (Hash.hash256 input)), by
    simpa only [List.length_ofFn, wordCount,
      show (256 : Nat) ^ 32 = 2 ^ 256 from by decide] using
      Encoding.unsigned_lt (List.ofFn (Hash.hash256 input))⟩

def countingParameters (references : Fin 113 → ReferenceOpening) {first : Nat}
    (supported : first ∈ [55, 56, 57, 58]) (openings tags : Finset (Fin 113)) :
    AdaptiveBlocks.Parameters 113 :=
  ⟨gateLimit first, gateLimit_le supported, fun index => (references index).signature.s,
    openings, tags⟩

def actualFamily {Index : Type} (contexts : Index → Sighash.Context)
    (references : Fin 113 → ReferenceOpening) (first : Nat) (pub : Bytes) :
    TransactionBlocks.Family Index :=
  ⟨Hash.hash256, contexts, referencePool Hash.scriptHash references, first, pub⟩

/-- The representative condition is about exact preimage bytes. General
families prove it or retain collision/duplicate branches; the bounded nonce
family proves it from nonce-field injectivity alone. -/
theorem actualQueryTable_eq_block {Index : Type} (contexts : Index → Sighash.Context)
    (references : Fin 113 → ReferenceOpening) (first : Nat) (pub : Bytes) (index : Index)
    (preserved : ∀ gate hashType,
      (actualFamily contexts references first pub).query index gate hashType =
        (actualFamily contexts references first pub).query
          (TransactionBlocks.representative
            (TransactionBlocks.keyOf (actualFamily contexts references first pub) index)) gate hashType) :
    actualQueryTable (contexts index) (referencePool Hash.scriptHash references) first pub =
      FixedQueries.combine
        (TransactionBlocks.alternatives (actualFamily contexts references first pub) concreteDigestWord
          (TransactionBlocks.keyOf (actualFamily contexts references first pub) index))
        (TransactionBlocks.allAnswers (actualFamily contexts references first pub) concreteDigestWord
          (TransactionBlocks.keyOf (actualFamily contexts references first pub) index)) := by
  funext query
  by_cases one : query.2 = 1
  · rcases query with ⟨gate, hashType⟩
    change hashType = 1 at one
    subst hashType
    rfl
  · simp only [FixedQueries.combine, one, ↓reduceDIte,
      TransactionBlocks.alternatives, TransactionBlocks.alternativeBytes]
    change concreteDigestWord ((actualFamily contexts references first pub).query index query.1 query.2) = _
    rw [preserved query.1 query.2]

/-- The concrete accepted-spend table and the ideal-game event use identical
curve parameters, shared alternatives, prior sets and nine canonical words. -/
theorem counted_iff_block_hit {Index : Type} (contexts : Index → Sighash.Context)
    (references : Fin 113 → ReferenceOpening) {first : Nat}
    (supported : first ∈ [55, 56, 57, 58]) (pub : Bytes) (index : Index)
    (openings tags : Finset (Fin 113))
    (preserved : ∀ gate hashType,
      (actualFamily contexts references first pub).query index gate hashType =
        (actualFamily contexts references first pub).query
          (TransactionBlocks.representative
            (TransactionBlocks.keyOf (actualFamily contexts references first pub) index)) gate hashType) :
    actualQueryTable (contexts index) (referencePool Hash.scriptHash references) first pub ∈
        FixedQueries.successes (queryEvents references first openings tags) ↔
      AdaptiveBlocks.Hit (fun _ => countingParameters references supported openings tags)
        (TransactionBlocks.alternatives (actualFamily contexts references first pub) concreteDigestWord)
        (TransactionBlocks.keyOf (actualFamily contexts references first pub) index)
        (TransactionBlocks.allAnswers (actualFamily contexts references first pub) concreteDigestWord) := by
  classical
  rw [actualQueryTable_eq_block contexts references first pub index preserved]
  simp only [FixedQueries.successes, Finset.mem_filter, Finset.mem_univ, true_and,
    FixedQueries.allAnswers_combine, FixedQueries.alternativeAnswers_combine]
  rfl

/-- The counted charge keeps the exact arrangement count already attached to
the raw-spend theorem, including the proved scalar-reduction bias. -/
theorem countingParameters_charge (references : Fin 113 → ReferenceOpening) {first : Nat}
    (supported : first ∈ [55, 56, 57, 58]) (openings tags : Finset (Fin 113)) :
    AdaptiveBlocks.rationalCharge (countingParameters references supported openings tags) =
      (priorCount first openings tags : ℚ) / (Encoding.scalarOrder : ℚ) ^ 9 +
        Curve.WordCounting.reductionBias := rfl

theorem capped_parameters_charge (references : Fin 113 → ReferenceOpening) {first : Nat}
    (supported : first ∈ [55, 56, 57, 58]) (payload : Payload)
    (valid : PQSB.TagAccepts 113 payload.openingIndices payload.tagIndices)
    (checked : sourcePayloadCap payload = true) :
    AdaptiveBlocks.rationalCharge
      (countingParameters references supported payload.openingSet payload.tagSet) =
        (PQSB.arrNum 1 (gateLimit first) : ℚ) / (Encoding.scalarOrder : ℚ) ^ 9 +
          Curve.WordCounting.reductionBias := by
  rw [countingParameters_charge, sourcePayloadCap_priorCount payload first valid checked]

attribute [local irreducible] FixedQueries.successes queryEvents priorCandidates
  AdaptiveBlocks.event

/-- Every matching family member and honest prior transcript reaches the
same nonderivability, selected-tag collision, or actual block event. The
raw-spend wrapper separately retains the full authenticated indexed trace. -/
def WitnessTrace.GeneratedBlockOutcome {Index : Type} (trace : WitnessTrace)
    (context : Sighash.Context) (contexts : Index → Sighash.Context)
    (cells : Equiv.Perm Generator.KeyMaterial.Cell)
    (offsets : Generator.KeyMaterial.Cell → Generator.KeyMaterial.Offset) {first : Nat}
    (supported : first ∈ [55, 56, 57, 58]) (pub : Bytes) (witness : Stack) : Prop :=
  let references := Generator.ReferenceKeys.references cells offsets
  ∀ index, contexts index = context →
    ∀ (t : Nat) (openings tags : Finset (Fin 113)) (transcript : Transcript t),
      PriorRequests references openings tags transcript →
        (¬ WitnessDerivable transcript trace.frames witness) ∨
          (∃ tagIndices : Fin 3 → Fin 113,
            SelectedTagSHA256Collision references openings tags tagIndices) ∨
          AdaptiveBlocks.Hit (fun _ => countingParameters references supported openings tags)
            (TransactionBlocks.alternatives (actualFamily contexts references first pub) concreteDigestWord)
            (TransactionBlocks.keyOf (actualFamily contexts references first pub) index)
            (TransactionBlocks.allAnswers (actualFamily contexts references first pub) concreteDigestWord)

theorem WitnessTrace.generated_block_outcome {Index : Type} (trace : WitnessTrace)
    (context : Sighash.Context) (contexts : Index → Sighash.Context)
    (cells : Equiv.Perm Generator.KeyMaterial.Cell)
    (offsets : Generator.KeyMaterial.Cell → Generator.KeyMaterial.Offset) {first : Nat}
    (supported : first ∈ [55, 56, 57, 58]) (pub : Bytes) (witness : Stack)
    (preserved : ∀ index gate hashType,
      (actualFamily contexts (Generator.ReferenceKeys.references cells offsets) first pub).query index gate hashType =
        (actualFamily contexts (Generator.ReferenceKeys.references cells offsets) first pub).query
          (TransactionBlocks.representative (TransactionBlocks.keyOf
            (actualFamily contexts (Generator.ReferenceKeys.references cells offsets) first pub) index)) gate hashType)
    (outcome : trace.GeneratedKeyOutcome context cells offsets first pub witness) :
    trace.GeneratedBlockOutcome context contexts cells offsets supported pub witness := by
  intro index same t openings tags transcript prior
  rcases outcome t openings tags transcript prior with nonderivable | counted
  · exact Or.inl nonderivable
  · obtain ⟨_, tagIndices, _, _, _, _, _, cases, _⟩ := counted
    rcases cases with collision | hit
    · exact Or.inr (Or.inl ⟨tagIndices, collision⟩)
    · apply Or.inr ∘ Or.inr
      apply (counted_iff_block_hit contexts (Generator.ReferenceKeys.references cells offsets)
        supported pub index openings tags (preserved index)).mp
      simpa only [same] using hit

/-- Raw transaction acceptance is connected to the actual-byte event for
any represented context. This theorem retains all parsing, UTXO, witness,
resource, 33-ECV, positional-origin and honest-release conclusions. It does
not assert that the concrete table has the ideal sampling distribution. -/
theorem generated_key_block_spend_sound {Index : Type} (contexts : Index → Sighash.Context)
    (cells : Equiv.Perm Generator.KeyMaterial.Cell)
    (offsets : Generator.KeyMaterial.Cell → Generator.KeyMaterial.Offset) {first : Nat}
    (supported : first ∈ [55, 56, 57, 58]) (pub : Bytes) (pubSize : pub.length ≤ 75)
    (preserved : ∀ index gate hashType,
      (actualFamily contexts (Generator.ReferenceKeys.references cells offsets) first pub).query index gate hashType =
        (actualFamily contexts (Generator.ReferenceKeys.references cells offsets) first pub).query
          (TransactionBlocks.representative (TransactionBlocks.keyOf
            (actualFamily contexts (Generator.ReferenceKeys.references cells offsets) first pub) index)) gate hashType)
    (raw : Bytes) (index : Nat) (coins : UtxoSet)
    (accepted : verifyGenerated
      (referencePool Hash.scriptHash (Generator.ReferenceKeys.references cells offsets))
      first pub raw index coins = true) :
    RawSpendResult (Generator.ReferenceKeys.references cells offsets) first pub raw index coins
      (fun prepared witness trace => trace.GeneratedBlockOutcome prepared.context contexts cells offsets
        supported pub witness) := by
  have result := generated_key_spend_sound cells offsets supported pub pubSize raw index coins accepted
  exact result.map (Generator.ReferenceKeys.references cells offsets) first pub raw index coins
    (fun prepared witness trace _ _ _ outcome => trace.generated_block_outcome prepared.context
      contexts cells offsets supported pub witness preserved outcome)

/-- The pinned bounded nonce schedule discharges representative preservation
by serialized nonce injectivity. A spend outside this context family is not
silently placed in the corresponding finite-family probability experiment. -/
theorem generated_key_nonce_spend_sound (base : Sighash.Context)
    (cells : Equiv.Perm Generator.KeyMaterial.Cell)
    (offsets : Generator.KeyMaterial.Cell → Generator.KeyMaterial.Offset) {first : Nat}
    (supported : first ∈ [55, 56, 57, 58]) (pub : Bytes) (pubSize : pub.length ≤ 75)
    (raw : Bytes) (index : Nat) (coins : UtxoSet)
    (accepted : verifyGenerated
      (referencePool Hash.scriptHash (Generator.ReferenceKeys.references cells offsets))
      first pub raw index coins = true) :
    RawSpendResult (Generator.ReferenceKeys.references cells offsets) first pub raw index coins
      (fun prepared witness trace => trace.GeneratedBlockOutcome prepared.context
        (Sighash.NonceSchedule.context base) cells offsets supported pub witness) := by
  apply generated_key_block_spend_sound (Sighash.NonceSchedule.context base) cells offsets
    supported pub pubSize ?_ raw index coins accepted
  intro attempt gate hashType
  exact TransactionBlocks.nonce_queries_preserved Hash.hash256 base
    (referencePool Hash.scriptHash (Generator.ReferenceKeys.references cells offsets))
    first pub attempt gate hashType

end PQSBImprove.Transaction
