/- The existential concrete-curve puzzle for arbitrary forged payloads.
Every opening is parsed from its actual depth-zero reply. Each gate admits
arbitrary curve points, a short-signature scalar pair, and any hash-type byte
through the literal upstream RelaxedAccepts predicate. No honest signing
window, sign choice, first tag plan, or source-generated ECV witness is imposed.

The challenge is a complete finite FixedQueries.Table. The raw-trace bridge
is deterministic and uses the actual query table (or the proved 25-cell
agreement relation). Uniform full-table sampling is a separate ideal game;
it is not asserted for actual shared SHA/component-hash executions. -/
import PQSBImprove.Security.GeneralPayload
import PQSBImprove.Security.WitnessLocality

namespace PQSBImprove.Security.CurvePuzzle
open Selection Segwit Encoding Transaction OracleDisclosure TypedHashChain
open FixedQueries Curve.DigestSampling GeneralPayload

attribute [local irreducible] PQSB.RelaxedAccepts Curve.curveData PQSB.pairsD
  Curve.TaggedDigestSet PQSB.IsTagArrangement

/-- Fixed-r, strict-DER, in-range, ALL-tagged reference signature carried by
the actual opening value. Its scalar is not taken from an external array. -/
def ParsedOpening (value : ConstructionRequests.Value) (signature : Signature) : Prop :=
  ∃ item : Item, value = .inl item ∧ parseSignature (bytes item) = some signature ∧
    signature.InRange ∧ signature.r = PQSB.secpR ∧ signature.hashType = 1

def Gate (limits : Fin 8 → Nat) (table : Table) (index : Fin 8) (scalar : Nat) : Prop :=
  PQSB.RelaxedAccepts Curve.curveData (limits index) (scalar : ZMod scalarOrder)
    (alternativeAfter (alternativeAnswers table) index)
    (alternativeBefore (alternativeAnswers table) index)
    (reduce (allAnswers table index.succ)) (reduce (allAnswers table index.castSucc))

def Accepts (limits : Fin 8 → Nat) (table : Table) (payload : GeneralPayload.Payload) : Prop :=
  ∀ index : Fin 8, ∃ signature,
    ParsedOpening (payload.values (index.castAdd 3)) signature ∧ Gate limits table index signature.s

/-- Base verification separately checks all commitment hashes and the full
113/422 arrangement. This checker concerns arbitrary admissible ECV data. -/
noncomputable def check (limits : Fin 8 → Nat) (_publicKey : Fin 113 → Item)
    (table : Table) (payload : GeneralPayload.Payload) : Bool := by
  classical
  exact decide (Accepts limits table payload)

theorem check_iff (limits : Fin 8 → Nat) (publicKey : Fin 113 → Item)
    (table : Table) (payload : GeneralPayload.Payload) :
    check limits publicKey table payload = true ↔ Accepts limits table payload := by
  classical
  exact decide_eq_true_iff

theorem parsed_reference (reference : ReferenceOpening) :
    ParsedOpening (.inl (referenceItem reference)) reference.signature :=
  ⟨referenceItem reference, rfl, reference.parsed, reference.inRange,
    reference.fixedR, reference.sighashAll⟩

/-- Deterministic parser uniqueness binds the gate scalar to the same
recovered opening bytes, rather than choosing a more favorable scalar. -/
theorem scalar_from_value (limits : Fin 8 → Nat) (table : Table) (payload : GeneralPayload.Payload)
    (accepted : Accepts limits table payload) (index : Fin 8) (item : Item) (signature : Signature)
    (actual : payload.values (index.castAdd 3) = .inl item)
    (parsed : parseSignature (bytes item) = some signature) : Gate limits table index signature.s := by
  obtain ⟨claimed, ⟨actualItem, value, decoding, _, _, _⟩, gate⟩ := accepted index
  have itemEq : actualItem = item := Sum.inl.inj (value.symm.trans actual)
  subst actualItem
  have signatureEq : claimed = signature := Option.some.inj (decoding.symm.trans parsed)
  subst claimed
  exact gate

/-- Every authenticated accepted raw gate supplies its own existential ECV
witness. All original signature modes, points, byte values, and ordering are
preserved by the existing local-agreement theorem. -/
theorem trace_accepts (algorithms : OracleSoundness.Algorithms) (context : Sighash.Context)
    (references : Fin 113 → ReferenceOpening) (first : Nat) (pub : Bytes)
    (trace : WitnessTrace) (witness : Stack) (payload : GeneralPayload.Payload) (target : Table)
    (corresponds : payload.Matches trace witness)
    (checks : ECVGates (algorithms.environment context) (encode (finalCode pub))
      (limits first) (fullBytes (referencePool algorithms.scriptHash references) first pub) trace.frames)
    (origins : OpeningReferencesAt references trace.frames payload.openingIndices)
    (same : WitnessLocality.Agrees (WitnessLocality.traceTypes trace)
      (queryTable algorithms context (referencePool algorithms.scriptHash references) first pub) target) :
    Accepts (gateLimit first) target payload := by
  have relaxed := WitnessLocality.trace_locality algorithms context references first pub trace
    payload.openingIndices target checks origins same
  intro index
  obtain ⟨frame, item, atFrame, actual, bytesEq⟩ := corresponds.1 index
  obtain ⟨original, atOriginal, opening⟩ := origins index
  have frameEq : frame = original := Option.some.inj (atFrame.symm.trans atOriginal)
  subst original
  have itemBytes : bytes item = (references (payload.openingIndices index)).bytes := bytesEq.trans opening
  refine ⟨(references (payload.openingIndices index)).signature, ⟨item, actual, ?_,
    (references _).inRange, (references _).fixedR, (references _).sighashAll⟩, relaxed index⟩
  rw [itemBytes]
  exact (references _).parsed

theorem trace_check (algorithms : OracleSoundness.Algorithms) (context : Sighash.Context)
    (references : Fin 113 → ReferenceOpening) (first : Nat) (pub : Bytes)
    (trace : WitnessTrace) (witness : Stack) (payload : GeneralPayload.Payload)
    (publicKey : Fin 113 → Item)
    (corresponds : payload.Matches trace witness)
    (checks : ECVGates (algorithms.environment context) (encode (finalCode pub))
      (limits first) (fullBytes (referencePool algorithms.scriptHash references) first pub) trace.frames)
    (origins : OpeningReferencesAt references trace.frames payload.openingIndices) :
    check (gateLimit first) publicKey
      (queryTable algorithms context (referencePool algorithms.scriptHash references) first pub) payload = true := by
  apply (check_iff _ _ _ _).mpr
  exact trace_accepts algorithms context references first pub trace witness payload _
    corresponds checks origins (fun _ _ => rfl)

/-- Generic conversion to the exact fixed-prior counting event. Disclosure
and arrangement are supplied by literal Mall verification in the next
module; no security bound is assumed here. -/
theorem counted (limits : Fin 8 → Nat) (table : Table) (payload : GeneralPayload.Payload)
    (openingS : Fin 113 → ZMod scalarOrder) (openings tags : Finset (Fin 113))
    (arranged : PQSB.IsTagArrangement 113 openings tags payload.openingIndices payload.tagIndices)
    (gates : ∀ index, PQSB.RelaxedAccepts Curve.curveData (limits index)
      (openingS (payload.openingIndices index))
      (alternativeAfter (alternativeAnswers table) index)
      (alternativeBefore (alternativeAnswers table) index)
      (reduce (allAnswers table index.succ)) (reduce (allAnswers table index.castSucc))) :
    reduceVector (allAnswers table) ∈ Curve.TaggedDigestSet limits openingS
      (alternativeAfter (alternativeAnswers table)) (alternativeBefore (alternativeAnswers table)) openings tags := by
  classical
  simp only [Curve.TaggedDigestSet, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨payload.openingIndices, payload.tagIndices, arranged, gates⟩

end PQSBImprove.Security.CurvePuzzle
