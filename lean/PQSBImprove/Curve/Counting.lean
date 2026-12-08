/- Instantiate upstream digest-counting theorems with the proved concrete curve.
These bounds concern upstream's predicates; transaction/provenance composition is separate. -/
module
public import PQSBImprove.Curve.Fibers
public import PQSB.MultiPins113

@[expose] public section
namespace PQSBImprove.Curve
open Encoding Finset

local instance secpPrime : Fact PQSB.secpQ.Prime := ⟨ECDSA.secpQ_prime⟩
local instance secpModule : Module (ZMod PQSB.secpQ) Point := pointScalarModule

open scoped Classical in
/-- Upstream Lemma 1 with no caller-supplied curve, field, generator, fiber,
or special-coordinate assumptions. The authentic opening scalar is fixed. -/
theorem relaxed_digest_pair_count (limit : Nat) (openingS : ZMod scalarOrder)
    (otherBefore otherAfter : Fin 256 → ZMod scalarOrder) :
    (univ.filter fun digests : ZMod scalarOrder × ZMod scalarOrder =>
      PQSB.RelaxedAccepts curveData limit openingS otherBefore otherAfter digests.1 digests.2).card
      ≤ PQSB.accNum limit :=
  PQSB.lemma1_secp curveData curveData_r_val curveData_threshold limit openingS otherBefore otherAfter

open scoped Classical in
/-- The 113/422 arrangement theorem's general counting step over the actual
curve. The disclosure sets and fixed hash-type digest tables remain explicit. -/
theorem tagged_digest_count {n : Nat} (limits : Fin 8 → Nat) (bounded : ∀ i, limits i ≤ 59)
    (openingS : Fin n → ZMod scalarOrder)
    (otherBefore otherAfter : Fin 8 → Fin 256 → ZMod scalarOrder)
    (openings tags : Finset (Fin n)) :
    (univ.filter fun digests : Fin 9 → ZMod scalarOrder =>
      ∃ positions : Fin 8 → Fin n, ∃ tagPositions : Fin 3 → Fin n,
        PQSB.IsTagArrangement n openings tags positions tagPositions ∧
          ∀ i, PQSB.RelaxedAccepts curveData (limits i) (openingS (positions i))
            (otherBefore i) (otherAfter i) (digests i.succ) (digests i.castSucc)).card
      ≤ PQSB.arrNum (PQSB.tagArrangementCount n openings tags) limits :=
  PQSB.tagged_secp curveData curveData_r_val curveData_threshold limits bounded
    openingS otherBefore otherAfter openings tags

end PQSBImprove.Curve
