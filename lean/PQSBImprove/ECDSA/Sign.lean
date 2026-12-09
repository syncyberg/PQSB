/- Correctness of the successful ordinary ECDSA signing branch in pinned
qsb2/ecc.py:190-196. The nonce is an explicit input: its RFC6979 derivation,
termination, HMAC implementation and native Jacobian arithmetic are not
asserted here. The source's r/s assertion is represented by an absent result.
Every returned scalar and its low-S folding are retained exactly. -/
import PQSBImprove.Curve.Soundness

namespace PQSBImprove.ECDSA
open Encoding

section Generic
variable {q : Nat} [Fact q.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod q) E]

/-- The scalar formula used after an explicit nonce has been selected. -/
def signingScalar (secret message r nonce : ZMod q) : ZMod q :=
  nonce⁻¹ * (message + r * secret)

theorem signing_relation (G : E) (secret message r nonce : ZMod q)
    (nonceNonzero : nonce ≠ 0) :
    message • G + r • (secret • G) = signingScalar secret message r nonce • (nonce • G) := by
  rw [smul_smul, ← add_smul, smul_smul]
  apply congrArg (fun scalar : ZMod q => scalar • G)
  unfold signingScalar
  field_simp

/-- Verification reconstructs the same nonce point, not merely some point
with its reduced x-coordinate. -/
theorem verificationPoint_sign (G : E) (secret message r nonce : ZMod q)
    (nonceNonzero : nonce ≠ 0)
    (sNonzero : signingScalar secret message r nonce ≠ 0) :
    verificationPoint G (secret • G) message r (signingScalar secret message r nonce) = nonce • G := by
  rw [verificationPoint_eq, signing_relation G secret message r nonce nonceNonzero,
    smul_smul, inv_mul_cancel₀ sNonzero, one_smul]

theorem verify_sign [DecidableEq E] (G : E) (xc : E → ZMod q)
    (secret message nonce : ZMod q) (nonceNonzero : nonce ≠ 0)
    (keyNonzero : secret • G ≠ 0) (pointNonzero : nonce • G ≠ 0)
    (rNonzero : xc (nonce • G) ≠ 0)
    (sNonzero : signingScalar secret message (xc (nonce • G)) nonce ≠ 0) :
    verify G xc (secret • G) message (xc (nonce • G))
      (signingScalar secret message (xc (nonce • G)) nonce) = true := by
  simp only [verify, ite_eq_right keyNonzero, ite_eq_right rNonzero, ite_eq_right sNonzero,
    verificationPoint_sign G secret message _ nonce nonceNonzero sNonzero,
    ite_eq_right pointNonzero, decide_true]

theorem verify_sign_low [DecidableEq E] (G : E) (xc : E → ZMod q)
    (xcNeg : ∀ point, xc (-point) = xc point)
    (secret message nonce : ZMod q) (nonceNonzero : nonce ≠ 0)
    (keyNonzero : secret • G ≠ 0) (pointNonzero : nonce • G ≠ 0)
    (rNonzero : xc (nonce • G) ≠ 0)
    (sNonzero : signingScalar secret message (xc (nonce • G)) nonce ≠ 0) :
    verify G xc (secret • G) message (xc (nonce • G))
      (normalizeS (signingScalar secret message (xc (nonce • G)) nonce)) = true := by
  rw [verify_normalizeS G xc xcNeg]
  exact verify_sign G xc secret message nonce nonceNonzero keyNonzero pointNonzero rNonzero sNonzero
end Generic

/-- The integer low-S expression in the source equals the verifier's
normalization. This is an equality of returned integers before DER. -/
theorem normalizeNat_eq_min {q s : Nat} (bounded : s < q) :
    normalizeNat q s = min s (q - s) := by
  unfold normalizeNat
  split
  · rw [min_eq_right (by omega)]
  · rw [min_eq_left (by omega)]

/-- Mathematical model of `ecc.sign` after `_rfc6979` returns `nonce`.
The caller supplies the nonce range separately. An assertion failure is
represented by `none`, without claiming any Python exception semantics. -/
def signWithNonce (secret message nonce : Nat) : Option (Nat × Nat) :=
  let r := Curve.xcoord ((nonce : ZMod scalarOrder) • Curve.generator)
  let s := signingScalar (secret : ZMod scalarOrder) message r nonce
  if r.val = 0 ∨ s.val = 0 then none
  else some (r.val, min s.val (scalarOrder - s.val))

/-- A successful source-shaped result has the actual computed r and folded
s, lies in the parser's scalar range, and passes concrete secp verification. -/
theorem signWithNonce_correct (secret message nonce : Nat)
    (secretRange : 0 < secret ∧ secret < scalarOrder)
    (nonceRange : 0 < nonce ∧ nonce < scalarOrder)
    {r s : Nat} (returned : signWithNonce secret message nonce = some (r, s)) :
    0 < r ∧ r < scalarOrder ∧ 0 < s ∧ s < scalarOrder ∧
      Curve.verify ((secret : ZMod scalarOrder) • Curve.generator) message r s = true := by
  let rField := Curve.xcoord ((nonce : ZMod scalarOrder) • Curve.generator)
  let sField := signingScalar (secret : ZMod scalarOrder) message rField nonce
  change (if rField.val = 0 ∨ sField.val = 0 then none
    else some (rField.val, min sField.val (scalarOrder - sField.val))) = some (r, s) at returned
  split at returned
  next rejected => contradiction
  next present =>
    have components := Prod.mk.inj (Option.some.inj returned)
    obtain ⟨rPositive, sPositive⟩ := not_or.mp present
    have rRange : 0 < rField.val ∧ rField.val < scalarOrder := ⟨by omega, rField.val_lt⟩
    have sRange : 0 < sField.val ∧ sField.val < scalarOrder := ⟨by omega, sField.val_lt⟩
    have low := normalizeNat_range sRange
    rw [normalizeNat_eq_min sRange.2] at low
    refine ⟨components.1 ▸ rRange.1, components.1 ▸ rRange.2,
      components.2 ▸ low.1, components.2 ▸ low.2, ?_⟩
    rw [← components.1, ← components.2, ← normalizeNat_eq_min sRange.2,
      ← normalizeS_eq_cast sRange]
    have smulNonzero (value : ZMod scalarOrder) (nonzero : value ≠ 0) :
        value • Curve.generator ≠ 0 := by
      intro zero
      apply nonzero
      exact Curve.generator_smul_bijective.1 (zero.trans (zero_smul (ZMod scalarOrder) Curve.generator).symm)
    have rNonzero : rField ≠ 0 := by simpa only [ZMod.val_eq_zero] using rPositive
    have sNonzero : sField ≠ 0 := by simpa only [ZMod.val_eq_zero] using sPositive
    change ECDSA.verify Curve.generator Curve.xcoord _ _ _ _ = true
    simp only [ZMod.natCast_zmod_val]
    exact verify_sign_low (q := scalarOrder) (E := Curve.Point)
      Curve.generator Curve.xcoord Curve.xcoord_neg
      (secret : ZMod scalarOrder) (message : ZMod scalarOrder) (nonce : ZMod scalarOrder)
      (cast_ne_zero_of_range nonceRange)
      (smulNonzero _ (cast_ne_zero_of_range secretRange))
      (smulNonzero _ (cast_ne_zero_of_range nonceRange)) rNonzero sNonzero

end PQSBImprove.ECDSA
