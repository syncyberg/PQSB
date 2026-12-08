/- ECDSA verification operations and their connection to upstream ECV.
The group, coordinate map, and key decoding are not instantiated to secp256k1 here. -/
module
public import PQSBImprove.ECDSA.Scalars
public import PQSB.ECDSA

@[expose] public section
namespace PQSBImprove.ECDSA

variable {q : Nat} [Fact q.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod q) E]

/-- The usual two scalar multiplications and point addition used by ECDSA. -/
def verificationPoint (G Q : E) (y r s : ZMod q) : E :=
  let inverse := s⁻¹
  let u1 := y * inverse
  let u2 := r * inverse
  u1 • G + u2 • Q

theorem verificationPoint_eq (G Q : E) (y r s : ZMod q) :
    verificationPoint G Q y r s = s⁻¹ • (y • G + r • Q) := by
  simp only [verificationPoint, smul_add, smul_smul]
  congr 1 <;> rw [mul_comm]

/-- Verify a point/scalar tuple by computing its candidate point and checking
infinity and reduced x-coordinate. This is not a call to `decide ECV`.
Range checking of parsed integers is supplied by the concrete frontend. -/
def verify [DecidableEq E] (G : E) (xc : E → ZMod q) (Q : E) (y r s : ZMod q) : Bool :=
  if Q = 0 then false
  else if r = 0 then false
  else if s = 0 then false
  else
    let candidate := verificationPoint G Q y r s
    if candidate = 0 then false else decide (xc candidate = r)

theorem verify_iff_ECV [DecidableEq E] (G : E) (xc : E → ZMod q) (Q : E) (y r s : ZMod q) :
    verify G xc Q y r s = true ↔ PQSB.ECV G xc Q y r s := by
  by_cases hQ : Q = 0
  · simp [verify, PQSB.ECV, hQ]
  by_cases hr : r = 0
  · simp [verify, PQSB.ECV, hr]
  by_cases hs : s = 0
  · simp [verify, PQSB.ECV, hs]
  simp [verify, PQSB.ECV, hQ, hr, hs, verificationPoint_eq]

theorem verify_sound [DecidableEq E] {G : E} {xc : E → ZMod q} {Q : E} {y r s : ZMod q}
    (accepted : verify G xc Q y r s = true) : PQSB.ECV G xc Q y r s :=
  (verify_iff_ECV G xc Q y r s).mp accepted

theorem verificationPoint_neg_s (G Q : E) (y r s : ZMod q) :
    verificationPoint G Q y r (-s) = -(verificationPoint G Q y r s) := by
  simp [verificationPoint, mul_neg, neg_smul, add_comm]

/-- The x-coordinate symmetry is explicit; a concrete curve instantiation
must prove it rather than assume this whole verifier is sound. -/
theorem verify_neg_s [DecidableEq E] (G : E) (xc : E → ZMod q)
    (xc_neg : ∀ U : E, xc (-U) = xc U) (Q : E) (y r s : ZMod q) :
    verify G xc Q y r (-s) = verify G xc Q y r s := by
  simp [verify, verificationPoint_neg_s, xc_neg]

def normalizeS (s : ZMod q) : ZMod q := if q / 2 < s.val then -s else s

theorem normalizeS_eq_cast {s : Nat} (bounded : 0 < s ∧ s < q) :
    normalizeS (s : ZMod q) = (normalizeNat q s : ZMod q) := by
  simp only [normalizeS, normalizeNat, ZMod.val_cast_of_lt bounded.2]
  split
  · rw [Nat.cast_sub (Nat.le_of_lt bounded.2), ZMod.natCast_self, zero_sub]
  · rfl

theorem normalizeS_ne_zero {s : ZMod q} (nonzero : s ≠ 0) : normalizeS s ≠ 0 := by
  unfold normalizeS
  split <;> simp_all

theorem verify_normalizeS [DecidableEq E] (G : E) (xc : E → ZMod q)
    (xc_neg : ∀ U : E, xc (-U) = xc U) (Q : E) (y r s : ZMod q) :
    verify G xc Q y r (normalizeS s) = verify G xc Q y r s := by
  unfold normalizeS
  split
  · exact verify_neg_s G xc xc_neg Q y r s
  · rfl

theorem verify_normalizeS_sound [DecidableEq E] {G : E} {xc : E → ZMod q}
    (xc_neg : ∀ U : E, xc (-U) = xc U) {Q : E} {y r s : ZMod q}
    (accepted : verify G xc Q y r (normalizeS s) = true) : PQSB.ECV G xc Q y r s := by
  rw [verify_normalizeS G xc xc_neg Q y r s] at accepted
  exact verify_sound accepted

end PQSBImprove.ECDSA
