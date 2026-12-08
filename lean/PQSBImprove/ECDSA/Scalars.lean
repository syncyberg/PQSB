/- Parsed scalar values retain their integer meaning when cast to the scalar field. -/
module
public import PQSBImprove.Encoding.ParsedCrypto
public import PQSB.Params

@[expose] public section
namespace PQSBImprove.ECDSA
open Encoding

theorem scalarOrder_eq_secpQ : scalarOrder = PQSB.secpQ := rfl

theorem cast_val_of_range {q value : Nat} (bounded : 0 < value ∧ value < q) :
    (value : ZMod q).val = value :=
  ZMod.val_cast_of_lt bounded.2

theorem cast_ne_zero_of_range {q value : Nat} (bounded : 0 < value ∧ value < q) :
    (value : ZMod q) ≠ 0 := by
  intro zero
  have valueEq := cast_val_of_range bounded
  rw [zero, ZMod.val_zero] at valueEq
  omega

theorem r_val {signature : Signature} (bounded : signature.InRange) :
    (signature.r : ZMod scalarOrder).val = signature.r :=
  cast_val_of_range ⟨bounded.1, bounded.2.1⟩

theorem s_val {signature : Signature} (bounded : signature.InRange) :
    (signature.s : ZMod scalarOrder).val = signature.s :=
  cast_val_of_range ⟨bounded.2.2.1, bounded.2.2.2⟩

theorem r_ne_zero {signature : Signature} (bounded : signature.InRange) :
    (signature.r : ZMod scalarOrder) ≠ 0 :=
  cast_ne_zero_of_range ⟨bounded.1, bounded.2.1⟩

theorem s_ne_zero {signature : Signature} (bounded : signature.InRange) :
    (signature.s : ZMod scalarOrder) ≠ 0 :=
  cast_ne_zero_of_range ⟨bounded.2.2.1, bounded.2.2.2⟩

/-- Integer high-S normalization, preserving the original DER encoding separately. -/
def normalizeNat (q s : Nat) : Nat := if q / 2 < s then q - s else s

theorem normalizeNat_range {q s : Nat} (bounded : 0 < s ∧ s < q) :
    0 < normalizeNat q s ∧ normalizeNat q s < q := by
  unfold normalizeNat
  split <;> omega

end PQSBImprove.ECDSA
