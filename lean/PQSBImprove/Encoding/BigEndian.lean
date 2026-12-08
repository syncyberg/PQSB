/- Concrete big-endian integers and canonical nonnegative DER payload lengths. -/
module
public import PQSBImprove.Segwit.Binding
public import PQSB.DER

@[expose] public section
namespace PQSBImprove.Encoding
open Selection

def unsigned : Bytes → Nat
  | [] => 0
  | byte :: rest => byte.toNat * 256 ^ rest.length + unsigned rest

/-- DER allows a single zero byte for zero. A leading zero on a longer
payload is required exactly when the following byte has its high bit set. -/
def canonical : Bytes → Bool
  | [] => false
  | byte :: rest => decide (byte.toNat < 128) &&
      match rest with
      | [] => true
      | next :: _ => decide (byte ≠ 0 ∨ 128 ≤ next.toNat)

theorem unsigned_lt (bytes : Bytes) : unsigned bytes < 256 ^ bytes.length := by
  induction bytes with
  | nil => simp [unsigned]
  | cons byte rest ih =>
    have byteBound := byte.toNat_lt
    have power : 0 < 256 ^ rest.length := by positivity
    simp only [unsigned, List.length_cons, pow_succ]
    nlinarith

theorem pow256 (n : Nat) : 256 ^ n = 2 ^ (8 * n) := by
  rw [pow_mul]
  norm_num

theorem canonical_nonempty {bytes : Bytes} (valid : canonical bytes = true) : bytes ≠ [] := by
  intro empty
  simp [empty, canonical] at valid

theorem canonical_upper {bytes : Bytes} (valid : canonical bytes = true) :
    unsigned bytes < 2 ^ (8 * bytes.length - 1) := by
  cases bytes with
  | nil => simp [canonical] at valid
  | cons byte rest =>
    have small : byte.toNat < 128 := by
      simp only [canonical, Bool.and_eq_true, decide_eq_true_eq] at valid
      exact valid.1
    have tailBound := unsigned_lt rest
    have power : 0 < 256 ^ rest.length := by positivity
    have exponent : 8 * (rest.length + 1) - 1 = 8 * rest.length + 7 := by omega
    rw [unsigned, List.length_cons, exponent, pow_add, ← pow256]
    norm_num
    nlinarith

theorem canonical_lower {bytes : Bytes} (valid : canonical bytes = true) (long : 1 < bytes.length) :
    2 ^ (8 * (bytes.length - 1) - 1) ≤ unsigned bytes := by
  cases bytes with
  | nil => simp at long
  | cons byte rest =>
    cases rest with
    | nil => simp at long
    | cons next tail =>
      have shape : byte.toNat < 128 ∧ (byte ≠ 0 ∨ 128 ≤ next.toNat) := by
        simpa [canonical] using valid
      have exponent : 8 * ((next :: tail).length + 1 - 1) - 1 = 8 * tail.length + 7 := by simp; omega
      rw [List.length_cons, exponent, pow_add, ← pow256]
      norm_num
      simp only [unsigned, List.length_cons, pow_succ]
      rcases shape.2 with positive | high
      · have positiveNat : 1 ≤ byte.toNat := by
          have nonzero : byte.toNat ≠ 0 := by
            intro zero
            apply positive
            exact UInt8.toNat_inj.mp (by simpa using zero)
          omega
        have power : 0 < 256 ^ tail.length := by positivity
        nlinarith
      · have product := Nat.mul_le_mul_right (256 ^ tail.length) high
        nlinarith [Nat.zero_le (byte.toNat * (256 ^ tail.length * 256))]

/-- This connects actual canonical payload bytes to upstream's numeric DER
length, including the syntactically valid zero value. -/
theorem canonical_derLen {bytes : Bytes} (valid : canonical bytes = true) :
    PQSB.derLen (unsigned bytes) = bytes.length := by
  have nonempty := canonical_nonempty valid
  have size : 0 < bytes.length := List.length_pos_iff.mpr nonempty
  have upper := canonical_upper valid
  by_cases zero : unsigned bytes = 0
  · have one : bytes.length = 1 := by
      by_contra wrong
      have lower := canonical_lower valid (by omega)
      have positive : 0 < 2 ^ (8 * (bytes.length - 1) - 1) := by positivity
      omega
    simp [zero, PQSB.derLen, one]
  · have positive : 0 < unsigned bytes := by omega
    have le : PQSB.derLen (unsigned bytes) ≤ bytes.length :=
      (PQSB.derLen_le_iff positive).mpr (by unfold PQSB.Lmax; omega)
    by_cases one : bytes.length = 1
    · have pos := PQSB.derLen_pos (unsigned bytes)
      omega
    · have lower := canonical_lower valid (by omega)
      have notSmall : ¬ PQSB.derLen (unsigned bytes) ≤ bytes.length - 1 := by
        intro tooShort
        have bound := (PQSB.derLen_le_iff positive).mp tooShort
        unfold PQSB.Lmax at bound
        have power : 0 < 2 ^ (8 * (bytes.length - 1) - 1) := by positivity
        omega
      omega

end PQSBImprove.Encoding
