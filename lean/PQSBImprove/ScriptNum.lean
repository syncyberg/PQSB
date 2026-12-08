/- Concrete little-endian, signed-magnitude Script numbers.
The codec proof is checked by the kernel and introduces no new axiom. -/
module
public import PQSBImprove.Selection.Opcodes

@[expose] public section
namespace PQSBImprove.ScriptNum
open Selection

/-- The sign bit belongs only to the final byte. Nonminimal encodings are decoded
as values; any minimal-encoding policy is a separate acceptance check. -/
def decodeParts : Bytes → Nat × Bool
  | [] => (0, false)
  | [b] => (b.toNat % 128, decide (128 ≤ b.toNat))
  | b :: c :: rest =>
      let tail := decodeParts (c :: rest)
      (b.toNat + 256 * tail.1, tail.2)

def decode (bytes : Bytes) : Int :=
  let (magnitude, negative) := decodeParts bytes
  if negative then -(magnitude : Int) else magnitude

/-- Structural fuel keeps closed numeral reduction cheap in the kernel. The
public encoder supplies `n + 1`; the proof below establishes that this is enough. -/
def encodeMagnitudeFuel : Nat → Bool → Nat → Bytes
  | 0, _, _ => []
  | fuel + 1, negative, n =>
      if n < 128 then [UInt8.ofNat (n + if negative then 128 else 0)]
      else UInt8.ofNat n :: encodeMagnitudeFuel fuel negative (n / 256)

def encodeMagnitude (negative : Bool) (n : Nat) : Bytes :=
  encodeMagnitudeFuel (n + 1) negative n

def encode : Int → Bytes
  | .ofNat 0 => []
  | .ofNat (n + 1) => encodeMagnitude false (n + 1)
  | .negSucc n => encodeMagnitude true (n + 1)

theorem encodeMagnitudeFuel_ne_nil {fuel : Nat} (positive : 0 < fuel)
    (negative : Bool) (n : Nat) : encodeMagnitudeFuel fuel negative n ≠ [] := by
  cases fuel with
  | zero => omega
  | succ fuel => simp only [encodeMagnitudeFuel]; split <;> simp

theorem encodeMagnitude_ne_nil (negative : Bool) (n : Nat) :
    encodeMagnitude negative n ≠ [] :=
  encodeMagnitudeFuel_ne_nil (by omega) negative n

theorem decodeParts_cons (b : UInt8) (rest : Bytes) (hne : rest ≠ []) :
    decodeParts (b :: rest) =
      (b.toNat + 256 * (decodeParts rest).1, (decodeParts rest).2) := by
  cases rest with
  | nil => contradiction
  | cons c rest => rfl

theorem decodeParts_encodeMagnitudeFuel (negative : Bool) (fuel n : Nat) (bound : n < fuel) :
    decodeParts (encodeMagnitudeFuel fuel negative n) = (n, negative) := by
  induction fuel generalizing n with
  | zero => omega
  | succ fuel ih =>
    rw [encodeMagnitudeFuel]
    split
    · rename_i small
      cases negative <;>
        simp [decodeParts, UInt8.toNat_ofNat, Nat.mod_eq_of_lt (show n < 256 by omega),
          Nat.mod_eq_of_lt (show n + 128 < 256 by omega), Nat.mod_eq_of_lt small] <;> omega
    · rename_i large
      have smaller : n / 256 < n := Nat.div_lt_self (by omega) (by decide)
      have next : n / 256 < fuel := by omega
      rw [decodeParts_cons _ _ (encodeMagnitudeFuel_ne_nil (by omega) _ _), ih _ next]
      change (n % 256 + 256 * (n / 256), negative) = (n, negative)
      congr 1
      omega

theorem decodeParts_encodeMagnitude (negative : Bool) (n : Nat) :
    decodeParts (encodeMagnitude negative n) = (n, negative) :=
  decodeParts_encodeMagnitudeFuel negative (n + 1) n (by omega)

theorem decode_encode (n : Int) : decode (encode n) = n := by
  cases n with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ n => simp [encode, decode, decodeParts_encodeMagnitude]
  | negSucc n => simp [encode, decode, decodeParts_encodeMagnitude, Int.negSucc_eq]

/-- A concrete inhabitant of the former abstract codec interface. -/
def codec : NumberCodec := ⟨decode, encode, decode_encode⟩

theorem encode_nat_small {n : Nat} (positive : 0 < n) (small : n < 128) :
    encode n = [UInt8.ofNat n] := by
  cases n with
  | zero => omega
  | succ n => simp [encode, encodeMagnitude, encodeMagnitudeFuel, small]

theorem encode_nat_byte {n : Nat} (large : 128 ≤ n) (small : n < 256) :
    encode n = [UInt8.ofNat n, 0] := by
  cases n with
  | zero => omega
  | succ n =>
    change encodeMagnitudeFuel (n + 2) false (n + 1) = [UInt8.ofNat (n + 1), 0]
    simp [encodeMagnitudeFuel, show ¬ n + 1 < 128 by omega, Nat.div_eq_of_lt small]

/-- Canonical encoding is used only when the selected verification policy asks
for it. Consensus numeric reads still enforce the four-byte operand bound. -/
def read (requireMinimal : Bool) (bytes : Bytes) : Option Int :=
  if bytes.length ≤ 4 ∧ (requireMinimal = false ∨ encode (decode bytes) = bytes)
  then some (decode bytes) else none

theorem read_sound {minimal : Bool} {bytes : Bytes} {n : Int}
    (h : read minimal bytes = some n) : Small bytes ∧ decode bytes = n := by
  unfold read at h
  split at h
  · rename_i valid
    exact ⟨valid.1, Option.some.inj h⟩
  · contradiction

theorem magnitude_bound {bytes : Bytes} (small : bytes.length ≤ 4) :
    (decodeParts bytes).1 ≤ 2147483647 := by
  rcases bytes with _ | ⟨a, bytes⟩
  · decide
  have ha : a.toNat < 256 := a.toNat_lt_size
  rcases bytes with _ | ⟨b, bytes⟩
  · simp only [decodeParts]; omega
  have hb : b.toNat < 256 := b.toNat_lt_size
  rcases bytes with _ | ⟨c, bytes⟩
  · simp only [decodeParts]; change a.toNat + 256 * (b.toNat % 128) ≤ _; omega
  have hc : c.toNat < 256 := c.toNat_lt_size
  rcases bytes with _ | ⟨d, bytes⟩
  · simp only [decodeParts]
    change a.toNat + 256 * (b.toNat + 256 * (c.toNat % 128)) ≤ _
    omega
  have hd : d.toNat < 256 := d.toNat_lt_size
  simp only [List.length_cons] at small
  have empty : bytes = [] := List.length_eq_zero_iff.mp (by omega)
  subst bytes
  simp only [decodeParts]
  change a.toNat + 256 * (b.toNat + 256 * (c.toNat + 256 * (d.toNat % 128))) ≤ _
  omega

theorem decode_bound {bytes : Bytes} (small : Small bytes) :
    -2147483647 ≤ decode bytes ∧ decode bytes ≤ 2147483647 := by
  have bound := magnitude_bound small
  cases parts : decodeParts bytes with
  | mk n sign =>
    rw [parts] at bound
    cases sign <;> simp only [decode, parts, Bool.false_eq_true, ite_false, ite_true] <;> omega

end PQSBImprove.ScriptNum
