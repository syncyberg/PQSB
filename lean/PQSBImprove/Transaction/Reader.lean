/- Byte readers with canonical CompactSize and exact residual bytes. -/
module
public import PQSBImprove.Sighash.BIP143

@[expose] public section
namespace PQSBImprove.Transaction
open Selection Sighash

abbrev Reader (α : Type) := Bytes → Option (α × Bytes)

def readBytes (count : Nat) : Reader Bytes := fun raw =>
  if count ≤ raw.length then some (raw.take count, raw.drop count) else none

def readNat (width : Nat) : Reader Nat := fun raw => do
  let (bytes, rest) ← readBytes width raw
  return (readLittleEndian bytes, rest)

def read32 : Reader UInt32 := fun raw => do
  let (value, rest) ← readNat 4 raw
  return (UInt32.ofNat value, rest)

def read64 : Reader UInt64 := fun raw => do
  let (value, rest) ← readNat 8 raw
  return (UInt64.ofNat value, rest)

def readHash : Reader (Fin 32 → UInt8) := fun raw => do
  let (bytes, rest) ← readBytes 32 raw
  return (fun i => bytes[i.val]?.getD 0, rest)

/-- Reserialization checks the canonical form and the uint64 domain, including
the value encoded after the 0xfd/0xfe/0xff prefixes. -/
def readCompact : Reader Nat := fun raw => do
  let (value, rest) ← readCompactSize raw
  if value < 2 ^ 64 ∧ raw = compactSize value ++ rest then
    return (value, rest)
  else none

def readScript : Reader Bytes := fun raw => do
  let (count, rest) ← readCompact raw
  readBytes count rest

def readList (reader : Reader α) : Nat → Reader (List α)
  | 0 => fun raw => some ([], raw)
  | count + 1 => fun raw => do
      let (value, rest) ← reader raw
      let (values, tail) ← readList reader count rest
      return (value :: values, tail)

def readVector (reader : Reader α) : Reader (List α) := fun raw => do
  let (count, rest) ← readCompact raw
  readList reader count rest

theorem readBytes_sound {count : Nat} {raw bytes rest : Bytes}
    (read : readBytes count raw = some (bytes, rest)) :
    bytes.length = count ∧ raw = bytes ++ rest := by
  unfold readBytes at read
  split at read
  next bounded =>
    cases Option.some.inj read
    exact ⟨List.length_take_of_le bounded, (List.take_append_drop count raw).symm⟩
  next => contradiction

theorem readBytes_append (bytes rest : Bytes) :
    readBytes bytes.length (bytes ++ rest) = some (bytes, rest) := by
  simp [readBytes]

theorem readCompact_sound {raw rest : Bytes} {value : Nat}
    (read : readCompact raw = some (value, rest)) :
    value < 2 ^ 64 ∧ raw = compactSize value ++ rest := by
  unfold readCompact at read
  cases parsed : readCompactSize raw with
  | none => simp [parsed] at read
  | some pair =>
    rcases pair with ⟨found, tail⟩
    simp only [parsed, bind, Option.bind, pure] at read
    split at read
    next valid => cases Option.some.inj read; exact valid
    next => contradiction

theorem readCompact_append (value : Nat) (rest : Bytes) (fits : value < 2 ^ 64) :
    readCompact (compactSize value ++ rest) = some (value, rest) := by
  simp only [readCompact, readCompactSize_append value rest fits]
  simp only [bind, Option.bind, pure, fits, and_self, ite_true]

theorem readList_length {reader : Reader α} {count : Nat} {raw rest : Bytes} {values : List α}
    (read : readList reader count raw = some (values, rest)) : values.length = count := by
  induction count generalizing raw values with
  | zero =>
    simp only [readList, Option.some.injEq, Prod.mk.injEq] at read
    rcases read with ⟨rfl, rfl⟩
    rfl
  | succ count ih =>
    simp only [readList] at read
    cases first : reader raw with
    | none => simp [first] at read
    | some pair =>
      rcases pair with ⟨value, tail⟩
      simp only [first, bind, Option.bind, pure] at read
      cases remaining : readList reader count tail with
      | none => simp [remaining] at read
      | some pair =>
        rcases pair with ⟨found, tail'⟩
        simp [remaining] at read
        rcases read with ⟨rfl, rfl⟩
        simp [ih remaining]

theorem readList_sound {reader : Reader α} {encode : α → Bytes}
    (sound : ∀ {raw value rest}, reader raw = some (value, rest) → raw = encode value ++ rest)
    {count : Nat} {raw rest : Bytes} {values : List α}
    (read : readList reader count raw = some (values, rest)) :
    raw = values.flatMap encode ++ rest := by
  induction count generalizing raw values with
  | zero =>
    simp only [readList, Option.some.injEq, Prod.mk.injEq] at read
    rcases read with ⟨rfl, rfl⟩
    rfl
  | succ count ih =>
    simp only [readList] at read
    cases first : reader raw with
    | none => simp [first] at read
    | some pair =>
      rcases pair with ⟨value, tail⟩
      simp only [first, bind, Option.bind, pure] at read
      cases remaining : readList reader count tail with
      | none => simp [remaining] at read
      | some pair =>
        rcases pair with ⟨found, tail'⟩
        simp [remaining] at read
        rcases read with ⟨rfl, rfl⟩
        rw [sound first, ih remaining]
        simp [List.append_assoc]

theorem readNat_append (width value : Nat) (rest : Bytes) (fits : value < 256 ^ width) :
    readNat width (littleEndian width value ++ rest) = some (value, rest) := by
  simp [readNat, readBytes, readLittleEndian_encode width value fits]

theorem read32_append (value : UInt32) (rest : Bytes) :
    read32 (littleEndian 4 value.toNat ++ rest) = some (value, rest) := by
  have fits : value.toNat < 256 ^ 4 := by simpa using value.toNat_lt
  simp [read32, readNat_append 4 value.toNat rest fits]

theorem read64_append (value : UInt64) (rest : Bytes) :
    read64 (littleEndian 8 value.toNat ++ rest) = some (value, rest) := by
  have fits : value.toNat < 256 ^ 8 := by simpa using value.toNat_lt
  simp [read64, readNat_append 8 value.toNat rest fits]

theorem readHash_append (hash : Fin 32 → UInt8) (rest : Bytes) :
    readHash (List.ofFn hash ++ rest) = some (hash, rest) := by
  have read := readBytes_append (List.ofFn hash) rest
  simp only [List.length_ofFn] at read
  have recovered : (fun i : Fin 32 => (List.ofFn hash)[i.val]?.getD 0) = hash := by
    funext i
    simp only [List.getElem?_ofFn, i.isLt, dite_true, Option.getD_some]
  simp only [readHash, read, bind, Option.bind, pure, recovered]

theorem readScript_append (script rest : Bytes) (fits : script.length < 2 ^ 64) :
    readScript (serializedScript script ++ rest) = some (script, rest) := by
  simp only [serializedScript, List.append_assoc, readScript,
    readCompact_append script.length (script ++ rest) fits]
  simpa only [bind, Option.bind, pure] using readBytes_append script rest

theorem readList_append (reader : Reader α) (encode : α → Bytes) (values : List α)
    (complete : ∀ value ∈ values, ∀ rest, reader (encode value ++ rest) = some (value, rest))
    (rest : Bytes) :
    readList reader values.length (values.flatMap encode ++ rest) = some (values, rest) := by
  induction values with
  | nil => rfl
  | cons value values ih =>
    simp only [List.length_cons, List.flatMap_cons, List.append_assoc, readList,
      complete value (by simp), bind, Option.bind, pure]
    rw [ih (fun value member => complete value (by simp [member]))]

theorem readVector_append (reader : Reader α) (encode : α → Bytes) (values : List α)
    (countFits : values.length < 2 ^ 64)
    (complete : ∀ value ∈ values, ∀ rest, reader (encode value ++ rest) = some (value, rest))
    (rest : Bytes) :
    readVector reader (compactSize values.length ++ values.flatMap encode ++ rest) =
      some (values, rest) := by
  simp only [List.append_assoc, readVector,
    readCompact_append values.length (values.flatMap encode ++ rest) countFits, bind, Option.bind]
  exact readList_append reader encode values complete rest

end PQSBImprove.Transaction
