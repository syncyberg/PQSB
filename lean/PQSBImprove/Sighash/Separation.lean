/- Exact BIP143 input separation for the nine contexts of the fixed program.
Distinct preimages do not imply distinct digests or random-oracle independence. -/
module
public import PQSBImprove.Segwit.CountingBridge
public import PQSBImprove.Sighash.Bounds

@[expose] public section
namespace PQSBImprove.Sighash
open Selection Segwit

theorem compactWidth_mono : Monotone compactWidth := by
  intro left right ordered
  unfold compactWidth
  split_ifs <;> omega

theorem scriptLength_of_preimage_eq {hash hash' : Hash256} {context context' : Context}
    {script script' : Bytes} {hashType hashType' : UInt8}
    (same : preimage hash context script hashType = preimage hash' context' script' hashType') :
    script.length = script'.length := by
  have length := congrArg List.length same
  rw [preimage_length, preimage_length] at length
  rcases lt_trichotomy script.length script'.length with shorter | same | longer
  · have width := compactWidth_mono (Nat.le_of_lt shorter)
    omega
  · exact same
  · have width := compactWidth_mono (Nat.le_of_lt longer)
    omega

/-- ScriptCode is recoverable even if the two transactions, hash functions and
hash-type bytes differ. No cryptographic injectivity is assumed. -/
theorem scriptCode_of_preimage_eq {hash hash' : Hash256} {context context' : Context}
    {script script' : Bytes} {hashType hashType' : UInt8}
    (same : preimage hash context script hashType = preimage hash' context' script' hashType') :
    script = script' := by
  have size := scriptLength_of_preimage_eq same
  have bytes := congrArg (fun message : Bytes =>
    (message.drop (104 + compactWidth script.length)).take script.length) same
  rw [preimage_script, size, preimage_script] at bytes
  exact bytes

theorem preimage_eq_iff (hash : Hash256) (context : Context) (script script' : Bytes)
    (hashType hashType' : UInt8) :
    preimage hash context script hashType = preimage hash context script' hashType' ↔
      script = script' ∧ hashType = hashType' := by
  constructor
  · intro same
    exact ⟨scriptCode_of_preimage_eq same, hashType_of_preimage_eq same⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Every later gate has the same fifteen-byte encoding. Its two trailing
CHECKSIGVERIFY instructions belong to the post-separator context. -/
theorem encoded_gate59_length : (encode (gateCode 59)).length = 15 := by decide +kernel

theorem encoded_repeated_gates_length (count : Nat) :
    (encode (gatesCode (List.replicate count 59))).length = 15 * count := by
  induction count with
  | zero => rfl
  | succ count ih =>
    simp only [List.replicate_succ, gatesCode, List.flatMap_cons, encode_append,
      List.length_append] at *
    rw [encoded_gate59_length, ih]
    omega

theorem limits_drop_positive (first index : Nat) (positive : 0 < index) :
    (limits first).drop index = List.replicate (8 - index) 59 := by
  cases index with
  | zero => omega
  | succ index =>
    have offset : 8 - (index + 1) = 7 - index := by omega
    simp only [limits, List.drop_succ_cons, List.drop_replicate, offset]

/-- The original full script followed by the eight executed separator suffixes. -/
def actualGateContext (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (index : Fin 9) : Bytes :=
  gateContextAt (limits first) (fullBytes pool first pub) (encode (finalCode pub)) index.val

theorem actualGateContext_zero (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) :
    actualGateContext pool first pub 0 = fullBytes pool first pub := rfl

theorem actualGateContext_length (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (index : Fin 9) (positive : 0 < index.val) :
    (actualGateContext pool first pub index).length = pub.length + 4 + 15 * (8 - index.val) := by
  simp only [actualGateContext, gateContextAt, show index.val ≠ 0 by omega, ↓reduceIte,
    limits_drop_positive first index.val positive, afterContext, List.length_append,
    List.length_cons, List.length_nil, encoded_repeated_gates_length, finalCode_length]
  omega

theorem fullBytes_length_lower (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) :
    2373 + pub.length ≤ (fullBytes pool first pub).length := by
  have loading := encoded_digests_length (Bytecode.poolBytes pool).reverse
    (fun item member => Bytecode.poolBytes_digest pool item (by simpa using member))
  rw [List.length_reverse, Bytecode.poolBytes_length] at loading
  simp only [fullBytes, program, loadedOps, tailCode, encode_append, List.length_append,
    finalCode_length]
  omega

theorem actualGateContext_length_strictAnti (pool : Bytecode.CommitmentPool) (first : Nat)
    (pub : Bytes) : StrictAnti (fun index : Fin 9 => (actualGateContext pool first pub index).length) := by
  intro left right ordered
  change (actualGateContext pool first pub right).length <
    (actualGateContext pool first pub left).length
  have rightPositive : 0 < right.val := by change left.val < right.val at ordered; omega
  rw [actualGateContext_length pool first pub right rightPositive]
  by_cases zero : left.val = 0
  · have leftZero : left = 0 := Fin.ext zero
    subst left
    rw [actualGateContext_zero]
    have bound := fullBytes_length_lower pool first pub
    omega
  · rw [actualGateContext_length pool first pub left (by omega)]
    have leftBound := left.isLt
    have rightBound := right.isLt
    change left.val < right.val at ordered
    omega

theorem actualGateContext_injective (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) :
    Function.Injective (actualGateContext pool first pub) := by
  intro left right same
  apply (actualGateContext_length_strictAnti pool first pub).injective
  exact congrArg List.length same

def actualGatePreimage (hash : Hash256) (transaction : Context)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (index : Fin 9) (hashType : UInt8) : Bytes :=
  preimage hash transaction (actualGateContext pool first pub index) hashType

/-- The exact nine ALL inputs corresponding to `canonicalGateMessages`, before
SHA256d and scalar reduction. No distributional property is asserted. -/
def canonicalGatePreimages (hash : Hash256) (transaction : Context)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) : Fin 9 → Bytes :=
  fun index => actualGatePreimage hash transaction pool first pub index 1

/-- Distinct contexts and distinct original hash-type bytes give disjoint
BIP143 byte inputs, even when the component hash functions or transactions vary. -/
theorem actualGatePreimage_eq_indices {hash hash' : Hash256} {transaction transaction' : Context}
    {pool : Bytecode.CommitmentPool} {first : Nat} {pub : Bytes}
    {left right : Fin 9} {hashType hashType' : UInt8}
    (same : actualGatePreimage hash transaction pool first pub left hashType =
      actualGatePreimage hash' transaction' pool first pub right hashType') :
    left = right ∧ hashType = hashType' := by
  exact ⟨actualGateContext_injective pool first pub (scriptCode_of_preimage_eq same),
    hashType_of_preimage_eq same⟩

theorem actualGatePreimage_eq_iff (hash : Hash256) (transaction : Context)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (left right : Fin 9) (hashType hashType' : UInt8) :
    actualGatePreimage hash transaction pool first pub left hashType =
      actualGatePreimage hash transaction pool first pub right hashType' ↔
        left = right ∧ hashType = hashType' := by
  constructor
  · exact actualGatePreimage_eq_indices
  · rintro ⟨rfl, rfl⟩
    rfl

theorem actualGatePreimage_injective (hash : Hash256) (transaction : Context)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) :
    Function.Injective (fun request : Fin 9 × UInt8 =>
      actualGatePreimage hash transaction pool first pub request.1 request.2) := by
  intro left right same
  obtain ⟨index, hashType⟩ := actualGatePreimage_eq_indices same
  exact Prod.ext index hashType

theorem canonicalGatePreimages_injective (hash : Hash256) (transaction : Context)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) :
    Function.Injective (canonicalGatePreimages hash transaction pool first pub) := by
  intro left right same
  exact (actualGatePreimage_eq_indices same).1

theorem canonicalGatePreimages_pairwise (hash : Hash256) (transaction : Context)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) :
    Pairwise (fun left right : Fin 9 =>
      canonicalGatePreimages hash transaction pool first pub left ≠
        canonicalGatePreimages hash transaction pool first pub right) := by
  intro left right different same
  exact different (canonicalGatePreimages_injective hash transaction pool first pub same)

theorem canonicalGatePreimages_ne_other {hash hash' : Hash256}
    {transaction transaction' : Context} (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (left right : Fin 9) {hashType : UInt8} (other : hashType ≠ 1) :
    canonicalGatePreimages hash transaction pool first pub left ≠
      actualGatePreimage hash' transaction' pool first pub right hashType := by
  intro same
  exact other (actualGatePreimage_eq_indices same).2.symm

end PQSBImprove.Sighash
