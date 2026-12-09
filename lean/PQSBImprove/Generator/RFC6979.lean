/- Reference semantics for pinned qsb2/ecc.py:178-196. Every HMAC key and
value is exactly 32 bytes. Initialization, candidate draws and rejected-draw
updates retain their source order. A finite prefix is not a termination
claim for the unbounded Python loop. HMAC/hashlib and native curve-runtime
extraction, and any randomness property, remain separate obligations. -/
import PQSBImprove.ECDSA.Sign
import PQSBImprove.Generator.ReferenceKeys
import PQSBImprove.Hash.Algorithms

namespace PQSBImprove.Generator.RFC6979
open Selection Encoding

abbrev Digest := Fin 32 → UInt8
abbrev Mac := Digest → Bytes → Digest

/-- RFC6979 uses only 32-byte HMAC keys. Their SHA-256 block padding never
uses HMAC's separate long-key hashing branch. -/
def keyBlock (key : Digest) : Bytes := List.ofFn key ++ List.replicate 32 0

def padBlock (key : Digest) (pad : UInt8) : Bytes :=
  (keyBlock key).map (fun byte => byte ^^^ pad)

def hmacSha256 (key : Digest) (message : Bytes) : Digest :=
  Hash.sha256 (padBlock key 0x5c ++ List.ofFn (Hash.sha256 (padBlock key 0x36 ++ message)))

@[simp] theorem keyBlock_length (key : Digest) : (keyBlock key).length = 64 := by
  simp [keyBlock]

@[simp] theorem padBlock_length (key : Digest) (pad : UInt8) : (padBlock key pad).length = 64 := by
  simp [padBlock]

/-- Concrete inner and outer SHA message lengths; no host HMAC is invoked. -/
theorem hmac_message_lengths (key : Digest) (message : Bytes) :
    (padBlock key 0x36 ++ message).length = 64 + message.length ∧
    (padBlock key 0x5c ++ List.ofFn (Hash.sha256 (padBlock key 0x36 ++ message))).length = 96 := by
  simp

structure State where
  key : Digest
  value : Digest

def initial : State := ⟨fun _ => 0, fun _ => 1⟩

/-- The source encodes `key` and `z % N`, not an unreduced digest. The secret
range below guarantees that the first encoding does not truncate. -/
def seed (secret message : Nat) : Bytes :=
  ReferenceKeys.bigEndian 32 secret ++ ReferenceKeys.bigEndian 32 (message % scalarOrder)

@[simp] theorem seed_length (secret message : Nat) : (seed secret message).length = 64 := by
  simp [seed]

theorem seed_values (secret message : Nat) (secretBound : secret < scalarOrder) :
    unsigned ((seed secret message).take 32) = secret ∧
      unsigned ((seed secret message).drop 32) = message % scalarOrder := by
  have orderBound : scalarOrder < 256 ^ 32 := by decide +kernel
  have parts (left right : Bytes) (size : left.length = 32) :
      (left ++ right).take 32 = left ∧ (left ++ right).drop 32 = right := by
    rw [← size]
    simp
  have split := parts (ReferenceKeys.bigEndian 32 secret)
    (ReferenceKeys.bigEndian 32 (message % scalarOrder)) (ReferenceKeys.bigEndian_length _ _)
  change unsigned ((ReferenceKeys.bigEndian 32 secret ++ ReferenceKeys.bigEndian 32 (message % scalarOrder)).take 32) = secret ∧
    unsigned ((ReferenceKeys.bigEndian 32 secret ++ ReferenceKeys.bigEndian 32 (message % scalarOrder)).drop 32) = message % scalarOrder
  rw [split.1, split.2]
  exact ⟨ReferenceKeys.bigEndian_value _ _ (secretBound.trans orderBound),
    ReferenceKeys.bigEndian_value _ _ ((Nat.mod_lt _ (by decide +kernel)).trans orderBound)⟩

/-- One of the two initialization rounds. The value update uses the NEW key
and the OLD value, exactly as the two assignments on each source line. -/
def mix (mac : Mac) (marker : UInt8) (bytes : Bytes) (state : State) : State :=
  let key := mac state.key (List.ofFn state.value ++ [marker] ++ bytes)
  ⟨key, mac key (List.ofFn state.value)⟩

def seeded (mac : Mac) (secret message : Nat) : State :=
  mix mac 1 (seed secret message) (mix mac 0 (seed secret message) initial)

theorem initialization_inputs (secret message : Nat) (state : State) (marker : UInt8) :
    (List.ofFn state.value ++ [marker] ++ seed secret message).length = 97 ∧
      (List.ofFn state.value).length = 32 := by simp

/-- The top of each source-loop iteration updates V once, with K unchanged. -/
def draw (mac : Mac) (state : State) : State :=
  ⟨state.key, mac state.key (List.ofFn state.value)⟩

def candidate (mac : Mac) (state : State) : Nat := unsigned (List.ofFn (draw mac state).value)

def Valid (nonce : Nat) : Prop := 0 < nonce ∧ nonce < scalarOrder
instance (nonce : Nat) : Decidable (Valid nonce) := inferInstanceAs (Decidable (0 < nonce ∧ nonce < scalarOrder))

/-- This update follows a rejected draw. Both messages contain the drawn V;
the second update uses the newly computed K. -/
def reject (mac : Mac) (drawn : State) : State :=
  let key := mac drawn.key (List.ofFn drawn.value ++ [0])
  ⟨key, mac key (List.ofFn drawn.value)⟩

def next (mac : Mac) (state : State) : State := reject mac (draw mac state)

theorem rejection_inputs (state : State) :
    (List.ofFn state.value ++ [0]).length = 33 ∧ (List.ofFn state.value).length = 32 := by simp

theorem candidate_bound (mac : Mac) (state : State) : candidate mac state < 2 ^ 256 := by
  have bounded := unsigned_lt (List.ofFn (draw mac state).value)
  simpa only [candidate, List.length_ofFn, pow256, Nat.reduceMul] using bounded

/-- Exact finite successful paths of the source while-loop. The index counts
rejected candidates, so the accepted candidate is the first valid draw. -/
inductive Returns (mac : Mac) : State → Nat → Nat → Prop
  | now (state : State) (valid : Valid (candidate mac state)) :
      Returns mac state 0 (candidate mac state)
  | later (state : State) (rejected : ¬ Valid (candidate mac state))
      {skipped nonce : Nat} (rest : Returns mac (next mac state) skipped nonce) :
      Returns mac state (skipped + 1) nonce

/-- A finite candidate-draw prefix. None means only that this prefix had
no successful draw; it does not assert divergence of the unbounded loop. -/
def search (mac : Mac) : Nat → State → Option Nat
  | 0, _ => none
  | fuel + 1, state =>
      let nonce := candidate mac state
      if Valid nonce then some nonce else search mac fuel (next mac state)

theorem returns_valid {mac : Mac} {state : State} {skipped nonce : Nat}
    (returned : Returns mac state skipped nonce) : Valid nonce := by
  induction returned with
  | now _ valid => exact valid
  | later _ _ _ ih => exact ih

/-- Every success has exactly the specified state sequence, with only
invalid earlier candidates. Conversely any such finite path is executed. -/
theorem search_eq_some_iff (mac : Mac) (fuel : Nat) (state : State) (nonce : Nat) :
    search mac fuel state = some nonce ↔
      ∃ skipped, skipped < fuel ∧ Returns mac state skipped nonce := by
  induction fuel generalizing state with
  | zero => simp [search]
  | succ fuel ih =>
    rw [search]
    by_cases valid : Valid (candidate mac state)
    · rw [ite_eq_left valid]
      constructor
      · intro same
        cases Option.some.inj same
        exact ⟨0, by omega, Returns.now state valid⟩
      · rintro ⟨skipped, _, returned⟩
        cases returned with
        | now => rfl
        | later _ rejected => exact False.elim (rejected valid)
    · rw [ite_eq_right valid, ih]
      constructor
      · rintro ⟨skipped, bounded, returned⟩
        exact ⟨skipped + 1, by omega, Returns.later state valid returned⟩
      · rintro ⟨skipped, bounded, returned⟩
        cases returned with
        | now _ accepted => exact False.elim (valid accepted)
        | @later _ _ prior _ rest => exact ⟨prior, by omega, rest⟩

theorem search_valid {mac : Mac} {fuel : Nat} {state : State} {nonce : Nat}
    (returned : search mac fuel state = some nonce) : Valid nonce := by
  obtain ⟨_, _, path⟩ := (search_eq_some_iff _ _ _ _).mp returned
  exact returns_valid path

theorem search_stable {mac : Mac} {fuel more : Nat} {state : State} {nonce : Nat}
    (bounded : fuel ≤ more) (returned : search mac fuel state = some nonce) :
    search mac more state = some nonce := by
  obtain ⟨skipped, before, path⟩ := (search_eq_some_iff _ _ _ _).mp returned
  exact (search_eq_some_iff _ _ _ _).mpr ⟨skipped, before.trans_le bounded, path⟩

/-- The returned scalar cannot depend on how much additional loop fuel is
offered after its successful finite path. -/
theorem returns_unique {mac : Mac} {state : State} {left right nonce other : Nat}
    (first : Returns mac state left nonce) (second : Returns mac state right other) : nonce = other := by
  have a := (search_eq_some_iff mac (max left right + 1) state nonce).mpr
    ⟨left, by omega, first⟩
  have b := (search_eq_some_iff mac (max left right + 1) state other).mpr
    ⟨right, by omega, second⟩
  exact Option.some.inj (a.symm.trans b)

def sign (mac : Mac) (fuel secret message : Nat) : Option (Nat × Nat) := do
  let nonce ← search mac fuel (seeded mac secret message)
  ECDSA.signWithNonce secret message nonce

/-- Successful initialization/search/signing produces the exact scalar
pair accepted by concrete secp verification, for any supplied MAC function.
Consequently this statement needs no pseudorandomness assumption. -/
theorem sign_correct (mac : Mac) (fuel secret message : Nat)
    (secretRange : 0 < secret ∧ secret < scalarOrder)
    {r s : Nat} (returned : sign mac fuel secret message = some (r, s)) :
    0 < r ∧ r < scalarOrder ∧ 0 < s ∧ s < scalarOrder ∧
      Curve.verify ((secret : ZMod scalarOrder) • Curve.generator) message r s = true := by
  unfold sign at returned
  cases found : search mac fuel (seeded mac secret message) with
  | none =>
    rw [found] at returned
    change none = some (r, s) at returned
    contradiction
  | some nonce =>
    rw [found] at returned
    exact ECDSA.signWithNonce_correct secret message nonce secretRange (search_valid found) returned

def concreteSign (fuel secret message : Nat) : Option (Nat × Nat) := sign hmacSha256 fuel secret message

theorem concreteSign_correct (fuel secret message : Nat)
    (secretRange : 0 < secret ∧ secret < scalarOrder)
    {r s : Nat} (returned : concreteSign fuel secret message = some (r, s)) :
    0 < r ∧ r < scalarOrder ∧ 0 < s ∧ s < scalarOrder ∧
      Curve.verify ((secret : ZMod scalarOrder) • Curve.generator) message r s = true :=
  sign_correct hmacSha256 fuel secret message secretRange returned

end PQSBImprove.Generator.RFC6979
