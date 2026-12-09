/- One successful executable source signing call reaches accepted source
transaction bytes. Its own public key, final mutable fields and exact wire
are used throughout. Checked integer packing and the actual supplied UTXO
remain explicit; no separate search/sign/frame/serialization/check result
is a premise. This is finite mathematical source semantics, not foreign
runtime execution, termination, solver correctness or full ledger validity. -/
import PQSBImprove.Transaction.SourceSpend
import PQSBImprove.Generator.SourceSigning

namespace PQSBImprove.Transaction.SourceSigningSpend
open Selection Encoding Curve Segwit Generator KeyMaterial UniqueSigning

theorem unsigned32 (word : UInt32) : SourceSerialization.Unsigned 4 (word.toNat : Int) := by
  refine ⟨Int.natCast_nonneg _, ?_⟩
  exact_mod_cast word.toNat_lt

theorem word32_roundtrip (word : UInt32) : SourceSerialization.word32 (word.toNat : Int) = word := by
  have fits := unsigned32 word
  simp only [SourceSerialization.word32, SourceSerialization.residue,
    Int.emod_eq_of_lt fits.1 fits.2, Int.toNat_natCast]
  exact UInt32.ofNat_toNat

/-- Only the actual final sequence and witness are written onto the same
source input; the original outpoint and scriptSig are retained. -/
def finalInput (input : SourceSerialization.Input) (state : MutableNonceSearch.State)
    (wire : List Bytes) : SourceSerialization.Input :=
  {input with sequence := (state.sequence.toNat : Int), witness := wire}

theorem final_input_fits (input : SourceSerialization.Input) (state : MutableNonceSearch.State)
    (wire : List Bytes) (fits : input.Fits) : (finalInput input state wire).Fits :=
  ⟨fits.1, fits.2.1, unsigned32 state.sequence, fits.2.2.2⟩

/-- Packing the final source integer fields reconstructs exactly the
state used by the source signing call, including the actual coin amount. -/
theorem state_context (version : Int) (input : SourceSerialization.Input)
    (output : SourceSerialization.Output) (locktime : Int) (amount : UInt64)
    (state : MutableNonceSearch.State) (wire : List Bytes) :
    state.apply (HonestSerialization.context (SourceSerialization.word32 version)
      input.toRaw.toSighash output.toRaw (SourceSerialization.word32 locktime) amount) =
      HonestSerialization.context (SourceSerialization.word32 version)
        (finalInput input state wire).toRaw.toSighash output.toRaw
        (SourceSerialization.word32 (state.locktime.toNat : Int)) amount := by
  simp only [MutableNonceSearch.State.apply, Sighash.Context.withNonce, HonestSerialization.context,
    SourceSerialization.Input.toRaw, Transaction.Input.toSighash, finalInput]
  rw [word32_roundtrip, word32_roundtrip]
  rfl

variable (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    (version : Int) (input : SourceSerialization.Input) (output : SourceSerialization.Output) (locktime : Int)
    (coins : UtxoSet) (coin : Coin)

local notation "pool" => referencePool Hash.scriptHash (ReferenceKeys.references cells offsets)
local notation "base" => HonestSerialization.context (SourceSerialization.word32 version)
  input.toRaw.toSighash output.toRaw (SourceSerialization.word32 locktime) coin.output.value

/-- Serialize only a successful source signing result, attaching its exact
wire and actual final nonce fields. The initial context is the reference
word representation; this does not assert Python packing of arbitrary
initial integers. Final field packing is checked by the source serializer. -/
def bytes (first : Nat) (strict : Fin 8) (limit : Option Nat)
    (fuel secret : Nat) (oldLeft : Option Nat) : Option Bytes :=
  let actual := SourceSigning.run cells offsets base first strict limit fuel secret oldLeft
  actual.witness.data >>= fun signed => SourceSerialization.serialize true
    (SourceHonestSerialization.single version (finalInput input actual.state signed.wire)
      output (actual.state.locktime.toNat : Int))

attribute [local irreducible] SourceSigning.run SourceIntegerSign.publicKey verifyNative

/-- A single successful signing execution derives the exact accepted
source serialization. The expected locking script uses the key computed
by that same execution; no separately supplied public-key result is needed. -/
theorem complete {first : Nat} (supported : first ∈ [55, 56, 57, 58])
    (strict : Fin 8) (limit : Option Nat) (fuel secret : Nat) (oldLeft : Option Nat)
    (signed : SourceSigning.Signed) (range : 0 < secret ∧ secret < scalarOrder)
    (returned : (SourceSigning.run cells offsets base first strict limit fuel secret oldLeft).witness.data = some signed)
    (versionFits : SourceSerialization.Signed 4 version)
    (inputFits : input.Fits) (outputFits : output.Fits) (emptySig : input.scriptSig = [])
    (outputBound : output.script.length ≤ 42) (found : lookup input.toRaw.previous coins = some coin)
    (locking : (SourceIntegerSign.publicKey secret).map
      (fun key => p2wsh Hash.sha256 (fullBytes pool first key.bytes)) = some coin.output.script) :
    let actual := SourceSigning.run cells offsets base first strict limit fuel secret oldLeft
    ∃ (key : PublicKey) (raw : Bytes), SourceIntegerSign.publicKey secret = some key ∧
      SourceSerialization.serialize true
        (SourceHonestSerialization.single version (finalInput input actual.state signed.wire)
          output (actual.state.locktime.toNat : Int)) = some raw ∧
      verifyConcrete pool first key.bytes raw 0 coins = true ∧
      verifyGenerated pool first key.bytes raw 0 coins = true := by
  dsimp only
  let actual := SourceSigning.run cells offsets base first strict limit fuel secret oldLeft
  obtain ⟨key, computed, keyLength, built, native⟩ := SourceSigning.complete cells offsets base supported
    strict limit fuel secret oldLeft signed range returned
  have locked : coin.output.script = p2wsh Hash.sha256 (fullBytes pool first key.bytes) := by
    rw [computed, Option.map_some] at locking
    exact (Option.some.inj locking).symm
  obtain ⟨nonempty, count, items⟩ := SourceSpend.wire_bounds (ReferenceKeys.references cells offsets)
    (fun index => (signed.values index).2) signed.frames signed.ordinary (fullBytes pool first key.bytes)
    oldLeft signed.wire _ built native
  have finalFits := final_input_fits input actual.state signed.wire inputFits
  have serialized := SourceHonestSerialization.serialize_eq version (finalInput input actual.state signed.wire)
    output (actual.state.locktime.toNat : Int) versionFits (unsigned32 actual.state.locktime)
    finalFits outputFits (SourceHonestSerialization.witness_fits signed.wire count items) emptySig nonempty
  let raw := (HonestSerialization.transaction (SourceSerialization.word32 version)
    (finalInput input actual.state signed.wire).toRaw.toSighash output.toRaw
    (SourceSerialization.word32 (actual.state.locktime.toNat : Int)) signed.wire).bytes
  have equality := SourceHonestSerialization.verify_eq Hash.sha256 Hash.scriptHash Hash.hash256 pool first key.bytes
    version (finalInput input actual.state signed.wire) output (actual.state.locktime.toNat : Int)
    versionFits (unsigned32 actual.state.locktime) finalFits outputFits emptySig nonempty count items
    outputBound coins coin found locked serialized
  rw [state_context version input output locktime coin.output.value actual.state signed.wire] at native
  have concrete : verifyConcrete pool first key.bytes raw 0 coins = true := equality.trans native
  refine ⟨key, raw, computed, serialized, concrete, ?_⟩
  rw [verifyGenerated_eq_concrete pool supported key.bytes (by omega)]
  exact concrete

/-- One successful serialized endpoint result implies both raw checks.
The endpoint never invokes either verifier; it runs signing and packing. -/
theorem bytes_sound {first : Nat} (supported : first ∈ [55, 56, 57, 58])
    (strict : Fin 8) (limit : Option Nat) (fuel secret : Nat) (oldLeft : Option Nat)
    {raw : Bytes} (range : 0 < secret ∧ secret < scalarOrder)
    (returned : bytes cells offsets version input output locktime coin first strict limit fuel secret oldLeft = some raw)
    (versionFits : SourceSerialization.Signed 4 version)
    (inputFits : input.Fits) (outputFits : output.Fits) (emptySig : input.scriptSig = [])
    (outputBound : output.script.length ≤ 42) (found : lookup input.toRaw.previous coins = some coin)
    (locking : (SourceIntegerSign.publicKey secret).map
      (fun key => p2wsh Hash.sha256 (fullBytes pool first key.bytes)) = some coin.output.script) :
    ∃ key : PublicKey, SourceIntegerSign.publicKey secret = some key ∧
      verifyConcrete pool first key.bytes raw 0 coins = true ∧
      verifyGenerated pool first key.bytes raw 0 coins = true := by
  unfold bytes at returned
  cases signedEq : (SourceSigning.run cells offsets base first strict limit fuel secret oldLeft).witness.data with
  | none => simp only [signedEq, bind, Option.bind] at returned; cases returned
  | some signed =>
      simp only [signedEq, bind, Option.bind] at returned
      obtain ⟨key, actualRaw, computed, serialized, concrete, generated⟩ :=
        complete cells offsets version input output locktime coins coin supported strict limit fuel secret oldLeft
          signed range signedEq versionFits inputFits outputFits emptySig outputBound found locking
      have same := Option.some.inj (serialized.symm.trans returned)
      subst raw
      exact ⟨key, computed, concrete, generated⟩

end PQSBImprove.Transaction.SourceSigningSpend
