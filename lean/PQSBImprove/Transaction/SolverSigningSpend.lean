/- Raw source-serialized spending after locally rechecked solver reports.
The exact successful host/signing return supplies the final integer fields
and witness; the solver's claimed candidate, order, coverage and cryptography
are never trusted. The source serializer alone produces the returned bytes.
This proves finite mathematical control flow, not subprocess/decimal parsing,
foreign runtime, search termination or authentic ledger state. -/
import PQSBImprove.Transaction.SourceSpend
import PQSBImprove.Generator.SolverSigning

namespace PQSBImprove.Transaction.SolverSigningSpend
open Selection Encoding Curve Segwit Generator KeyMaterial UniqueSigning

def finalInput (input : SourceSerialization.Input) (fields : SolverIngress.Fields)
    (wire : List Bytes) : SourceSerialization.Input :=
  {input with sequence := fields.sequence, witness := wire}

theorem final_input_fits (input : SourceSerialization.Input) (fields : SolverIngress.Fields)
    (wire : List Bytes) (inputFits : input.Fits) (fieldsFit : fields.Fits) :
    (finalInput input fields wire).Fits :=
  ⟨inputFits.1, inputFits.2.1, fieldsFit.1, inputFits.2.2.2⟩

/-- The source callback always uses input zero, as does this same
single-input transaction context reconstructed by serialization. -/
def baseContext (version : Int) (input : SourceSerialization.Input)
    (output : SourceSerialization.Output) (locktime : Int) (amount : UInt64) : SolverIngress.Base :=
  ⟨HonestSerialization.context (SourceSerialization.word32 version) input.toRaw.toSighash
    output.toRaw (SourceSerialization.word32 locktime) amount, rfl⟩

theorem fields_context (version : Int) (input : SourceSerialization.Input)
    (output : SourceSerialization.Output) (locktime : Int) (amount : UInt64)
    (fields : SolverIngress.Fields) (wire : List Bytes) :
    fields.context (baseContext version input output locktime amount) =
      HonestSerialization.context (SourceSerialization.word32 version)
        (finalInput input fields wire).toRaw.toSighash output.toRaw
        (SourceSerialization.word32 fields.locktime) amount := rfl

variable (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    (version : Int) (input : SourceSerialization.Input) (output : SourceSerialization.Output) (locktime : Int)
    (coins : UtxoSet) (coin : Coin)

local notation "pool" => referencePool Hash.scriptHash (ReferenceKeys.references cells offsets)
local notation "base" => baseContext version input output locktime coin.output.value
local notation "initial" => SolverIngress.Fields.mk input.sequence locktime

/-- The returned witness is attached to the original input with the exact
host-written integers. Source serialization retains all width failures. -/
def bytes (first level : Nat) (reports : List SolverIngress.Report)
    (fuel secret : Nat) (oldLeft : Option Nat) : Option Bytes :=
  let actual := SolverSigning.run cells offsets base first level reports initial fuel secret oldLeft
  actual.witness.data >>= fun signed => SourceSerialization.serialize true
    (SourceHonestSerialization.single version (finalInput input actual.fields signed.wire)
      output actual.fields.locktime)

attribute [local irreducible] SolverSigning.run SourceIntegerSign.publicKey verifyNative

/-- Actual host/signing success supplies every byte needed for accepted
source serialization. Initial report truth is not a theorem hypothesis. -/
theorem complete (first : Nat) {level : Nat} (supported : level ∈ [55, 56, 57, 58])
    (reports : List SolverIngress.Report) (fuel secret : Nat) (oldLeft : Option Nat)
    (signed : SourceSigning.Signed) (range : 0 < secret ∧ secret < scalarOrder)
    (returned : (SolverSigning.run cells offsets base first level reports initial fuel secret oldLeft).witness.data = some signed)
    (versionFits : SourceSerialization.Signed 4 version)
    (inputFits : input.Fits) (outputFits : output.Fits) (emptySig : input.scriptSig = [])
    (outputBound : output.script.length ≤ 42) (found : lookup input.toRaw.previous coins = some coin)
    (locking : (SourceIntegerSign.publicKey secret).map
      (fun key => p2wsh Hash.sha256 (fullBytes pool level key.bytes)) = some coin.output.script) :
    let actual := SolverSigning.run cells offsets base first level reports initial fuel secret oldLeft
    ∃ (key : PublicKey) (raw : Bytes), SourceIntegerSign.publicKey secret = some key ∧
      actual.fields.Fits ∧
      SourceSerialization.serialize true
        (SourceHonestSerialization.single version (finalInput input actual.fields signed.wire)
          output actual.fields.locktime) = some raw ∧
      verifyConcrete pool level key.bytes raw 0 coins = true ∧
      verifyGenerated pool level key.bytes raw 0 coins = true := by
  dsimp only
  let actual := SolverSigning.run cells offsets base first level reports initial fuel secret oldLeft
  obtain ⟨key, computed, keyLength, fieldsFit, built, native⟩ := SolverSigning.complete cells offsets base first supported
    reports initial fuel secret oldLeft signed range returned
  have locked : coin.output.script = p2wsh Hash.sha256 (fullBytes pool level key.bytes) := by
    rw [computed, Option.map_some] at locking
    exact (Option.some.inj locking).symm
  obtain ⟨nonempty, count, items⟩ := SourceSpend.wire_bounds (ReferenceKeys.references cells offsets)
    (fun index => (signed.values index).2) signed.frames signed.ordinary (fullBytes pool level key.bytes)
    oldLeft signed.wire _ built native
  have finalFits := final_input_fits input actual.fields signed.wire inputFits fieldsFit
  have serialized := SourceHonestSerialization.serialize_eq version (finalInput input actual.fields signed.wire)
    output actual.fields.locktime versionFits fieldsFit.2 finalFits outputFits
    (SourceHonestSerialization.witness_fits signed.wire count items) emptySig nonempty
  let raw := (HonestSerialization.transaction (SourceSerialization.word32 version)
    (finalInput input actual.fields signed.wire).toRaw.toSighash output.toRaw
    (SourceSerialization.word32 actual.fields.locktime) signed.wire).bytes
  have equality := SourceHonestSerialization.verify_eq Hash.sha256 Hash.scriptHash Hash.hash256 pool level key.bytes
    version (finalInput input actual.fields signed.wire) output actual.fields.locktime
    versionFits fieldsFit.2 finalFits outputFits emptySig nonempty count items
    outputBound coins coin found locked serialized
  rw [fields_context version input output locktime coin.output.value actual.fields signed.wire] at native
  have concrete : verifyConcrete pool level key.bytes raw 0 coins = true := equality.trans native
  refine ⟨key, raw, computed, fieldsFit, serialized, concrete, ?_⟩
  rw [verifyGenerated_eq_concrete pool supported key.bytes (by omega)]
  exact concrete

/-- One successful endpoint result implies both local raw checks without
trusting reports or supplying intermediate host/signing/packing successes. -/
theorem bytes_sound (first : Nat) {level : Nat} (supported : level ∈ [55, 56, 57, 58])
    (reports : List SolverIngress.Report) (fuel secret : Nat) (oldLeft : Option Nat)
    {raw : Bytes} (range : 0 < secret ∧ secret < scalarOrder)
    (returned : bytes cells offsets version input output locktime coin first level reports fuel secret oldLeft = some raw)
    (versionFits : SourceSerialization.Signed 4 version)
    (inputFits : input.Fits) (outputFits : output.Fits) (emptySig : input.scriptSig = [])
    (outputBound : output.script.length ≤ 42) (found : lookup input.toRaw.previous coins = some coin)
    (locking : (SourceIntegerSign.publicKey secret).map
      (fun key => p2wsh Hash.sha256 (fullBytes pool level key.bytes)) = some coin.output.script) :
    ∃ key : PublicKey, SourceIntegerSign.publicKey secret = some key ∧
      verifyConcrete pool level key.bytes raw 0 coins = true ∧
      verifyGenerated pool level key.bytes raw 0 coins = true := by
  unfold bytes at returned
  cases signedEq : (SolverSigning.run cells offsets base first level reports initial fuel secret oldLeft).witness.data with
  | none => simp only [signedEq, bind, Option.bind] at returned; cases returned
  | some signed =>
      simp only [signedEq, bind, Option.bind] at returned
      obtain ⟨key, actualRaw, computed, _, serialized, concrete, generated⟩ :=
        complete cells offsets version input output locktime coins coin first supported reports fuel secret oldLeft
          signed range signedEq versionFits inputFits outputFits emptySig outputBound found locking
      have same := Option.some.inj (serialized.symm.trans returned)
      subst raw
      exact ⟨key, computed, concrete, generated⟩

end PQSBImprove.Transaction.SolverSigningSpend
