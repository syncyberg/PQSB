/- Actual raw bytes from the copied-prefix streaming signer. The returned
source-visible state and wire are serialized directly; the auxiliary saved
SHA states are not transaction data. Exact equality with the existing source
endpoint preserves both success and failure before proving local acceptance.

This is finite mathematical source execution and checked serialization.
Initial integers use the existing reference context representation; no
CPython/hashlib/compiler correspondence, termination or ledger claim is made. -/
import PQSBImprove.Transaction.SourceSigningSpend
import PQSBImprove.Generator.StreamingNonceSearch

namespace PQSBImprove.Transaction.StreamingSigningSpend
open Selection Encoding Curve Segwit Generator KeyMaterial UniqueSigning

variable (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    (version : Int) (input : SourceSerialization.Input) (output : SourceSerialization.Output) (locktime : Int)
    (coins : UtxoSet) (coin : Coin)

local notation "pool" => referencePool Hash.scriptHash (ReferenceKeys.references cells offsets)
local notation "base" => HonestSerialization.context (SourceSerialization.word32 version)
  input.toRaw.toSighash output.toRaw (SourceSerialization.word32 locktime) coin.output.value

/-- Run the actual streaming search and source witness body, then attach
its exact returned wire and final nonce fields to the original source input.
No verifier is called and no saved compression state is serialized. -/
def bytes (first : Nat) (strict : Fin 8) (limit : Option Nat)
    (fuel secret : Nat) (oldLeft : Option Nat) : Option Bytes :=
  let streamed := StreamingNonceSearch.signing cells offsets base first strict limit fuel secret oldLeft
  let actual := streamed.1
  actual.witness.data >>= fun signed => SourceSerialization.serialize true
    (SourceHonestSerialization.single version (SourceSigningSpend.finalInput input actual.state signed.wire)
      output (actual.state.locktime.toNat : Int))

/-- Public byte output is exactly preserved for every return path. The
only projection removes the internal SHA cache; all source-visible fields,
witness bytes and failure information used by serialization are retained. -/
theorem bytes_eq (first : Nat) (strict : Fin 8) (limit : Option Nat)
    (fuel secret : Nat) (oldLeft : Option Nat) :
    bytes cells offsets version input output locktime coin first strict limit fuel secret oldLeft =
      SourceSigningSpend.bytes cells offsets version input output locktime coin first strict limit fuel secret oldLeft := by
  unfold bytes SourceSigningSpend.bytes
  dsimp only
  rw [StreamingNonceSearch.signing_eq]

/-- A single successful streamed byte output passes both local raw
verifiers for the same supplied coin. The key, mutable nonce, frames,
ordinary signature, first tag plan and serializer successes are derived. -/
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
  apply SourceSigningSpend.bytes_sound cells offsets version input output locktime coins coin supported
    strict limit fuel secret oldLeft range _ versionFits inputFits outputFits emptySig outputBound found locking
  rwa [bytes_eq] at returned

end PQSBImprove.Transaction.StreamingSigningSpend
