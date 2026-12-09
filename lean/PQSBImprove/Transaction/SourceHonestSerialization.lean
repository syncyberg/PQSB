/- The actual single-input source object, with witness attached to that
input, reaches the existing honest raw serialization path. Its flag and
witness-array arrangement are derived from the source serializer. Integer
field widths and decoded display-txid length remain explicit source domains;
hex/struct runtime and ledger validity are separate. -/
import PQSBImprove.Transaction.SourceSerialization
import PQSBImprove.Transaction.HonestSerialization

namespace PQSBImprove.Transaction.SourceHonestSerialization
open Selection Sighash Segwit

/-- One input and one output, exactly as held by the source Tx object. -/
def single (version : Int) (input : SourceSerialization.Input) (output : SourceSerialization.Output) (locktime : Int) : SourceSerialization.Tx :=
  ⟨version, [input], [output], locktime⟩

theorem flag (version : Int) (input : SourceSerialization.Input) (output : SourceSerialization.Output) (locktime : Int)
    (nonempty : input.witness ≠ []) : SourceSerialization.witnessFlag true (single version input output locktime) = true := by
  apply (SourceSerialization.witnessFlag_iff _ _).mpr
  exact ⟨rfl, input, by simp [single], nonempty⟩

/-- Automatic source witness mode produces exactly one witness vector,
with the same input outpoint/sequence and signed-field bit representations. -/
theorem raw_eq (version : Int) (input : SourceSerialization.Input) (output : SourceSerialization.Output) (locktime : Int)
    (emptySig : input.scriptSig = []) (nonempty : input.witness ≠ []) :
    SourceSerialization.toRaw true (single version input output locktime) =
      HonestSerialization.transaction (SourceSerialization.word32 version) input.toRaw.toSighash output.toRaw
        (SourceSerialization.word32 locktime) input.witness := by
  have marked := flag version input output locktime nonempty
  dsimp only [single] at marked
  simp only [SourceSerialization.toRaw, marked, ite_true, single, List.map_cons, List.map_nil,
    HonestSerialization.transaction, SourceSerialization.Input.toRaw, Transaction.Input.toSighash, emptySig]

theorem fits (version : Int) (input : SourceSerialization.Input) (output : SourceSerialization.Output) (locktime : Int)
    (versionFits : SourceSerialization.Signed 4 version) (locktimeFits : SourceSerialization.Unsigned 4 locktime)
    (inputFits : input.Fits) (outputFits : output.Fits) (witnessFits : SourceSerialization.WitnessFits input.witness) :
    SourceSerialization.Fits true (single version input output locktime) := by
  refine ⟨versionFits, locktimeFits, by change 1 < 2 ^ 64; decide +kernel,
    by change 1 < 2 ^ 64; decide +kernel, ?_, ?_, ?_⟩
  · intro actual member
    have same : actual = input := List.mem_singleton.mp member
    simpa only [same] using inputFits
  · intro actual member
    have same : actual = output := List.mem_singleton.mp member
    simpa only [same] using outputFits
  · intro _ actual member
    have same : actual = input := List.mem_singleton.mp member
    simpa only [same] using witnessFits

/-- No RawTransaction arrangement or successful parse is assumed. The
literal source object serializer yields the exact prior honest wire bytes. -/
theorem serialize_eq (version : Int) (input : SourceSerialization.Input) (output : SourceSerialization.Output) (locktime : Int)
    (versionFits : SourceSerialization.Signed 4 version) (locktimeFits : SourceSerialization.Unsigned 4 locktime)
    (inputFits : input.Fits) (outputFits : output.Fits) (witnessFits : SourceSerialization.WitnessFits input.witness)
    (emptySig : input.scriptSig = []) (nonempty : input.witness ≠ []) :
    SourceSerialization.serialize true (single version input output locktime) =
      some (HonestSerialization.transaction (SourceSerialization.word32 version) input.toRaw.toSighash output.toRaw
        (SourceSerialization.word32 locktime) input.witness).bytes := by
  rw [SourceSerialization.serialize_eq _ _ (fits _ _ _ _ versionFits locktimeFits inputFits outputFits witnessFits),
    raw_eq _ _ _ _ emptySig nonempty]

/-- Actual source bytes decode to the same input-owned witness and fields. -/
theorem decode_eq (version : Int) (input : SourceSerialization.Input) (output : SourceSerialization.Output) (locktime : Int)
    (versionFits : SourceSerialization.Signed 4 version) (locktimeFits : SourceSerialization.Unsigned 4 locktime)
    (inputFits : input.Fits) (outputFits : output.Fits) (witnessFits : SourceSerialization.WitnessFits input.witness)
    (emptySig : input.scriptSig = []) (nonempty : input.witness ≠ [])
    {bytes : Bytes} (serialized : SourceSerialization.serialize true (single version input output locktime) = some bytes) :
    decode bytes = some (HonestSerialization.transaction (SourceSerialization.word32 version) input.toRaw.toSighash
      output.toRaw (SourceSerialization.word32 locktime) input.witness) := by
  have decoded := SourceSerialization.decode_source true (single version input output locktime)
    (fits _ _ _ _ versionFits locktimeFits inputFits outputFits witnessFits) (by simp [single]) serialized
  rw [raw_eq _ _ _ _ emptySig nonempty] at decoded
  exact decoded

/-- The honest witness's actual stack limits discharge source uint64 vector
lengths. This is independent of nonce search or signature generation. -/
theorem witness_fits (wire : List Bytes) (count : wire.length ≤ 45)
    (items : ∀ item ∈ wire, item.length ≤ 10000) : SourceSerialization.WitnessFits wire := by
  refine ⟨by omega, ?_⟩
  intro item member
  have bound := items item member
  omega

/-- Actual source serialization feeds exactly the existing UTXO-bound raw
verifier equality; no assumed source field layout or decoding premise remains. -/
theorem verify_eq (sha256 : Hash256) (hash160 : Bool → Bytes → Fin 20 → UInt8) (hash256 : Hash256)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (version : Int) (input : SourceSerialization.Input) (output : SourceSerialization.Output) (locktime : Int)
    (versionFits : SourceSerialization.Signed 4 version) (locktimeFits : SourceSerialization.Unsigned 4 locktime)
    (inputFits : input.Fits) (outputFits : output.Fits)
    (emptySig : input.scriptSig = []) (nonempty : input.witness ≠ [])
    (count : input.witness.length ≤ 45) (items : ∀ item ∈ input.witness, item.length ≤ 10000)
    (outputBound : output.script.length ≤ 42)
    (coins : UtxoSet) (coin : Coin) (found : lookup input.toRaw.previous coins = some coin)
    (locking : coin.output.script = p2wsh sha256 (fullBytes pool first pub))
    {bytes : Bytes} (serialized : SourceSerialization.serialize true (single version input output locktime) = some bytes) :
    verifyPQSB sha256 hash160 hash256 pool first pub bytes 0 coins =
      verifyNative sha256
        (Curve.environment hash160 hash256
          (HonestSerialization.context (SourceSerialization.word32 version) input.toRaw.toSighash output.toRaw
            (SourceSerialization.word32 locktime) coin.output.value)).backend.crypto
        [] (p2wsh sha256 (fullBytes pool first pub)) input.witness := by
  have encoded := serialize_eq version input output locktime versionFits locktimeFits inputFits outputFits
    (witness_fits input.witness count items) emptySig nonempty
  have same := Option.some.inj (encoded.symm.trans serialized)
  rw [← same]
  exact HonestSerialization.verify_eq sha256 hash160 hash256 pool first pub _ _ _ _ _ outputBound
    nonempty count items coins coin found locking

end PQSBImprove.Transaction.SourceHonestSerialization
