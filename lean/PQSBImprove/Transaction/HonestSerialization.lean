/- Canonical serialization and preparation of the one-input/one-output
honest spending shape. The signed context is derived from the same fields
and actual UTXO lookup. Witness sizes derive the raw-byte limit; no parser
success, prepared context or independent coin amount is assumed. This is
a local transaction reference path, not full ledger/consensus validity. -/
import PQSBImprove.Generator.WitnessResources
import PQSBImprove.Transaction.Spend

namespace PQSBImprove.Transaction.HonestSerialization
open Selection Sighash Segwit Generator

def transaction (version : UInt32) (input : Sighash.Input) (output : Sighash.Output)
    (locktime : UInt32) (wire : List Bytes) : RawTransaction :=
  ⟨version, [⟨input.previous, [], input.sequence⟩], [output], [wire], locktime, true⟩

def context (version : UInt32) (input : Sighash.Input) (output : Sighash.Output)
    (locktime : UInt32) (amount : UInt64) : Sighash.Context :=
  ⟨⟨version, [input], [output], locktime⟩, ⟨0, by change 0 < 1; decide⟩, amount⟩

theorem sighash_eq (version : UInt32) (input : Sighash.Input) (output : Sighash.Output)
    (locktime : UInt32) (wire : List Bytes) (amount : UInt64) :
    (transaction version input output locktime wire).toSighash =
      (context version input output locktime amount).tx := rfl

theorem compact_width_le (value : Nat) : compactWidth value ≤ 9 := by
  unfold compactWidth
  split <;> (try omega)
  split <;> (try omega)
  split <;> omega

theorem scripts_length_le (wire : List Bytes) (maximum : Nat)
    (bounded : ∀ item ∈ wire, item.length ≤ maximum) :
    (wire.flatMap serializedScript).length ≤ wire.length * (9 + maximum) := by
  induction wire with
  | nil => simp
  | cons item rest ih =>
      have first := bounded item (by simp)
      have tail := ih (fun part member => bounded part (by simp [member]))
      have width := compact_width_le item.length
      simp only [List.flatMap_cons, List.length_append, serializedScript, compactSize_length,
        List.length_cons, Nat.add_mul, Nat.one_mul] at *
      omega

theorem wire_length_le (wire : List Bytes) (count maximum : Nat)
    (length : wire.length ≤ count) (bounded : ∀ item ∈ wire, item.length ≤ maximum) :
    (witnessBytes wire).length ≤ 9 + count * (9 + maximum) := by
  have payload := scripts_length_le wire maximum bounded
  have width := compact_width_le wire.length
  have countBound := Nat.mul_le_mul_right (9 + maximum) length
  simp only [witnessBytes, vectorBytes, List.length_append, compactSize_length]
  omega

theorem wellFormed (version : UInt32) (input : Sighash.Input) (output : Sighash.Output)
    (locktime : UInt32) (wire : List Bytes) (outputBound : output.script.length ≤ 42)
    (nonempty : wire ≠ []) (count : wire.length ≤ 45)
    (items : ∀ item ∈ wire, item.length ≤ 10000) :
    (transaction version input output locktime wire).WellFormed := by
  unfold RawTransaction.WellFormed transaction
  dsimp only
  refine ⟨by simp, by change 1 < 2 ^ 64; decide +kernel,
    by change 1 < 2 ^ 64; decide +kernel, ?_, ?_, rfl, ?_, ?_⟩
  · intro item member
    have same := List.mem_singleton.mp member
    subst item
    change 0 < 2 ^ 64
    decide +kernel
  · intro item member
    have same := List.mem_singleton.mp member
    subst item
    omega
  · intro witness member
    have same := List.mem_singleton.mp member
    subst witness
    refine ⟨by omega, ?_⟩
    intro item member
    have bound := items item member
    omega
  · exact ⟨fun _ => ⟨wire, by simp, nonempty⟩, fun _ => rfl⟩

/-- Even the coarse45-by10000 witness bound is below the spending reader's
four-million-byte cap, including every CompactSize and transaction field. -/
theorem bytes_bound (version : UInt32) (input : Sighash.Input) (output : Sighash.Output)
    (locktime : UInt32) (wire : List Bytes) (outputBound : output.script.length ≤ 42)
    (count : wire.length ≤ 45) (items : ∀ item ∈ wire, item.length ≤ 10000) :
    (transaction version input output locktime wire).bytes.length ≤ 4000000 := by
  have witnessBound := wire_length_le wire 45 10000 count items
  have outputWidth := compact_width_le output.script.length
  simp only [transaction, RawTransaction.bytes, RawTransaction.bodyBytes, vectorBytes,
    List.length_append, littleEndian_length, List.length_cons, List.length_nil,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, Input.bytes,
    Outpoint.bytes_length, serializedScript, compactSize_length,
    Sighash.Output.bytes_length, ite_true]
  norm_num [compactWidth] at outputWidth ⊢
  omega

/-- The source witness assembly satisfies all canonical reader limits. -/
theorem assembled_wire (frames : Fin 8 → Frame) (numbers : Fin 8 → Nat)
    (tags : Fin 3 → Bytes) (ordinary script : Bytes)
    (bounded : Resources.ItemsBounded (WitnessAssembly.stack frames numbers tags ordinary))
    (scriptBound : script.length ≤ 10000) :
    WitnessAssembly.wire frames numbers tags ordinary script ≠ [] ∧
      (WitnessAssembly.wire frames numbers tags ordinary script).length ≤ 45 ∧
      ∀ item ∈ WitnessAssembly.wire frames numbers tags ordinary script, item.length ≤ 10000 := by
  have length := WitnessAssembly.wire_length frames numbers tags ordinary script
  refine ⟨by intro empty; rw [empty] at length; contradiction, length.le, ?_⟩
  intro item member
  rw [WitnessAssembly.wire_eq] at member
  rcases List.mem_append.mp member with present | last
  · have small := bounded item (List.mem_reverse.mp present)
    omega
  · simpa only [List.mem_singleton.mp last] using scriptBound

/-- Executable parsing and UTXO resolution produce exactly the context
whose amount belongs to the actually found coin. -/
theorem prepared (version : UInt32) (input : Sighash.Input) (output : Sighash.Output)
    (locktime : UInt32) (wire : List Bytes) (outputBound : output.script.length ≤ 42)
    (nonempty : wire ≠ []) (count : wire.length ≤ 45)
    (items : ∀ item ∈ wire, item.length ≤ 10000) (coins : UtxoSet) (coin : Coin)
    (found : lookup input.previous coins = some coin) :
    ∃ result : Prepared (transaction version input output locktime wire).bytes 0 coins,
      prepare (transaction version input output locktime wire).bytes 0 coins = some result ∧
      result.context = context version input output locktime coin.output.value ∧
      result.input.scriptSig = [] ∧ result.wire = wire ∧ result.output = coin.output := by
  let tx := transaction version input output locktime wire
  have valid := wellFormed version input output locktime wire outputBound nonempty count items
  have decoded := decode_bytes tx valid
  have size := bytes_bound version input output locktime wire outputBound count items
  let resolved : Resolved tx.toSighash 0 coins :=
    ⟨by change 0 < 1; decide, coin, (lookup_sound found).1, (lookup_sound found).2⟩
  have resolution : resolve tx.toSighash 0 coins = some resolved := by
    unfold resolve
    split
    next indexed =>
      split
      next missing =>
        have known : lookup tx.toSighash.inputs[0].previous coins = some coin := found
        have impossible := missing.symm.trans known
        cases impossible
      next actual actualFound =>
        have same : actual = coin := Option.some.inj (actualFound.symm.trans found)
        subst actual
        rfl
    next absent => exact False.elim (absent (by change 0 < 1; decide))
  refine ⟨⟨tx, decoded, resolved, size⟩, ?_, rfl, rfl, rfl, rfl⟩
  change prepare tx.bytes 0 coins = some ⟨tx, decoded, resolved, size⟩
  unfold prepare
  split
  next bounded =>
    split
    next missing =>
      have impossible := missing.symm.trans decoded
      cases impossible
    next actual actualFound =>
      have same : actual = tx := Option.some.inj (actualFound.symm.trans decoded)
      subst actual
      rw [resolution]
  next absent => exact False.elim (absent size)

/-- Raw-byte verification now has exactly the native witness Boolean at
the actual coin-derived signed context. Neither acceptance nor a parser
round-trip is assumed in this equality. -/
theorem verify_eq (sha256 : Hash256) (hash160 : Bool → Bytes → Fin 20 → UInt8) (hash256 : Hash256)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (version : UInt32) (input : Sighash.Input) (output : Sighash.Output)
    (locktime : UInt32) (wire : List Bytes) (outputBound : output.script.length ≤ 42)
    (nonempty : wire ≠ []) (count : wire.length ≤ 45)
    (items : ∀ item ∈ wire, item.length ≤ 10000) (coins : UtxoSet) (coin : Coin)
    (found : lookup input.previous coins = some coin)
    (locking : coin.output.script = p2wsh sha256 (fullBytes pool first pub)) :
    verifyPQSB sha256 hash160 hash256 pool first pub
      (transaction version input output locktime wire).bytes 0 coins =
      verifyNative sha256
        (Curve.environment hash160 hash256 (context version input output locktime coin.output.value)).backend.crypto
        [] (p2wsh sha256 (fullBytes pool first pub)) wire := by
  obtain ⟨result, foundResult, contextEq, emptySig, wireEq, outputEq⟩ :=
    prepared version input output locktime wire outputBound nonempty count items coins coin found
  simp only [verifyPQSB, foundResult, outputEq, locking, contextEq, emptySig, wireEq,
    decide_true, Bool.true_and]

theorem native_wire_eq (sha256 : Hash256) (crypto : Crypto) (pool : Bytecode.CommitmentPool)
    (first : Nat) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (frames : Fin 8 → Frame) (numbers : Fin 8 → Nat) (tags : Fin 3 → Bytes) (ordinary : Bytes)
    (bounded : Resources.ItemsBounded (WitnessAssembly.stack frames numbers tags ordinary)) :
    verifyNative sha256 crypto [] (p2wsh sha256 (fullBytes pool first pub))
      (WitnessAssembly.wire frames numbers tags ordinary (fullBytes pool first pub)) =
      accepts crypto (fullBytes pool first pub) (WitnessAssembly.stack frames numbers tags ordinary) := by
  have checks := WitnessResources.native_checks sha256 pool first pub pubFits _ bounded
  simp only [verifyNative, WitnessAssembly.split_wire, checks, decide_true, Bool.true_and]

/-- The actual serialized source witness reaches the same Script Boolean;
all raw parsing, lengths, P2WSH and UTXO-context obligations are discharged. -/
theorem verify_assembled_eq (sha256 : Hash256) (hash160 : Bool → Bytes → Fin 20 → UInt8) (hash256 : Hash256)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (version : UInt32) (input : Sighash.Input) (output : Sighash.Output)
    (locktime : UInt32) (outputBound : output.script.length ≤ 42)
    (frames : Fin 8 → Frame) (numbers : Fin 8 → Nat) (tags : Fin 3 → Bytes) (ordinary : Bytes)
    (bounded : Resources.ItemsBounded (WitnessAssembly.stack frames numbers tags ordinary))
    (coins : UtxoSet) (coin : Coin) (found : lookup input.previous coins = some coin)
    (locking : coin.output.script = p2wsh sha256 (fullBytes pool first pub)) :
    verifyPQSB sha256 hash160 hash256 pool first pub
      (transaction version input output locktime
        (WitnessAssembly.wire frames numbers tags ordinary (fullBytes pool first pub))).bytes 0 coins =
      accepts (Curve.environment hash160 hash256 (context version input output locktime coin.output.value)).backend.crypto
        (fullBytes pool first pub) (WitnessAssembly.stack frames numbers tags ordinary) := by
  have wire := assembled_wire frames numbers tags ordinary (fullBytes pool first pub) bounded
    (Sighash.fullBytes_length_lt pool first pub pubFits).le
  rw [verify_eq sha256 hash160 hash256 pool first pub version input output locktime _ outputBound
    wire.1 wire.2.1 wire.2.2 coins coin found locking]
  exact native_wire_eq sha256 _ pool first pub pubFits frames numbers tags ordinary bounded

end PQSBImprove.Transaction.HonestSerialization
