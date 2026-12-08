/- Kernel-checked parsing of the fixed selection prefix. -/
module
public import PQSBImprove.BytecodeSoundness

@[expose] public section
namespace PQSBImprove.Bytecode
open Selection

/-- The exact certified byte prefix, through the second CHECKSIGVERIFY. -/
def prefixBytes (limit : Nat) : Bytes :=
  sourceSelectionBytes ++ List.replicate 51 0x6d ++
    [0x78, 0x53, 0x79, 0xad, 0x53, 0x79, 0x82, 1, UInt8.ofNat limit, 0x88, 0x78, 0xad]

/-- The literal encoder is deliberately restricted to the template's one-byte
magnitudes. It is not a general Script-number compiler. -/
def Encodable : Op → Prop
  | .push n => n < 256
  | _ => True

instance (op : Op) : Decidable (Encodable op) := by
  cases op <;> unfold Encodable <;> infer_instance

theorem decodeOne_encoded (op : Op) (valid : Encodable op) (tail : Bytes) :
    decodeOne (encodeOp op ++ tail) = some (liftOp op, tail) := by
  cases op with
  | push n =>
    change n < 256 at valid
    by_cases zero : n = 0
    · subst n; simp [encodeOp, encodeLiteral, decodeOne, liftOp, ScriptNum.encode]
    have positive : 0 < n := by omega
    by_cases short : n ≤ 16
    · have upper : 80 + n < 256 := by omega
      have lower : 81 ≤ 80 + n := by omega
      have upper96 : 80 + n ≤ 96 := by omega
      simp [encodeOp, encodeLiteral, zero, short, decodeOne, UInt8.toNat_ofNat',
        Nat.mod_eq_of_lt upper, lower, upper96, liftOp,
        show ¬ 80 + n ≤ 75 by omega]
    · by_cases small : n < 128
      · simp [encodeOp, encodeLiteral, zero, short, small, decodeOne, liftOp,
          ScriptNum.encode_nat_small positive small]
      · simp [encodeOp, encodeLiteral, zero, short, small, decodeOne, liftOp,
          ScriptNum.encode_nat_byte (by omega : 128 ≤ n) valid]
  | hash mode => cases mode <;> simp [encodeOp, decodeOne, liftOp]
  | roll | pick | dup2 | dup3 | sub | abs | equal | over | size | check | drop2 =>
    simp [encodeOp, decodeOne, liftOp]

theorem decodeFuel_step {bytes rest : Bytes} {instruction : Instruction}
    (first : decodeOne bytes = some (instruction, rest)) (fuel : Nat) :
    decodeFuel (fuel + 1) bytes = (decodeFuel fuel rest).map (instruction :: ·) := by
  cases bytes with
  | nil => simp [decodeOne] at first
  | cons byte bytes => simp [decodeFuel, first, Option.map_eq_bind]

theorem decodeFuel_encoded (ops : List Op) (valid : ∀ op ∈ ops, Encodable op)
    (fuel : Nat) (tail : Bytes) :
    decodeFuel (ops.length + fuel) (ops.flatMap encodeOp ++ tail) =
      (decodeFuel fuel tail).map (fun rest => ops.map liftOp ++ rest) := by
  induction ops with
  | nil => simp
  | cons op ops ih =>
    have first := decodeOne_encoded op (valid op (by simp)) (ops.flatMap encodeOp ++ tail)
    have remaining : ∀ op ∈ ops, Encodable op := fun op h => valid op (by simp [h])
    simp only [List.length_cons, Nat.succ_add, List.flatMap_cons, List.append_assoc]
    rw [decodeFuel_step first, ih remaining]
    cases decodeFuel fuel tail <;> simp

theorem encoded_length (ops : List Op) : ops.length ≤ (ops.flatMap encodeOp).length := by
  induction ops with
  | nil => simp
  | cons op ops ih =>
    have positive : 0 < (encodeOp op).length := by
      cases op with
      | push n => simp only [encodeOp, encodeLiteral]; split <;> (try split) <;> (try split) <;> simp
      | hash mode => cases mode <;> simp [encodeOp]
      | _ => simp [encodeOp]
    simp only [List.length_cons, List.flatMap_cons, List.length_append]
    omega

theorem decode_encoded (ops : List Op) (valid : ∀ op ∈ ops, Encodable op) :
    decode (ops.flatMap encodeOp) = some (ops.map liftOp) := by
  unfold decode
  have fuel : (ops.flatMap encodeOp).length = ops.length + ((ops.flatMap encodeOp).length - ops.length) := by
    have := encoded_length ops
    omega
  rw [fuel]
  simpa [decodeFuel] using decodeFuel_encoded ops valid ((ops.flatMap encodeOp).length - ops.length) []

theorem prefix_encoded {limit : Nat} (supported : limit ∈ [55, 56, 57, 58]) :
    (checkedPrefix limit).flatMap encodeOp = prefixBytes limit := by
  simp only [checkedPrefix, List.flatMap_append, source_selection_matches, source_cleanup_matches,
    source_first_gate_matches limit supported, prefixBytes]

theorem prefix_encodable {limit : Nat} (supported : limit ∈ [55, 56, 57, 58]) :
    ∀ op ∈ checkedPrefix limit, Encodable op := by
  have valid : (checkedPrefix limit).all (fun op => decide (Encodable op)) = true := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at supported
    rcases supported with rfl | rfl | rfl | rfl <;> decide +kernel
  simpa using List.all_eq_true.mp valid

theorem decode_prefix : ∀ limit ∈ [55, 56, 57, 58],
    decode (prefixBytes limit) = some ((checkedPrefix limit).map liftOp) := by
  intro limit supported
  rw [← prefix_encoded supported]
  exact decode_encoded _ (prefix_encodable supported)

/-- Concrete byte execution refines the unchanged upstream pool model.
The abstract codec premise is gone; remaining crypto and pool premises are explicit. -/
theorem prefix_bytes_to_depth_model (crypto : Crypto)
    (keyLength : ∀ signature pub, crypto.verify signature pub = true → KeyLength pub)
    (hashSize : ∀ mode b, Digest (crypto.hash mode b))
    {limit : Nat} (supported : limit ∈ [55, 56, 57, 58])
    {pool witness output : Stack}
    (accepted : execute crypto (prefixBytes limit) (pool ++ witness) = some output)
    (poolSize : pool.length = 113) (digests : ∀ b ∈ pool, Digest b) :
    ∃ w es ts rest, PQSB.tagPoolRunDepth pool w = some (es, ts, rest) := by
  have run : run crypto ((checkedPrefix limit).map liftOp) (pool ++ witness) = some output := by
    rw [execute_eq_run crypto _ (decode_prefix limit supported)] at accepted
    exact accepted
  exact checked_prefix_to_depth_model (run_lift_sound crypto keyLength run) poolSize digests hashSize

end PQSBImprove.Bytecode
