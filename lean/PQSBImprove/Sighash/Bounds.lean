/- CompactSize domains for serialized outputs and the fixed PQSB script contexts. -/
module
public import PQSBImprove.Sighash.BIP143

@[expose] public section
namespace PQSBImprove.Sighash
open Selection

/-- The length domain required by transaction-output CompactSize encodings.
Consensus validity and resource checks are separate from this serialization fact. -/
def Transaction.Serializable (tx : Transaction) : Prop :=
  ∀ output ∈ tx.outputs, output.script.length < 2 ^ 64

theorem Output.script_recover (output : Output) (fits : output.script.length < 2 ^ 64) :
    readCompactSize (output.bytes.drop 8) = some (output.script.length, output.script) := by
  simpa [Output.bytes] using serializedScript_recover output.script fits

theorem Output.value_recover (output : Output) :
    readLittleEndian (output.bytes.take 8) = output.value.toNat := by
  have fits : output.value.toNat < 256 ^ 8 := by
    have bound := output.value.toNat_lt
    norm_num at *
    exact bound
  simpa [Output.bytes] using readLittleEndian_encode 8 output.value.toNat fits

theorem Transaction.output_recover (tx : Transaction) (serializable : tx.Serializable)
    (output : Output) (member : output ∈ tx.outputs) :
    readCompactSize (output.bytes.drop 8) = some (output.script.length, output.script) :=
  output.script_recover (serializable output member)

theorem Transaction.output_fields (tx : Transaction) (serializable : tx.Serializable)
    (output : Output) (member : output ∈ tx.outputs) :
    readLittleEndian (output.bytes.take 8) = output.value.toNat ∧
      readCompactSize (output.bytes.drop 8) = some (output.script.length, output.script) :=
  ⟨output.value_recover, tx.output_recover serializable output member⟩

theorem primitive_length_le (op : Op) : (encodeOp op).length ≤ 3 := by
  cases op with
  | push n =>
    simp only [encodeOp, encodeLiteral]
    split <;> simp_all
    split <;> simp_all
    split <;> simp_all
  | hash mode => cases mode <;> decide
  | _ => decide

theorem encoded_ops_length_le (ops : List Op) :
    (Segwit.encode (ops.map Segwit.Instruction.op)).length ≤ 3 * ops.length := by
  induction ops with
  | nil => simp [Segwit.encode]
  | cons op ops ih =>
    have head := primitive_length_le op
    simp only [List.map_cons, Segwit.encode, List.flatMap_cons, List.length_append,
      Segwit.encodeInstruction, List.length_cons] at *
    omega

theorem encoded_digests_length (pool : Stack) (digests : ∀ item ∈ pool, Digest item) :
    (Segwit.encode (pool.map Segwit.Instruction.data)).length = 21 * pool.length := by
  induction pool with
  | nil => simp [Segwit.encode]
  | cons item pool ih =>
    have head : item.length = 20 := digests item (by simp)
    have rest : ∀ item ∈ pool, Digest item := fun item member => digests item (by simp [member])
    have length := ih rest
    simp only [List.map_cons, Segwit.encode, List.flatMap_cons, List.length_append,
      Segwit.encodeInstruction, List.length_cons] at *
    omega

theorem gate_length_le (limit : Nat) : (Segwit.encode (Segwit.gateCode limit)).length ≤ 36 := by
  have bound := encoded_ops_length_le (firstGateCode limit)
  have count : (firstGateCode limit).length = 11 := rfl
  rw [count] at bound
  simp only [Segwit.gateCode, Segwit.encode_append, List.length_append]
  have post : (Segwit.encode [.separator, .op .check, .op .check]).length = 3 := rfl
  rw [post]
  omega

theorem gates_length_le (limits : List Nat) :
    (Segwit.encode (Segwit.gatesCode limits)).length ≤ 36 * limits.length := by
  induction limits with
  | nil => simp [Segwit.gatesCode, Segwit.encode]
  | cons limit limits ih =>
    have first := gate_length_le limit
    simp only [Segwit.gatesCode, List.flatMap_cons, Segwit.encode_append, List.length_append,
      List.length_cons] at *
    omega

theorem finalCode_length (pub : Bytes) : (Segwit.encode (Segwit.finalCode pub)).length = pub.length + 2 := by
  simp [Segwit.finalCode, Segwit.encode, Segwit.encodeInstruction]

/-- This finite bound is derived from the construction, not assumed from a
transaction's acceptance by an external implementation. -/
theorem fullBytes_length_lt (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (pubSize : pub.length ≤ 75) : (Segwit.fullBytes pool first pub).length < 10000 := by
  have loading := encoded_digests_length (Bytecode.poolBytes pool).reverse
    (fun item member => Bytecode.poolBytes_digest pool item (by simpa using member))
  rw [List.length_reverse, Bytecode.poolBytes_length] at loading
  have selection := encoded_ops_length_le Segwit.selectionOps
  have count : Segwit.selectionOps.length ≤ 1000 := by decide +kernel
  have gates := gates_length_le (Segwit.limits first)
  have countGates : (Segwit.limits first).length = 8 := by simp [Segwit.limits]
  rw [countGates] at gates
  have final := finalCode_length pub
  simp only [Segwit.fullBytes, Segwit.program, Segwit.loadedOps, Segwit.tailCode,
    Segwit.encode_append, List.length_append]
  omega

theorem fullBytes_compactSize_domain (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (pubSize : pub.length ≤ 75) : (Segwit.fullBytes pool first pub).length < 2 ^ 64 := by
  have bound := fullBytes_length_lt pool first pub pubSize
  norm_num
  omega

theorem afterContext_length_lt (remaining : List Nat) (pub : Bytes)
    (count : remaining.length ≤ 8) (pubSize : pub.length ≤ 75) :
    (Segwit.afterContext remaining (Segwit.encode (Segwit.finalCode pub))).length < 10000 := by
  have gates := gates_length_le remaining
  have final := finalCode_length pub
  simp only [Segwit.afterContext, List.length_append, List.length_cons, List.length_nil]
  omega

theorem afterContext_compactSize_domain (remaining : List Nat) (pub : Bytes)
    (count : remaining.length ≤ 8) (pubSize : pub.length ≤ 75) :
    (Segwit.afterContext remaining (Segwit.encode (Segwit.finalCode pub))).length < 2 ^ 64 := by
  have bound := afterContext_length_lt remaining pub count pubSize
  norm_num
  omega

theorem finalContext_cons_eq (limit : Nat) (remaining : List Nat) (before tail : Bytes) :
    Segwit.finalContext (limit :: remaining) before tail = Segwit.afterContext [] tail := by
  induction remaining generalizing limit before with
  | nil => rfl
  | cons next remaining ih => exact ih next (Segwit.afterContext (next :: remaining) tail)

theorem finalContext_compactSize_domain (first : Nat) (before pub : Bytes) (pubSize : pub.length ≤ 75) :
    (Segwit.finalContext (Segwit.limits first) before (Segwit.encode (Segwit.finalCode pub))).length < 2 ^ 64 := by
  rw [Segwit.limits, finalContext_cons_eq]
  exact afterContext_compactSize_domain [] pub (by simp) pubSize

theorem fullBytes_serialized_recover (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (pubSize : pub.length ≤ 75) :
    readCompactSize (serializedScript (Segwit.fullBytes pool first pub)) =
      some ((Segwit.fullBytes pool first pub).length, Segwit.fullBytes pool first pub) :=
  serializedScript_recover _ (fullBytes_compactSize_domain pool first pub pubSize)

theorem afterContext_serialized_recover (remaining : List Nat) (pub : Bytes)
    (count : remaining.length ≤ 8) (pubSize : pub.length ≤ 75) :
    let context := Segwit.afterContext remaining (Segwit.encode (Segwit.finalCode pub))
    readCompactSize (serializedScript context) = some (context.length, context) :=
  serializedScript_recover _ (afterContext_compactSize_domain remaining pub count pubSize)

theorem finalContext_serialized_recover (first : Nat) (before pub : Bytes) (pubSize : pub.length ≤ 75) :
    let context := Segwit.finalContext (Segwit.limits first) before (Segwit.encode (Segwit.finalCode pub))
    readCompactSize (serializedScript context) = some (context.length, context) :=
  serializedScript_recover _ (finalContext_compactSize_domain first before pub pubSize)

end PQSBImprove.Sighash
