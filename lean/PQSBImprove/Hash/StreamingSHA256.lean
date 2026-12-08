/- Concrete incremental SHA-256 compression semantics. The stored state
contains eight chaining words, an unfinished byte buffer, and a byte count;
it does not retain or rehash the complete message. Updates compress actual
complete blocks and finalization compresses the actual length padding.

The refinement target is the existing executable SHA256 specification.
No Python object-copy, hashlib backend, compiler, or native-runtime theorem
is asserted here. All standard-domain claims retain the <2^61 byte limit. -/
import PQSBImprove.Hash.Algorithms

namespace PQSBImprove.Hash.StreamingSHA256
open Selection

def chunks (count : Nat) (bytes : Bytes) : List Bytes :=
  (List.replicate count 64).splitLengths bytes

def residual (bytes : Bytes) : Bytes := bytes.drop (bytes.length / 64 * 64)

theorem chunks_add (left right : Nat) (bytes : Bytes) :
    chunks (left + right) bytes = chunks left bytes ++ chunks right (bytes.drop (left * 64)) := by
  induction left generalizing bytes with
  | zero => simp [chunks]
  | succ left ih =>
    simp only [Nat.succ_add, chunks, List.replicate_succ, List.splitLengths_cons, List.cons_append]
    change _ :: chunks (left + right) (bytes.drop 64) =
      _ :: (chunks left (bytes.drop 64) ++ chunks right (bytes.drop ((left + 1) * 64)))
    rw [ih, List.drop_drop]
    simp only [Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem chunks_append (count : Nat) (bytes extra : Bytes) (enough : count * 64 ≤ bytes.length) :
    chunks count (bytes ++ extra) = chunks count bytes := by
  induction count generalizing bytes with
  | zero => rfl
  | succ count ih =>
    have head : 64 ≤ bytes.length := by omega
    simp only [chunks, List.replicate_succ, List.splitLengths_cons]
    rw [List.take_append_of_le_length head, List.drop_append_of_le_length head]
    congr 1
    exact ih (bytes.drop 64) (by simp only [List.length_drop]; omega)

theorem residual_length (bytes : Bytes) : (residual bytes).length = bytes.length % 64 := by
  simp only [residual, List.length_drop]
  omega

theorem residual_short (bytes : Bytes) : (residual bytes).length < 64 := by
  rw [residual_length]
  exact Nat.mod_lt _ (by decide)

/-- Even before padding, every block passed to compression is complete. -/
theorem blocks_full (bytes : Bytes) : ∀ block ∈ blocks bytes, block.length = 64 := by
  have sizes : (blocks bytes).map List.length = List.replicate (bytes.length / 64) 64 := by
    apply List.map_splitLengths_length
    simp only [List.sum_replicate, smul_eq_mul]
    omega
  intro block member
  have present : block.length ∈ (blocks bytes).map List.length := List.mem_map.mpr ⟨block, member, rfl⟩
  rw [sizes] at present
  exact (List.mem_replicate.mp present).2

/-- Complete compression blocks already consumed from the first part are
never repeated; only its unfinished suffix joins the next update. -/
theorem blocks_append (left right : Bytes) :
    blocks (left ++ right) = blocks left ++ blocks (residual left ++ right) := by
  have length : (left ++ right).length / 64 =
      left.length / 64 + (residual left ++ right).length / 64 := by
    simp only [List.length_append, residual_length]
    omega
  change chunks ((left ++ right).length / 64) (left ++ right) =
    chunks (left.length / 64) left ++ chunks ((residual left ++ right).length / 64) (residual left ++ right)
  rw [length, chunks_add, chunks_append _ _ _ (by omega),
    List.drop_append_of_le_length (by omega)]
  rfl

theorem residual_append (left right : Bytes) :
    residual (left ++ right) = residual (residual left ++ right) := by
  have length : (left ++ right).length / 64 * 64 = left.length / 64 * 64 +
      (residual left ++ right).length / 64 * 64 := by
    simp only [List.length_append, residual_length]
    omega
  change (left ++ right).drop ((left ++ right).length / 64 * 64) = _
  rw [length, ← List.drop_drop, List.drop_append_of_le_length (by omega)]
  rfl

@[ext] structure State where
  chaining : SHA256.State
  pending : Bytes
  total : Nat
  deriving DecidableEq, Repr

def initial : State := ⟨SHA256.initial, [], 0⟩

/-- Process all complete blocks, retaining only the unfinished suffix. -/
def update (state : State) (input : Bytes) : State :=
  let available := state.pending ++ input
  ⟨(blocks available).foldl SHA256.compress state.chaining,
    residual available, state.total + input.length⟩

/-- The copy is a value snapshot of the complete compression state. -/
def copy (state : State) : State := ⟨state.chaining, state.pending, state.total⟩

def padding (total : Nat) : Bytes :=
  [128] ++ List.replicate (zeros total) 0 ++ lengthBytes false total

/-- Finalize by compressing the unfinished bytes and total-length padding,
without rereading the bytes already incorporated in the chaining state. -/
def finishState (state : State) : SHA256.State :=
  (blocks (state.pending ++ padding state.total)).foldl SHA256.compress state.chaining

def finish (state : State) : Bytes := (finishState state).bytes

def Represents (state : State) (bytes : Bytes) : Prop :=
  state.chaining = (blocks bytes).foldl SHA256.compress SHA256.initial ∧
    state.pending = residual bytes ∧ state.total = bytes.length

theorem pending_short (state : State) (input : Bytes) : (update state input).pending.length < 64 :=
  residual_short _

theorem represented_pending {state : State} {bytes : Bytes} (represented : Represents state bytes) :
    state.pending.length = state.total % 64 := by
  rw [represented.2.1, represented.2.2, residual_length]

theorem final_blocks_whole {state : State} {bytes : Bytes} (represented : Represents state bytes) :
    (state.pending ++ padding state.total).length % 64 = 0 := by
  have pending := represented_pending represented
  simp only [List.length_append, padding, List.length_cons, List.length_nil, List.length_replicate,
    lengthBytes_length]
  unfold zeros
  omega

theorem final_blocks_count {state : State} {bytes : Bytes} (represented : Represents state bytes) :
    (blocks (state.pending ++ padding state.total)).length = 1 ∨
      (blocks (state.pending ++ padding state.total)).length = 2 := by
  have short : state.pending.length < 64 := by rw [represented.2.1]; exact residual_short bytes
  have zerosShort := zeros_lt state.total
  have whole := final_blocks_whole represented
  have size : (state.pending ++ padding state.total).length = state.pending.length + 9 + zeros state.total := by
    simp only [List.length_append, padding, List.length_cons, List.length_nil, List.length_replicate,
      lengthBytes_length]
    omega
  rw [size] at whole
  simp only [blocks_length, size]
  omega

/-- The final eight bytes encode the exact bit count in the standard
domain; the refinement itself also agrees on the specified wrap behavior. -/
theorem exact_length_field {state : State} {bytes : Bytes} (represented : Represents state bytes)
    (bounded : bytes.length < 2 ^ 61) :
    Sighash.readLittleEndian (lengthBytes false state.total).reverse = bytes.length * 8 := by
  rw [represented.2.2]
  exact lengthBytes_recover false bytes.length bounded

theorem initial_represents : Represents initial [] := by
  simp [Represents, initial, blocks, residual]

/-- This invariant connects the actual compression accumulator, retained
buffer and exact byte count to the complete mathematical input. -/
theorem update_represents {state : State} {bytes : Bytes} (represented : Represents state bytes)
    (input : Bytes) : Represents (update state input) (bytes ++ input) := by
  obtain ⟨chain, pending, total⟩ := represented
  refine ⟨?_, ?_, ?_⟩
  · change (blocks (state.pending ++ input)).foldl SHA256.compress state.chaining = _
    rw [pending, chain, blocks_append bytes input, List.foldl_append]
  · change residual (state.pending ++ input) = residual (bytes ++ input)
    rw [pending, residual_append bytes input]
  · simp only [update, total, List.length_append]

theorem update_compression_trace (state : State) (input : Bytes) :
    (∀ block ∈ blocks (state.pending ++ input), block.length = 64) ∧
      Trace SHA256.compress state.chaining (blocks (state.pending ++ input)) (update state input).chaining :=
  ⟨blocks_full _, trace_foldl _ _ _⟩

theorem update_associative (state : State) (left right : Bytes) :
    update (update state left) right = update state (left ++ right) := by
  apply State.ext
  · change (blocks (residual (state.pending ++ left) ++ right)).foldl SHA256.compress
        ((blocks (state.pending ++ left)).foldl SHA256.compress state.chaining) =
      (blocks (state.pending ++ (left ++ right))).foldl SHA256.compress state.chaining
    rw [← List.append_assoc, blocks_append (state.pending ++ left) right, List.foldl_append]
  · change residual (residual (state.pending ++ left) ++ right) = residual (state.pending ++ (left ++ right))
    rw [← List.append_assoc, residual_append (state.pending ++ left) right]
  · simp only [update, List.length_append, Nat.add_assoc]

theorem copied_represents {state : State} {bytes : Bytes} (represented : Represents state bytes) :
    Represents (copy state) bytes := represented

/-- Finalization equals the executable one-shot compression specification;
the proof splits its padded blocks at the already consumed block boundary. -/
theorem finishState_eq {state : State} {bytes : Bytes} (represented : Represents state bytes) :
    finishState state = SHA256.digestState bytes := by
  obtain ⟨chain, pending, total⟩ := represented
  have padded : pad false bytes = bytes ++ padding bytes.length := by
    simp only [pad, padding, List.append_assoc]
  unfold finishState SHA256.digestState
  rw [chain, pending, total, padded, blocks_append bytes (padding bytes.length), List.foldl_append]

theorem finish_eq {state : State} {bytes : Bytes} (represented : Represents state bytes) :
    finish state = SHA256.digestBytes bytes := congrArg SHA256.State.bytes (finishState_eq represented)

theorem finish_compression_trace {state : State} {bytes : Bytes} (represented : Represents state bytes) :
    (blocks (state.pending ++ padding state.total)).flatten = state.pending ++ padding state.total ∧
      Trace SHA256.compress state.chaining (blocks (state.pending ++ padding state.total)) (finishState state) :=
  ⟨blocks_flatten _ (final_blocks_whole represented), trace_foldl _ _ _⟩

theorem finish_update_initial (bytes : Bytes) : finish (update initial bytes) = SHA256.digestBytes bytes := by
  exact finish_eq (by simpa using update_represents initial_represents bytes)

/-- Separate copied-prefix branches compute their own suffix digest from
the same already compressed prefix, with no state mutation between them. -/
theorem copied_branches (prefixBytes left right : Bytes) :
    finish (update (copy (update initial prefixBytes)) left) = SHA256.digestBytes (prefixBytes ++ left) ∧
    finish (update (copy (update initial prefixBytes)) right) = SHA256.digestBytes (prefixBytes ++ right) := by
  have prefixState : Represents (copy (update initial prefixBytes)) prefixBytes :=
    copied_represents (by simpa using update_represents initial_represents prefixBytes)
  exact ⟨finish_eq (update_represents prefixState left), finish_eq (update_represents prefixState right)⟩

/-- Arbitrarily many update calls retain the same accumulator invariant,
including empty calls and updates that straddle a compression boundary. -/
theorem updates_represent {state : State} {bytes : Bytes} (represented : Represents state bytes)
    (parts : List Bytes) : Represents (parts.foldl update state) (bytes ++ parts.flatten) := by
  induction parts generalizing state bytes with
  | nil => simpa using represented
  | cons input rest ih =>
    simpa only [List.foldl_cons, List.flatten_cons, List.append_assoc] using
      ih (update_represents represented input)

theorem finish_updates (parts : List Bytes) :
    finish (parts.foldl update initial) = SHA256.digestBytes parts.flatten :=
  finish_eq (by simpa using updates_represent initial_represents parts)

end PQSBImprove.Hash.StreamingSHA256
