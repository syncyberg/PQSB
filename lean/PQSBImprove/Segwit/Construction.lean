/- The complete fixed 113-commitment / eight-position Script construction. -/
module
public import PQSBImprove.Segwit.SpendTail

@[expose] public section
namespace PQSBImprove.Segwit
open Selection

def selectionOps : List Op := programCode selectionProgram ++ List.replicate 51 .drop2

def loadedOps (pool : Stack) (ops : List Op) : List Instruction :=
  pool.reverse.map Instruction.data ++ ops.map Instruction.op

def limits (first : Nat) : List Nat := first :: List.replicate 7 59

def program (pool : Stack) (lengths : List Nat) (pub : Bytes) : List Instruction :=
  loadedOps pool selectionOps ++ tailCode lengths pub

def fullBytes (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) : Bytes :=
  encode (program (Bytecode.poolBytes pool) (limits first) pub)

theorem selection_encodable : ∀ op ∈ selectionOps, Bytecode.Encodable op := by
  intro op member
  exact Bytecode.prefix_encodable (limit := 55) (by decide) op (List.mem_append_left _ member)

theorem gate_encodable {limit : Nat} (small : limit < 256) :
    ∀ op ∈ gateCode limit, Encodable op := by
  simp [gateCode, firstGateCode, Encodable, Bytecode.Encodable, small]

theorem program_encodable (pool : Stack) (digests : ∀ b ∈ pool, Digest b)
    (lengths : List Nat) (small : ∀ n ∈ lengths, n < 256) (pub : Bytes) (pubSize : pub.length ≤ 75) :
    ∀ op ∈ program pool lengths pub, Encodable op := by
  intro op member
  simp only [program, loadedOps, tailCode, List.mem_append, List.mem_map] at member
  rcases member with (⟨bytes, member, rfl⟩ | ⟨primitive, member, rfl⟩) | (member | member)
  · have size := digests bytes (by simpa using member)
    change bytes.length ≤ 75
    unfold Digest at size
    omega
  · exact selection_encodable primitive member
  · obtain ⟨limit, member, contains⟩ := List.mem_flatMap.mp member
    exact gate_encodable (small limit member) op contains
  · simp only [finalCode, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact pubSize
    · trivial

theorem limits_small {first : Nat} (supported : first ∈ [55, 56, 57, 58]) :
    ∀ n ∈ limits first, n < 256 := by
  intro n member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at supported
  simp [limits] at member
  rcases member with rfl | rfl <;> omega

theorem decode_program (pool : Stack) (digests : ∀ b ∈ pool, Digest b)
    (lengths : List Nat) (small : ∀ n ∈ lengths, n < 256) (pub : Bytes) (pubSize : pub.length ≤ 75) :
    decode (encode (program pool lengths pub)) = some (decorate (program pool lengths pub) []) :=
  decode_encoded _ (program_encodable pool digests lengths small pub pubSize)

theorem decode_full (pool : Bytecode.CommitmentPool) {first : Nat}
    (supported : first ∈ [55, 56, 57, 58]) (pub : Bytes) (pubSize : pub.length ≤ 75) :
    decode (fullBytes pool first pub) =
      some (decorate (program (Bytecode.poolBytes pool) (limits first) pub) []) :=
  decode_program _ (Bytecode.poolBytes_digest pool) _ (limits_small supported) pub pubSize

/-- A generic continuation lemma keeps concrete opcode computations out of
kernel conversion when the full byte construction is instantiated. -/
theorem run_loaded_ops (crypto : Crypto) (pool witness : Stack) (ops : List Op) (context tail : Bytes) :
    run crypto (decorate (loadedOps pool ops) tail) ⟨witness, context⟩ =
      (Bytecode.run (crypto.atContext context) (ops.map Bytecode.liftOp) (pool ++ witness)).map
        fun stack => ⟨stack, context⟩ := by
  rw [loadedOps, decorate_append, decorate_data, decorate_ops, ← List.map_append, run_base,
    Bytecode.run_loading]

theorem run_program_parts (crypto : Crypto) (pool witness : Stack) (lengths : List Nat) (pub context : Bytes)
    {output : State}
    (accepted : run crypto (decorate (program pool lengths pub) []) ⟨witness, context⟩ = some output) :
    ∃ stack,
      Bytecode.run (crypto.atContext context) (selectionOps.map Bytecode.liftOp) (pool ++ witness) = some stack ∧
      run crypto (decorate (tailCode lengths pub) []) ⟨stack, context⟩ = some output := by
  rw [program, decorate_append] at accepted
  obtain ⟨middle, first, rest⟩ := run_append_success crypto accepted
  rw [run_loaded_ops] at first
  cases head : Bytecode.run (crypto.atContext context) (selectionOps.map Bytecode.liftOp) (pool ++ witness) with
  | none => simp [head] at first
  | some stack =>
    have middleEq : middle = ⟨stack, context⟩ := by simpa [head] using first.symm
    subst middle
    exact ⟨stack, rfl, rest⟩

theorem eval_append {codec : NumberCodec} {hash : Bool → Bytes → Bytes} {sig : SignatureSemantics}
    {first rest : List Op} {input middle output : Stack}
    (head : Eval codec hash sig first input middle) (tail : Eval codec hash sig rest middle output) :
    Eval codec hash sig (first ++ rest) input output := by
  induction head with
  | nil => exact tail
  | cons step _ ih => exact .cons step (ih tail)

end PQSBImprove.Segwit
