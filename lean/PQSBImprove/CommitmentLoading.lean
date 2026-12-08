/- Load the protocol's commitments from script bytes before arbitrary witnesses. -/
module
public import PQSBImprove.PrefixCertificate

@[expose] public section
namespace PQSBImprove.Bytecode
open Selection

def pushesBytes (items : Stack) : Bytes := items.flatMap fun item => 20 :: item

theorem decodeOne_data (item rest : Bytes) (size : item.length = 20) :
    decodeOne (20 :: (item ++ rest)) = some (.push item, rest) := by
  have take : (item ++ rest).take 20 = item := by rw [← size]; exact List.take_left
  have drop : (item ++ rest).drop 20 = rest := by rw [← size]; exact List.drop_left
  simp [decodeOne, size, take, drop]

theorem decodeFuel_mono {fuel : Nat} {bytes : Bytes} {instructions : List Instruction}
    (accepted : decodeFuel fuel bytes = some instructions) (extra : Nat) :
    decodeFuel (fuel + extra) bytes = some instructions := by
  induction fuel generalizing bytes instructions with
  | zero =>
    cases bytes with
    | nil => simpa [decodeFuel] using accepted
    | cons b rest => simp [decodeFuel] at accepted
  | succ fuel ih =>
    cases bytes with
    | nil => simpa [decodeFuel] using accepted
    | cons b rest =>
      cases first : decodeOne (b :: rest) with
      | none => simp [decodeFuel, first] at accepted
      | some pair =>
        rcases pair with ⟨instruction, tail⟩
        cases decoded : decodeFuel fuel tail with
        | none => simp [decodeFuel, first, decoded] at accepted
        | some code =>
          have eq : instruction :: code = instructions := by
            simpa [decodeFuel, first, decoded] using accepted
          subst instructions
          simp [Nat.succ_add, decodeFuel, first, ih decoded]

theorem decodeFuel_sufficient {bytes : Bytes} {instructions : List Instruction}
    (accepted : decode bytes = some instructions) (extra : Nat) :
    decodeFuel (bytes.length + extra) bytes = some instructions :=
  decodeFuel_mono accepted extra

theorem decodeFuel_pushes (items : Stack) (sizes : ∀ item ∈ items, item.length = 20)
    (fuel : Nat) (tail : Bytes) :
    decodeFuel (items.length + fuel) (pushesBytes items ++ tail) =
      (decodeFuel fuel tail).map (fun code => items.map Instruction.push ++ code) := by
  induction items with
  | nil => simp [pushesBytes]
  | cons item items ih =>
    have size := sizes item (by simp)
    have remaining : ∀ item ∈ items, item.length = 20 := fun item hi => sizes item (by simp [hi])
    have first := decodeOne_data item (pushesBytes items ++ tail) size
    simp only [pushesBytes, List.flatMap_cons, List.cons_append, List.append_assoc] at first ⊢
    simp only [List.length_cons, Nat.succ_add]
    rw [decodeFuel_step first]
    have next := ih remaining
    unfold pushesBytes at next
    rw [next]
    cases decodeFuel fuel tail <;> simp

theorem pushesBytes_length (items : Stack) (sizes : ∀ item ∈ items, item.length = 20) :
    (pushesBytes items).length = 21 * items.length := by
  induction items with
  | nil => rfl
  | cons item items ih =>
    have size := sizes item (by simp)
    have remaining : ∀ item ∈ items, item.length = 20 := fun item hi => sizes item (by simp [hi])
    change ((20 :: item) ++ pushesBytes items).length = 21 * (items.length + 1)
    simp only [List.length_append, List.length_cons, size, ih remaining]
    omega

theorem decode_loaded_prefix (pool : Stack) (digests : ∀ item ∈ pool, Digest item)
    {limit : Nat} (supported : limit ∈ [55, 56, 57, 58]) :
    decode (pushesBytes pool.reverse ++ prefixBytes limit) =
      some (pool.reverse.map Instruction.push ++ (checkedPrefix limit).map liftOp) := by
  have sizes : ∀ item ∈ pool.reverse, item.length = 20 := by
    intro item member
    exact digests item (by simpa using member)
  have length := pushesBytes_length pool.reverse sizes
  have fuel : (pushesBytes pool.reverse ++ prefixBytes limit).length =
      pool.reverse.length + ((prefixBytes limit).length + 20 * pool.reverse.length) := by
    simp only [List.length_append]
    omega
  unfold decode
  rw [fuel, decodeFuel_pushes _ sizes]
  rw [decodeFuel_sufficient (decode_prefix limit supported) (20 * pool.reverse.length)]
  rfl

theorem run_append (crypto : Crypto) (first rest : List Instruction) (stack : Stack) :
    run crypto (first ++ rest) stack = (run crypto first stack).bind (run crypto rest) := by
  induction first generalizing stack with
  | nil => rfl
  | cons instruction first ih => simp [run, ih, Option.bind_assoc]

theorem run_pushes (crypto : Crypto) (items stack : Stack) :
    run crypto (items.map Instruction.push) stack = some (items.reverse ++ stack) := by
  induction items generalizing stack with
  | nil => rfl
  | cons item items ih => simp [run, execInstruction, ih, List.reverse_cons, List.append_assoc]

theorem run_loading (crypto : Crypto) (pool witness : Stack) (code : List Instruction) :
    run crypto (pool.reverse.map Instruction.push ++ code) witness =
      run crypto code (pool ++ witness) := by
  rw [run_append, run_pushes, List.reverse_reverse]
  rfl

theorem execute_loading_eq_run (crypto : Crypto) (pool witness : Stack)
    {bytes : Bytes} {code : List Instruction}
    (decoded : decode bytes = some (pool.reverse.map Instruction.push ++ code)) :
    execute crypto bytes witness = run crypto code (pool ++ witness) :=
  (execute_eq_run crypto witness decoded).trans (run_loading crypto pool witness code)

/-- The protocol input provides 113 commitments of twenty bytes each. Their
placement on the entry stack is derived from the executed loading bytes. -/
abbrev CommitmentPool := Fin 113 → Fin 20 → UInt8

def poolBytes (pool : CommitmentPool) : Stack := List.ofFn fun i => List.ofFn (pool i)

theorem poolBytes_length (pool : CommitmentPool) : (poolBytes pool).length = 113 := by
  simp only [poolBytes, List.length_ofFn]

theorem poolBytes_digest (pool : CommitmentPool) : ∀ item ∈ poolBytes pool, Digest item := by
  intro item member
  simp only [poolBytes, List.mem_ofFn] at member
  obtain ⟨i, rfl⟩ := member
  simp only [Digest, List.length_ofFn]

def lockPrefixBytes (pool : CommitmentPool) (limit : Nat) : Bytes :=
  pushesBytes (poolBytes pool).reverse ++ prefixBytes limit

/-- Executing the loading bytes establishes the entry stack used by `Eval`. -/
theorem stack_prefix_sound (crypto : Crypto)
    (keyLength : ∀ signature pub, crypto.verify signature pub = true → KeyLength pub)
    (pool : Stack) (digests : ∀ item ∈ pool, Digest item)
    {limit : Nat} (supported : limit ∈ [55, 56, 57, 58])
    {witness output : Stack}
    (accepted : execute crypto (pushesBytes pool.reverse ++ prefixBytes limit) witness = some output) :
    Eval ScriptNum.codec crypto.hash (signatureSemantics crypto keyLength)
      (checkedPrefix limit) (pool ++ witness) output := by
  have execution : run crypto ((checkedPrefix limit).map liftOp) (pool ++ witness) =
      some output :=
    (execute_loading_eq_run crypto pool witness
      (bytes := pushesBytes pool.reverse ++ prefixBytes limit)
      (code := (checkedPrefix limit).map liftOp)
      (decode_loaded_prefix pool digests supported)).symm.trans accepted
  exact run_lift_sound crypto keyLength (ops := checkedPrefix limit)
    (input := pool ++ witness) (output := output) execution

/-- Keep the real execution transcript and its selected commitments in the
conclusion. This is stronger than merely asserting that some model run exists. -/
theorem stack_prefix_refines (crypto : Crypto)
    (keyLength : ∀ signature pub, crypto.verify signature pub = true → KeyLength pub)
    (hashSize : ∀ mode b, Digest (crypto.hash mode b))
    (pool : Stack) (poolSize : pool.length = 113) (digests : ∀ item ∈ pool, Digest item)
    {limit : Nat} (supported : limit ∈ [55, 56, 57, 58])
    {witness output : Stack}
    (accepted : execute crypto (pushesBytes pool.reverse ++ prefixBytes limit) witness = some output) :
    ∃ w es ts rest selectedStack raws,
      Eval ScriptNum.codec crypto.hash (signatureSemantics crypto keyLength)
        (programCode selectionProgram) (pool ++ witness) selectedStack ∧
      Execution ScriptNum.codec.decode crypto.hash selectionProgram (pool ++ witness)
        selectedStack raws (selectedOrder es ts) ∧
      FirstGate (signatureSemantics crypto keyLength) limit (selectedStack.drop 102) output ∧
      PQSB.tagPoolRunDepth (pool) w = some (es, ts, rest) := by
  have semantic := stack_prefix_sound crypto keyLength pool digests supported
    (witness := witness) (output := output) accepted
  have refined := checked_prefix_refines (pool := pool) (witness := witness) (out := output)
    (limit := limit) (codec := ScriptNum.codec) (hash := crypto.hash)
    (sig := signatureSemantics crypto keyLength) semantic
    poolSize digests hashSize
  obtain ⟨w, es, ts, rest, selected, raws, steps, trace, gate, result⟩ := refined
  refine ⟨w, es, ts, rest, selected, raws, ?_, ?_, ?_, ?_⟩
  · exact steps
  · exact trace
  · exact gate
  · exact result

/-- Keep the real execution transcript and its selected commitments in the
conclusion. This is stronger than merely asserting that some model run exists. -/
theorem loaded_prefix_refines (crypto : Crypto)
    (keyLength : ∀ signature pub, crypto.verify signature pub = true → KeyLength pub)
    (hashSize : ∀ mode b, Digest (crypto.hash mode b))
    (pool : CommitmentPool) {limit : Nat} (supported : limit ∈ [55, 56, 57, 58])
    {witness output : Stack}
    (accepted : execute crypto (lockPrefixBytes pool limit) witness = some output) :
    ∃ w es ts rest selectedStack raws,
      Eval ScriptNum.codec crypto.hash (signatureSemantics crypto keyLength)
        (programCode selectionProgram) (poolBytes pool ++ witness) selectedStack ∧
      Execution ScriptNum.codec.decode crypto.hash selectionProgram (poolBytes pool ++ witness)
        selectedStack raws (selectedOrder es ts) ∧
      FirstGate (signatureSemantics crypto keyLength) limit (selectedStack.drop 102) output ∧
      PQSB.tagPoolRunDepth (poolBytes pool) w = some (es, ts, rest) := by
  rw [lockPrefixBytes] at accepted
  exact stack_prefix_refines crypto keyLength hashSize (poolBytes pool)
    (poolBytes_length pool) (poolBytes_digest pool) supported
    (witness := witness) (output := output) accepted

theorem loaded_prefix_to_depth_model (crypto : Crypto)
    (keyLength : ∀ signature pub, crypto.verify signature pub = true → KeyLength pub)
    (hashSize : ∀ mode b, Digest (crypto.hash mode b))
    (pool : CommitmentPool) {limit : Nat} (supported : limit ∈ [55, 56, 57, 58])
    {witness output : Stack}
    (accepted : execute crypto (lockPrefixBytes pool limit) witness = some output) :
    ∃ w es ts rest, PQSB.tagPoolRunDepth (poolBytes pool) w = some (es, ts, rest) := by
  obtain ⟨w, es, ts, rest, _, _, _, _, _, result⟩ :=
    loaded_prefix_refines crypto keyLength hashSize pool supported
      (witness := witness) (output := output) accepted
  exact ⟨w, es, ts, rest, result⟩

end PQSBImprove.Bytecode
