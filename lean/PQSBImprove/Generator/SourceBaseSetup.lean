/- The preliminary plain Lock constructor used by fixed TagLock.generate.
The original source builds/checks a plain113-entry/eight-gate script before
building/checking the tagged script. Its literal extra OP_DROP is retained;
the independently parsed counts are182 and201 respectively. Both ordered
checks fail exactly on the same duplicate-commitment event.

No RNG law, successful-setup conditioning, Python execution, or arbitrary
plain-lock layout is claimed. The public payload bytes remain universal. -/
module
public import PQSBImprove.Generator.SourceSetupCheck

@[expose] public section
namespace PQSBImprove.Generator.SourceBaseSetup
open Selection Segwit SourceScriptScan

def selectionOps : List Op :=
  (List.range 8).flatMap (fun index =>
    [.push (113 + 3 * index), .roll, .roll, .push (114 + 3 * index), .pick, .hash true, .equal]) ++
    List.replicate 52 .drop2

/-- Literal source num/opcode order, followed by the105 remaining-pool
cleanup. There is no clamp branch for newly generated locks. -/
def sourceSelection : Option Bytes := do
  let selected ← Source.render ((List.range 8).flatMap (fun index =>
    [.number (113 + 3 * index), .bytes [0x7a, 0x7a], .number (114 + 3 * index), .bytes [0x79, 0xa9, 0x88]]))
  pure (selected ++ List.replicate 52 0x6d ++ [0x75])

theorem selection_eq : sourceSelection = some (encode (selectionOps.map Instruction.op) ++ [0x75]) := by
  decide +kernel

theorem selection_encodable : ∀ op ∈ selectionOps, Bytecode.Encodable op := by decide +kernel

theorem selection_cost : (selectionOps.map Resources.opCost).sum = 92 := by decide +kernel

def sourceScript (commitments : List Bytes) (pub : Bytes) (first : Nat) : Option Bytes := do
  let loaded ← Source.load commitments.reverse
  let selected ← sourceSelection
  let gates ← Source.gateList (limits first)
  let final ← Source.push pub
  pure (loaded ++ selected ++ gates ++ final ++ [0xac])

def bytes (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) : Bytes :=
  encode (loadedOps (Bytecode.poolBytes pool) selectionOps) ++ [0x75] ++ encode (tailCode (limits first) pub)

theorem source_eq (pool : Bytecode.CommitmentPool) {first : Nat}
    (supported : first ∈ [55, 56, 57, 58]) (pub : Bytes) (small : pub.length ≤ 75) :
    sourceScript (Bytecode.poolBytes pool) pub first = some (bytes pool first pub) := by
  have loading := load_eq (Bytecode.poolBytes pool).reverse (fun item member => by
    have digest := Bytecode.poolBytes_digest pool item (by simpa using member)
    change item.length = 20 at digest
    omega)
  rw [sourceScript, loading, selection_eq, gates_eq _ (limits_small supported), push_direct pub small]
  simp [bytes, loadedOps, tailCode, finalCode, encode, encodeInstruction, List.append_assoc]

private theorem scan_drop (front back : List Instruction)
    (frontValid : ∀ instruction ∈ front, Encodable instruction)
    (backValid : ∀ instruction ∈ back, Encodable instruction) :
    scan (encode front ++ [0x75] ++ encode back) =
      some (front.map header ++ 0x75 :: back.map header) := by
  let fuel := (encode front ++ [0x75] ++ encode back).length - (front.length + 1 + back.length)
  have enough : (encode front ++ [0x75] ++ encode back).length = front.length + (back.length + fuel) + 1 := by
    have left := Segwit.encoded_length front
    have right := Segwit.encoded_length back
    dsimp [fuel]
    simp only [List.length_append, List.length_singleton] at *
    omega
  unfold scan
  rw [enough]
  have first := scanFuel_encoded front frontValid (back.length + fuel + 1) ([0x75] ++ encode back)
  rw [show front.length + (back.length + fuel) + 1 = front.length + (back.length + fuel + 1) by omega,
    List.append_assoc, first]
  have drop : next ([0x75] ++ encode back) = some (0x75, encode back) := by simp [next]
  rw [scanFuel_step drop]
  have final := scanFuel_encoded back backValid fuel []
  simp only [List.append_nil, scanFuel, Option.map_some] at final
  rw [final]
  rfl

private theorem count_drop (front back : List Instruction)
    (frontValid : ∀ instruction ∈ front, Encodable instruction)
    (backValid : ∀ instruction ∈ back, Encodable instruction) (last : Option Nat) :
    countHeaders last (front.map header ++ 0x75 :: back.map header) =
      Resources.opcodeCount front + 1 + Resources.opcodeCount back := by
  induction front generalizing last with
  | nil => simpa only [List.map_nil, List.nil_append, countHeaders, show (96 < (117 : UInt8).toNat) from by decide,
        ↓reduceIte, show ¬ ((117 : UInt8) = 174 ∨ (117 : UInt8) = 175) from by decide,
        show ¬ (81 ≤ (117 : UInt8).toNat ∧ (117 : UInt8).toNat ≤ 96) from by decide,
        Nat.add_zero, Resources.opcodeCount, List.map_nil, List.sum_nil, Nat.zero_add] using congrArg (1 + ·) (count_encoded back backValid none)
  | cons instruction front ih =>
      have noMulti := header_not_multisig instruction (frontValid _ (by simp))
      simp only [List.map_cons, List.cons_append, countHeaders, noMulti.1, noMulti.2, or_self, ↓reduceIte, Nat.add_zero]
      rw [header_cost, Resources.encodedOpcodeCost_eq instruction (frontValid _ (by simp)),
        ih (fun item member => frontValid _ (by simp [member]))]
      simp [Resources.opcodeCount, Nat.add_assoc]

theorem countOps_bytes (pool : Bytecode.CommitmentPool) {first : Nat}
    (supported : first ∈ [55, 56, 57, 58]) (pub : Bytes) (small : pub.length ≤ 75) :
    countOps (bytes pool first pub) = some 182 := by
  have front : ∀ instruction ∈ loadedOps (Bytecode.poolBytes pool) selectionOps, Encodable instruction := by
    intro instruction member
    simp only [loadedOps, List.mem_append, List.mem_map] at member
    rcases member with ⟨item, member, rfl⟩ | ⟨op, member, rfl⟩
    · have size := Bytecode.poolBytes_digest pool item (by simpa using member)
      change item.length ≤ 75
      change item.length = 20 at size
      omega
    · exact selection_encodable op member
  have back : ∀ instruction ∈ tailCode (limits first) pub, Encodable instruction := by
    intro instruction member
    exact program_encodable _ (Bytecode.poolBytes_digest pool) _ (limits_small supported) pub small
      instruction (List.mem_append_right _ member)
  rw [bytes, countOps, scan_drop _ _ front back, Option.map_some, count_drop _ _ front back,
    Resources.loaded_cost, selection_cost]
  rw [tailCode, Resources.opcodeCount_append, Resources.gates_cost]
  have final : Resources.opcodeCount (finalCode pub) = 1 := rfl
  rw [final]
  simp [limits]

theorem check_base (cells : Equiv.Perm KeyMaterial.Cell) (offsets : KeyMaterial.Cell → KeyMaterial.Offset)
    (pool : Bytecode.CommitmentPool) {first : Nat} (supported : first ∈ [55, 56, 57, 58])
    (pub : Bytes) (small : pub.length ≤ 75) :
    SourceSetupCheck.check (SourceSetupCheck.scalars cells offsets) (Bytecode.poolBytes pool) (bytes pool first pub) =
      if Function.Injective pool then .ok () else .error .duplicateCommitments := by
  classical
  have tagged := SourceSetupCheck.check_generated cells offsets pool supported pub small
  unfold SourceSetupCheck.check at tagged ⊢
  rw [countOps_bytes pool supported pub small]
  rw [SourceScriptScan.countOps_full pool supported pub small] at tagged
  exact tagged

/-- TagLock.generate first constructs the plain Lock, then reconstructs
the tagged Lock using exactly its scalar/key/public-commitment values. -/
def generateChecks (cells : Equiv.Perm KeyMaterial.Cell) (offsets : KeyMaterial.Cell → KeyMaterial.Offset)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) : Except SourceSetupCheck.Failure Unit := do
  SourceSetupCheck.check (SourceSetupCheck.scalars cells offsets) (Bytecode.poolBytes pool) (bytes pool first pub)
  SourceSetupCheck.check (SourceSetupCheck.scalars cells offsets) (Bytecode.poolBytes pool) (fullBytes pool first pub)

theorem generateChecks_eq (cells : Equiv.Perm KeyMaterial.Cell) (offsets : KeyMaterial.Cell → KeyMaterial.Offset)
    (pool : Bytecode.CommitmentPool) {first : Nat} (supported : first ∈ [55, 56, 57, 58])
    (pub : Bytes) (small : pub.length ≤ 75) :
    generateChecks cells offsets pool first pub =
      if Function.Injective pool then .ok () else .error .duplicateCommitments := by
  classical
  rw [generateChecks, check_base cells offsets pool supported pub small,
    SourceSetupCheck.check_generated cells offsets pool supported pub small]
  by_cases distinct : Function.Injective pool <;> simp only [distinct, ↓reduceIte] <;> rfl

/-- The preliminary constructor adds no new failure event. This exact
identity permits reuse of the already proved guard and unconditioned
setup-abort bound, without a second collision charge. -/
theorem generateChecks_eq_final (cells : Equiv.Perm KeyMaterial.Cell) (offsets : KeyMaterial.Cell → KeyMaterial.Offset)
    (pool : Bytecode.CommitmentPool) {first : Nat} (supported : first ∈ [55, 56, 57, 58])
    (pub : Bytes) (small : pub.length ≤ 75) :
    generateChecks cells offsets pool first pub =
      SourceSetupCheck.check (SourceSetupCheck.scalars cells offsets) (Bytecode.poolBytes pool)
        (fullBytes pool first pub) := by
  rw [generateChecks_eq cells offsets pool supported pub small,
    SourceSetupCheck.check_generated cells offsets pool supported pub small]

end PQSBImprove.Generator.SourceBaseSetup
