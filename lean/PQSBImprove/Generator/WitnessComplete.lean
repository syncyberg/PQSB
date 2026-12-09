/- Constructive acceptance of the actual source-created witness. The pinned
first tag plan supplies occurrence indices and numbers; source integer items,
finite RFC signing and exact serialization supply every byte. Selection,
all33 checks, native resource bounds and wire reversal are derived. This is
an executable Lean refinement, not a foreign Python/Core runtime theorem. -/
import PQSBImprove.Generator.WitnessSelection
import PQSBImprove.Generator.WitnessResources

namespace PQSBImprove.Generator.WitnessComplete
open Selection Encoding Curve Segwit KeyMaterial UniqueSigning

attribute [local irreducible] Bytecode.run Segwit.run Segwit.execute Segwit.accepts

/-- Generic instruction concatenation keeps the concrete program out of
kernel conversion when composing separately established execution facts. -/
theorem parts (crypto : Segwit.Crypto) (pool : Bytecode.CommitmentPool)
    {first : Nat} (supported : first ∈ [55, 56, 57, 58])
    (pub : Bytes) (pubFits : pub.length ≤ 75) (witness gated : Stack) (lastContext : Bytes)
    (selected : Bytecode.run (crypto.atContext (fullBytes pool first pub))
      (selectionOps.map Bytecode.liftOp) (Bytecode.poolBytes pool ++ witness) = some gated)
    (tail : run crypto (decorate (tailCode (limits first) pub) [])
      ⟨gated, fullBytes pool first pub⟩ = some ⟨[[1]], lastContext⟩) :
    Segwit.accepts crypto (fullBytes pool first pub) witness = true := by
  apply (accepts_iff crypto _ _).mpr
  refine ⟨lastContext, ?_⟩
  rw [execute_eq_run crypto witness (decode_full pool supported pub pubFits)]
  rw [program, decorate_append, List.append_nil, Segwit.run_append, run_loaded_ops,
    selected, Option.map_some, Option.bind_some]
  exact tail

theorem bind_frames (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    (z0 z1 : Fin 8 → Nat) (assignment : Fin 8 → Candidate) (frames : Fin 8 → Frame)
    (returned : ∀ index, SourceIntegerWitness.frame cells offsets (z0 index) (z1 index)
      (assignment index) = some (frames index)) :
    WitnessAssembly.bindOpenings (ReferenceKeys.references cells offsets)
      (fun index => (assignment index).2) frames = frames := by
  funext index
  have opening := SourceGate.frame_opening cells offsets
    (by simpa only [SourceIntegerWitness.frame_eq] using returned index)
  simp only [WitnessAssembly.bindOpenings, ← opening]

/-- The concrete SHA256/RIPEMD160 composition authenticates the actual tag
bytes, without collision-freedom or an independent tag oracle premise. -/
theorem tag_hash (reference : ReferenceOpening) :
    Hash.scriptHash false (referenceTag reference) = Hash.scriptHash true reference.bytes := by
  simp only [Hash.scriptHash_false, Hash.scriptHash_true, Hash.hash160, referenceTag]

/-- An actual source plan, eight source tests/items and successful ordinary
integer signing construct an accepted complete Script and native wire. -/
theorem source_assembled (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    (hash160 : Bool → Bytes → Fin 20 → UInt8) (pool : Bytecode.CommitmentPool)
    (hash : Sighash.Hash256) (context : Sighash.Context)
    {first : Nat} (supported : first ∈ [55, 56, 57, 58])
    (assignment : Fin 8 → Candidate) (frames : Fin 8 → Frame)
    (numbers : Fin 8 → Nat) (tags : Fin 3 → Fin 113) (remaining : List (Fin 113))
    (plan : PQSB.tagPoolRun (List.finRange 113) (fun index => (assignment index).2) tags = some (numbers, remaining))
    (rootHash : ∀ index, hash160 true (ReferenceKeys.references cells offsets index).bytes = pool index)
    (tagHash : ∀ index, hash160 false (referenceTag (ReferenceKeys.references cells offsets index)) = pool index)
    {fuel secret : Nat} {ordinary pub : Bytes}
    (range : 0 < secret ∧ secret < scalarOrder)
    (signed : SourceIntegerSign.bytes fuel secret
      (unsigned (Sighash.digestBytes hash context
        (Sighash.actualGateContext pool first pub 8) 1)) 1 =
      some (ordinary, pub))
    (accepted : ∀ index : Fin 8, SourcePass cells offsets (gateLimit first index)
      ((Curve.environment hash160 hash context).messageNat
        (Sighash.actualGateContext pool first pub index.succ) 1)
      ((Curve.environment hash160 hash context).messageNat
        (Sighash.actualGateContext pool first pub index.castSucc) 1)
      (assignment index))
    (returned : ∀ index : Fin 8, SourceIntegerWitness.frame cells offsets
      ((Curve.environment hash160 hash context).messageNat
        (Sighash.actualGateContext pool first pub index.succ) 1)
      ((Curve.environment hash160 hash context).messageNat
        (Sighash.actualGateContext pool first pub index.castSucc) 1)
      (assignment index) = some (frames index)) :
    let witness := WitnessAssembly.stack frames numbers
      (fun group => referenceTag (ReferenceKeys.references cells offsets (tags group))) ordinary
    let script := fullBytes pool first pub
    Segwit.accepts (Curve.environment hash160 hash context).backend.crypto script witness = true ∧
      Resources.ItemsBounded witness ∧ pub.length = 33 ∧
      Transaction.verifyNative Hash.sha256 (Curve.environment hash160 hash context).backend.crypto
        [] (Transaction.p2wsh Hash.sha256 script)
        (WitnessAssembly.wire frames numbers
          (fun group => referenceTag (ReferenceKeys.references cells offsets (tags group))) ordinary script) = true := by
  dsimp only
  let crypto := (Curve.environment hash160 hash context).backend.crypto
  let tagsBytes := fun group => referenceTag (ReferenceKeys.references cells offsets (tags group))
  have numberBounds (index : Fin 8) : numbers index ≤ 113 := by
    simpa only [List.length_finRange] using PQSB.tagPoolRun_numbers_le plan index
  have size := WitnessResources.source_stack_bounded cells offsets frames numbers tags
    (gateLimit first) _ _ assignment range signed (fun index => by
      have bound := gateLimit_le supported index
      omega) numberBounds accepted returned
  have selected := WitnessSelection.indexed (crypto.atContext (fullBytes pool first pub))
    (fun index => List.ofFn (pool index)) frames numbers tagsBytes ordinary
    (fun index => (assignment index).2) tags remaining plan
    (fun index => by
      have opening := SourceGate.frame_opening cells offsets
        (by simpa only [SourceIntegerWitness.frame_eq] using returned index)
      change List.ofFn (hash160 true (frames index).opening) = _
      rw [opening, rootHash])
    (fun index => by
      change List.ofFn (hash160 false (referenceTag (ReferenceKeys.references cells offsets (tags index)))) = _
      rw [tagHash])
  have selected' : Bytecode.run (crypto.atContext (fullBytes pool first pub))
      (selectionOps.map Bytecode.liftOp) (Bytecode.poolBytes pool ++ WitnessAssembly.stack frames numbers tagsBytes ordinary) =
      some ((List.ofFn frames).flatMap Frame.stack ++ [ordinary]) := by
    simpa only [Bytecode.poolBytes, List.ofFn_eq_map] using selected
  have tail := SourceIntegerWitness.signed_eight cells offsets hash160 hash context pool supported
    assignment frames range signed accepted returned
  have scriptAccepted := parts crypto pool supported pub (by omega) _ _ _ selected' tail
  refine ⟨scriptAccepted, size.1, size.2, ?_⟩
  apply (Transaction.verifyNative_iff _ _ _ _ _).mpr
  refine ⟨_, _, WitnessAssembly.wire_eq _ _ _ _ _, ?_, scriptAccepted⟩
  exact WitnessResources.native_checks Hash.sha256 pool first pub (by omega) _ size.1


/-- Concrete SHA256/RIPEMD160 specialization has no abstract pool or tag
compatibility premise. -/
theorem assembled (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    (hash : Sighash.Hash256) (context : Sighash.Context)
    {first : Nat} (supported : first ∈ [55, 56, 57, 58])
    (assignment : Fin 8 → Candidate) (frames : Fin 8 → Frame)
    (numbers : Fin 8 → Nat) (tags : Fin 3 → Fin 113) (remaining : List (Fin 113))
    (plan : PQSB.tagPoolRun (List.finRange 113) (fun index => (assignment index).2) tags = some (numbers, remaining))
    {fuel secret : Nat} {ordinary pub : Bytes}
    (range : 0 < secret ∧ secret < scalarOrder)
    (signed : SourceIntegerSign.bytes fuel secret
      (unsigned (Sighash.digestBytes hash context
        (Sighash.actualGateContext (referencePool Hash.scriptHash (ReferenceKeys.references cells offsets)) first pub 8) 1)) 1 =
      some (ordinary, pub))
    (accepted : ∀ index : Fin 8, SourcePass cells offsets (gateLimit first index)
      ((Curve.environment Hash.scriptHash hash context).messageNat
        (Sighash.actualGateContext (referencePool Hash.scriptHash (ReferenceKeys.references cells offsets)) first pub index.succ) 1)
      ((Curve.environment Hash.scriptHash hash context).messageNat
        (Sighash.actualGateContext (referencePool Hash.scriptHash (ReferenceKeys.references cells offsets)) first pub index.castSucc) 1)
      (assignment index))
    (returned : ∀ index : Fin 8, SourceIntegerWitness.frame cells offsets
      ((Curve.environment Hash.scriptHash hash context).messageNat
        (Sighash.actualGateContext (referencePool Hash.scriptHash (ReferenceKeys.references cells offsets)) first pub index.succ) 1)
      ((Curve.environment Hash.scriptHash hash context).messageNat
        (Sighash.actualGateContext (referencePool Hash.scriptHash (ReferenceKeys.references cells offsets)) first pub index.castSucc) 1)
      (assignment index) = some (frames index)) :
    let pool := referencePool Hash.scriptHash (ReferenceKeys.references cells offsets)
    let witness := WitnessAssembly.stack frames numbers
      (fun group => referenceTag (ReferenceKeys.references cells offsets (tags group))) ordinary
    let script := fullBytes pool first pub
    Segwit.accepts (Curve.environment Hash.scriptHash hash context).backend.crypto script witness = true ∧
      Resources.ItemsBounded witness ∧ pub.length = 33 ∧
      Transaction.verifyNative Hash.sha256 (Curve.environment Hash.scriptHash hash context).backend.crypto
        [] (Transaction.p2wsh Hash.sha256 script)
        (WitnessAssembly.wire frames numbers
          (fun group => referenceTag (ReferenceKeys.references cells offsets (tags group))) ordinary script) = true := by
  exact source_assembled cells offsets Hash.scriptHash
    (referencePool Hash.scriptHash (ReferenceKeys.references cells offsets)) hash context supported
    assignment frames numbers tags remaining plan (fun _ => rfl) (fun index => tag_hash _)
    range signed accepted returned


/-- Actual first-plan/cap assembly output is accepted, with its original
plan, wire bytes and native witness result retained together. -/
theorem built (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    (hash : Sighash.Hash256) (context : Sighash.Context)
    {first : Nat} (supported : first ∈ [55, 56, 57, 58])
    (assignment : Fin 8 → Candidate) (frames : Fin 8 → Frame)
    {fuel secret : Nat} {ordinary pub : Bytes}
    (range : 0 < secret ∧ secret < scalarOrder)
    (signed : SourceIntegerSign.bytes fuel secret
      (unsigned (Sighash.digestBytes hash context
        (Sighash.actualGateContext (referencePool Hash.scriptHash (ReferenceKeys.references cells offsets)) first pub 8) 1)) 1 =
      some (ordinary, pub))
    (accepted : ∀ index : Fin 8, SourcePass cells offsets (gateLimit first index)
      ((Curve.environment Hash.scriptHash hash context).messageNat
        (Sighash.actualGateContext (referencePool Hash.scriptHash (ReferenceKeys.references cells offsets)) first pub index.succ) 1)
      ((Curve.environment Hash.scriptHash hash context).messageNat
        (Sighash.actualGateContext (referencePool Hash.scriptHash (ReferenceKeys.references cells offsets)) first pub index.castSucc) 1)
      (assignment index))
    (returned : ∀ index : Fin 8, SourceIntegerWitness.frame cells offsets
      ((Curve.environment Hash.scriptHash hash context).messageNat
        (Sighash.actualGateContext (referencePool Hash.scriptHash (ReferenceKeys.references cells offsets)) first pub index.succ) 1)
      ((Curve.environment Hash.scriptHash hash context).messageNat
        (Sighash.actualGateContext (referencePool Hash.scriptHash (ReferenceKeys.references cells offsets)) first pub index.castSucc) 1)
      (assignment index) = some (frames index))
    (oldLeft : Option Nat) {output : List Bytes}
    (built : (WitnessAssembly.build (ReferenceKeys.references cells offsets)
      (fun index => (assignment index).2) frames ordinary
      (fullBytes (referencePool Hash.scriptHash (ReferenceKeys.references cells offsets)) first pub) oldLeft).data = some output) :
    let pool := referencePool Hash.scriptHash (ReferenceKeys.references cells offsets)
    ∃ plan, TagPlanning.plan (fun index => (assignment index).2) 1 = some plan ∧ plan.count ≤ 1 ∧
      PQSB.tagPoolRun (List.finRange 113) (fun index => (assignment index).2) plan.solution.tags =
        some (plan.solution.numbers, plan.solution.rest) ∧
      output = WitnessAssembly.wire frames plan.solution.numbers
        (fun group => referenceTag (ReferenceKeys.references cells offsets (plan.solution.tags group)))
        ordinary (fullBytes pool first pub) ∧
      Segwit.accepts (Curve.environment Hash.scriptHash hash context).backend.crypto (fullBytes pool first pub)
        (WitnessAssembly.stack frames plan.solution.numbers
          (fun group => referenceTag (ReferenceKeys.references cells offsets (plan.solution.tags group))) ordinary) = true ∧
      Resources.ItemsBounded (WitnessAssembly.stack frames plan.solution.numbers
        (fun group => referenceTag (ReferenceKeys.references cells offsets (plan.solution.tags group))) ordinary) ∧
      pub.length = 33 ∧
      Transaction.verifyNative Hash.sha256 (Curve.environment Hash.scriptHash hash context).backend.crypto
        [] (Transaction.p2wsh Hash.sha256 (fullBytes pool first pub)) output = true := by
  obtain ⟨plan, planned, capped, left, path, count, wireEq⟩ := WitnessAssembly.build_success
    (ReferenceKeys.references cells offsets) (fun index => (assignment index).2) frames ordinary
    (fullBytes (referencePool Hash.scriptHash (ReferenceKeys.references cells offsets)) first pub) oldLeft output built
  have sameFrames := bind_frames cells offsets _ _ assignment frames returned
  rw [sameFrames] at wireEq
  have completed := assembled cells offsets hash context supported assignment frames
    plan.solution.numbers plan.solution.tags plan.solution.rest path range signed accepted returned
  refine ⟨plan, planned, capped, path, wireEq, completed.1, completed.2.1, completed.2.2.1, ?_⟩
  rw [wireEq]
  exact completed.2.2.2

end PQSBImprove.Generator.WitnessComplete
