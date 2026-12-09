/- A successful actual nonce attempt supplies the complete witness inputs.
Candidate signs/indices, all eight source tests, nonzero item keys and the
first-plan cap come from the same returned assignment. The ordinary finite
RFC signer remains an explicit successful call; foreign runtime and
unbounded termination are not claimed. -/
import PQSBImprove.Generator.WitnessComplete
import PQSBImprove.Generator.SigningSupport

namespace PQSBImprove.Generator.SearchWitness
open Selection Encoding Curve Segwit KeyMaterial UniqueSigning
open TransactionSearch

attribute [local irreducible] SigningSupport.choices SigningWordFibers.assignmentWords

/-- Nine actual unsigned BIP143 messages, with their original byte-valued
contexts. This is a deterministic block, not an independent oracle sample. -/
def block (hash : Sighash.Hash256) (context : Sighash.Context) (pool : Bytecode.CommitmentPool)
    (first : Nat) (pub : Bytes) : NonceSearch.Block := fun index =>
  ⟨(Curve.environment Hash.scriptHash hash context).messageNat (Sighash.actualGateContext pool first pub index) 1,
    (Curve.environment Hash.scriptHash hash context).messageNat_lt _ _⟩

/-- Exact evidence extracted from the returned source list. No correct
candidate vector, successful tag plan or nonzero-key predicate is supplied. -/
theorem checked (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    (lengths : Fin 8 → Nat) (bounded : ∀ index, lengths index ≤ 59)
    (words : NonceSearch.Block) (output : List Candidate)
    (returned : NonceSearch.checkedAttempt cells offsets lengths words = some output) :
    ∃ assignment : Fin 8 → Candidate, output = List.ofFn assignment ∧
      (∀ index, SourcePass cells offsets (lengths index) (words index.succ).val
        (words index.castSucc).val (assignment index)) ∧
      (∀ index, (SourceItems.items (words index.succ).val (words index.castSucc).val
        (generated cells offsets (assignment index).2) (assignment index).1).isSome = true) ∧
      ∃ plan, TagPlanning.plan (fun index => (assignment index).2) 1 = some plan ∧ plan.count ≤ 1 := by
  obtain ⟨assignment, layout, fiber, allowed⟩ := SigningSupport.checkedAttempt_output
    cells offsets lengths bounded words output returned
  have source := (NonceSearch.checkedAttempt_eq_some_iff cells offsets lengths words output).mp returned
  have passed := ((SigningWordFibers.mem_assignmentWords cells offsets lengths assignment words).mp fiber).1
  have checks := (SigningSupport.mem_choices assignment).mp allowed
  have checkedEntries : TagPlanning.checkEntries (List.ofFn (fun index => (assignment index).2)) 1 = true := by
    simpa only [List.map_ofFn, Function.comp_def] using checks.2
  obtain ⟨openings, plan, decoded, planned, capped⟩ := (TagPlanning.checkEntries_iff _ 1).mp checkedEntries
  have same := Option.some.inj ((TagPlanning.decodeEntries_ofFn _).symm.trans decoded)
  subst openings
  refine ⟨assignment, layout, ?_, ?_, plan, planned, capped⟩
  · intro index
    exact (SigningSupport.sourcePass_reduce cells offsets (lengths index) _ _ _).mpr (passed index)
  · intro index
    have all := source.2
    rw [layout] at all
    simp only [SourceItems.itemsOk, List.all_eq_true, List.forall_mem_zipIdx', List.length_ofFn,
      List.getElem_ofFn] at all
    have actual := all index.val index.isLt
    simpa only [NonceSearch.digestAt_after, NonceSearch.digestAt_before, NonceSearch.digestWords] using actual

/-- Successful item checks construct actual encoded integer-multiplication
frames. Existential frames are tied to successful deterministic calls. -/
theorem frames_present (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    (words : NonceSearch.Block) (assignment : Fin 8 → Candidate)
    (present : ∀ index, (SourceItems.items (words index.succ).val (words index.castSucc).val
      (generated cells offsets (assignment index).2) (assignment index).1).isSome = true) :
    ∃ frames : Fin 8 → Frame, ∀ index, SourceIntegerWitness.frame cells offsets
      (words index.succ).val (words index.castSucc).val (assignment index) = some (frames index) := by
  have each (index : Fin 8) : ∃ frame, SourceIntegerWitness.frame cells offsets
      (words index.succ).val (words index.castSucc).val (assignment index) = some frame := by
    obtain ⟨numbers, returned⟩ := Option.isSome_iff_exists.mp (present index)
    exact SourceIntegerWitness.frame_present cells offsets returned
  choose frames returned using each
  exact ⟨frames, returned⟩

/-- The actual cap-one planner guarantees that witness assembly returns
bytes; the source does not retry a different tag plan. -/
theorem build_present (references : Fin 113 → ReferenceOpening) (assignment : Fin 8 → Candidate)
    (frames : Fin 8 → Frame) (ordinary script : Bytes) (oldLeft : Option Nat)
    (plan : TagPlanning.Plan)
    (planned : TagPlanning.plan (fun index => (assignment index).2) 1 = some plan) (capped : plan.count ≤ 1) :
    ∃ wire, (WitnessAssembly.build references (fun index => (assignment index).2)
      frames ordinary script oldLeft).data = some wire := by
  simp only [WitnessAssembly.build, planned, capped, ↓reduceIte]
  exact ⟨_, rfl⟩

/-- A produced witness retains the original assignment and every successful
source frame/build call alongside actual native verification. -/
def Produced (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    (hash : Sighash.Hash256) (context : Sighash.Context) (first : Nat) (pub ordinary : Bytes)
    (oldLeft : Option Nat) (output : List Candidate) : Prop :=
    ∃ (assignment : Fin 8 → Candidate) (frames : Fin 8 → Frame) (wire : List Bytes),
      output = List.ofFn assignment ∧
      (∀ index, SourceIntegerWitness.frame cells offsets
        ((Curve.environment Hash.scriptHash hash context).messageNat
          (Sighash.actualGateContext (referencePool Hash.scriptHash (ReferenceKeys.references cells offsets)) first pub index.succ) 1)
        ((Curve.environment Hash.scriptHash hash context).messageNat
          (Sighash.actualGateContext (referencePool Hash.scriptHash (ReferenceKeys.references cells offsets)) first pub index.castSucc) 1)
        (assignment index) = some (frames index)) ∧
      (WitnessAssembly.build (ReferenceKeys.references cells offsets) (fun index => (assignment index).2)
        frames ordinary (fullBytes (referencePool Hash.scriptHash (ReferenceKeys.references cells offsets)) first pub) oldLeft).data = some wire ∧
      pub.length = 33 ∧
      Transaction.verifyNative Hash.sha256 (Curve.environment Hash.scriptHash hash context).backend.crypto []
        (Transaction.p2wsh Hash.sha256 (fullBytes (referencePool Hash.scriptHash (ReferenceKeys.references cells offsets)) first pub)) wire = true

attribute [local irreducible] Segwit.accepts Transaction.verifyNative SourceIntegerSign.bytes

/-- The actual successful deterministic attempt supplies every frame and
builder premise of complete native witness acceptance. -/
theorem complete (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    (hash : Sighash.Hash256) (context : Sighash.Context)
    {first : Nat} (supported : first ∈ [55, 56, 57, 58])
    (output : List Candidate) (oldLeft : Option Nat)
    {fuel secret : Nat} {ordinary pub : Bytes}
    (range : 0 < secret ∧ secret < scalarOrder)
    (signed : SourceIntegerSign.bytes fuel secret
      (unsigned (Sighash.digestBytes hash context
        (Sighash.actualGateContext (referencePool Hash.scriptHash (ReferenceKeys.references cells offsets)) first pub 8) 1)) 1 =
      some (ordinary, pub))
    (returned : NonceSearch.checkedAttempt cells offsets (gateLimit first)
      (block hash context (referencePool Hash.scriptHash (ReferenceKeys.references cells offsets)) first pub) = some output) :
    Produced cells offsets hash context first pub ordinary oldLeft output := by
  dsimp only [Produced]
  obtain ⟨assignment, layout, passed, present, plan, planned, capped⟩ :=
    checked cells offsets (gateLimit first) (gateLimit_le supported) _ output returned
  obtain ⟨frames, framesReturned⟩ := frames_present cells offsets _ assignment present
  obtain ⟨wire, built⟩ := build_present (ReferenceKeys.references cells offsets) assignment frames ordinary
    (fullBytes (referencePool Hash.scriptHash (ReferenceKeys.references cells offsets)) first pub) oldLeft plan planned capped
  obtain ⟨actualPlan, _, _, _, _, _, _, pubLength, verified⟩ :=
    WitnessComplete.built cells offsets hash context supported assignment frames range signed passed framesReturned oldLeft built
  exact ⟨assignment, frames, wire, layout, framesReturned, built, pubLength, verified⟩


/-- Lossless prefilter success supplies the same complete source witness. -/
theorem prefiltered_complete (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    (hash : Sighash.Hash256) (context : Sighash.Context)
    {first : Nat} (supported : first ∈ [55, 56, 57, 58])
    (strict : Fin 8) (output : List Candidate) (oldLeft : Option Nat)
    {fuel secret : Nat} {ordinary pub : Bytes}
    (range : 0 < secret ∧ secret < scalarOrder)
    (signed : SourceIntegerSign.bytes fuel secret
      (unsigned (Sighash.digestBytes hash context
        (Sighash.actualGateContext (referencePool Hash.scriptHash (ReferenceKeys.references cells offsets)) first pub 8) 1)) 1 =
      some (ordinary, pub))
    (returned : NonceSearch.preFilteredAttempt cells offsets (gateLimit first) strict
      (block hash context (referencePool Hash.scriptHash (ReferenceKeys.references cells offsets)) first pub) = some output) :
    Produced cells offsets hash context first pub ordinary oldLeft output := by
  apply complete cells offsets hash context supported output oldLeft range signed
  rw [NonceSearch.preFilteredAttempt_eq cells offsets (gateLimit first) strict (gateLimit_le supported strict)] at returned
  exact returned

/-- The concrete near_keys prefilter preserves the same successful attempt
and therefore the same constructed witness, rather than a reselected one. -/
theorem prefiltered_eq (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    (lengths : Fin 8 → Nat) (strict : Fin 8) (bounded : lengths strict ≤ 59)
    (words : NonceSearch.Block) :
    NonceSearch.preFilteredAttempt cells offsets lengths strict words =
      NonceSearch.checkedAttempt cells offsets lengths words :=
  NonceSearch.preFilteredAttempt_eq cells offsets lengths strict bounded words

end PQSBImprove.Generator.SearchWitness
