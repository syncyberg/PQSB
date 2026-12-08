/- Final TagLock.witness assembly for the fixed 113/AllBlCllllf/422 layout.
This source-shaped list construction is distinct from the verifier's top-first
stack, and its ordering, exact byte values and selection projection are proved.
The ordinary RFC6979 signer and Python scalar-multiplication/runtime extraction
remain explicit interfaces; assembly is not asserted to prove their correctness. -/
import PQSBImprove.Generator.SourceSerialization
import PQSBImprove.Generator.SourceItems
import PQSBImprove.Generator.TagPlanning
import PQSBImprove.Transaction.Witness

namespace PQSBImprove.Generator.WitnessAssembly
open Selection Encoding Segwit

/-- One source-created group, before reversing the list of groups. -/
def group (frame : Frame) (number : Nat) : List Bytes :=
  [frame.short, frame.a, frame.opening, frame.b, ScriptNum.encode number]

/-- The source sorts tag group keys 0,1,2, reverses only the eight groups,
and appends the witness script after all data items. -/
def wire (frames : Fin 8 → Frame) (numbers : Fin 8 → Nat)
    (tags : Fin 3 → Bytes) (ordinary script : Bytes) : List Bytes :=
  [ordinary] ++ List.ofFn tags ++
    ((List.ofFn fun i => group (frames i) (numbers i)).reverse).flatten ++ [script]

/-- Independently stated interpreter-side operand order. -/
def stack (frames : Fin 8 → Frame) (numbers : Fin 8 → Nat)
    (tags : Fin 3 → Bytes) (ordinary : Bytes) : Stack :=
  (List.ofFn fun i => ScriptNum.encode (numbers i) :: (frames i).stack).flatten ++
    (List.ofFn tags).reverse ++ [ordinary]

theorem wire_eq (frames : Fin 8 → Frame) (numbers : Fin 8 → Nat)
    (tags : Fin 3 → Bytes) (ordinary script : Bytes) :
    wire frames numbers tags ordinary script = (stack frames numbers tags ordinary).reverse ++ [script] := by
  simp [wire, stack, group, Frame.stack, List.ofFn_succ]

theorem split_wire (frames : Fin 8 → Frame) (numbers : Fin 8 → Nat)
    (tags : Fin 3 → Bytes) (ordinary script : Bytes) :
    Transaction.splitWitness (wire frames numbers tags ordinary script) =
      some (script, stack frames numbers tags ordinary) :=
  (Transaction.splitWitness_eq_some_iff _ _ _).mpr (wire_eq frames numbers tags ordinary script)

theorem stack_length (frames : Fin 8 → Frame) (numbers : Fin 8 → Nat)
    (tags : Fin 3 → Bytes) (ordinary : Bytes) :
    (stack frames numbers tags ordinary).length = 44 := by
  simp [stack, Frame.stack, List.ofFn_succ]

theorem wire_length (frames : Fin 8 → Frame) (numbers : Fin 8 → Nat)
    (tags : Fin 3 → Bytes) (ordinary script : Bytes) :
    (wire frames numbers tags ordinary script).length = 45 := by
  rw [wire_eq]
  simp [stack_length]

/-- All five positions of every group, including the exact decoded number. -/
theorem group_positions (frames : Fin 8 → Frame) (numbers : Fin 8 → Nat)
    (tags : Fin 3 → Bytes) (ordinary : Bytes) (index : Fin 8) :
    let input := stack frames numbers tags ordinary
    input[5 * index.val]? = some (ScriptNum.encode (numbers index)) ∧
    input[5 * index.val + 1]? = some (frames index).b ∧
    input[5 * index.val + 2]? = some (frames index).opening ∧
    input[5 * index.val + 3]? = some (frames index).a ∧
    input[5 * index.val + 4]? = some (frames index).short ∧
    ScriptNum.decode (ScriptNum.encode (numbers index)) = numbers index := by
  fin_cases index <;> simp [stack, Frame.stack, List.ofFn_succ, ScriptNum.decode_encode]

theorem tag_positions (frames : Fin 8 → Frame) (numbers : Fin 8 → Nat)
    (tags : Fin 3 → Bytes) (ordinary : Bytes) (index : Fin 3) :
    (stack frames numbers tags ordinary)[42 - index.val]? = some (tags index) := by
  fin_cases index <;> rfl

theorem ordinary_position (frames : Fin 8 → Frame) (numbers : Fin 8 → Nat)
    (tags : Fin 3 → Bytes) (ordinary : Bytes) :
    (stack frames numbers tags ordinary)[43]? = some ordinary := rfl

set_option maxHeartbeats 1000000 in
/-- Authentication and every numeric erasure in the actual fixed witness
projection. The result retains the same ordered gate frames and signature. -/
theorem selection_trace (hash : Bool → Bytes → Bytes)
    (frames : Fin 8 → Frame) (numbers : Fin 8 → Nat)
    (tags : Fin 3 → Bytes) (ordinary : Bytes) :
    WitnessRun hash
      (selectionWitnessActions (fun i => hash true (frames i).opening) (fun i => hash false (tags i)))
      (stack frames numbers tags ordinary)
      ((List.ofFn frames).flatMap Frame.stack ++ [ordinary]) := by
  simp only [selectionWitnessActions, stack, List.ofFn_succ, List.ofFn_zero,
    List.flatten_cons, List.flatten_nil, List.reverse_cons, List.reverse_nil,
    List.flatMap_cons, List.flatMap_nil, Frame.stack, List.cons_append, List.nil_append]
  repeat' first
    | exact WitnessRun.nil _
    | apply WitnessRun.cons
    | apply WitnessStep.fetch
    | exact WitnessStep.copy rfl rfl
    | apply WitnessStep.move (checked := rfl)
    | exact RemoveAt.zero _ _
    | apply RemoveAt.succ


/-- Byte output of the numeric items step, with the actual selected root
inserted between the two compressed public keys. Coordinate validity and
its correspondence to scalar multiplication are separate from this assembly. -/
def frame (numbers : SourceItems.Numbers) (a b : Curve.Coordinates) (opening : Bytes) : Frame :=
  ⟨(SourceSerialization.compressed b).bytes, opening,
    (SourceSerialization.compressed a).bytes,
    (SourceSerialization.signature PQSB.secpR numbers.shortScalar).bytes⟩

theorem items_short {z0 z1 scalar : Nat} {negative : Bool} {numbers : SourceItems.Numbers}
    (returned : SourceItems.items z0 z1 scalar negative = some numbers) :
    numbers.shortScalar = UniqueSigning.folded z0 z1 scalar negative := by
  dsimp only [SourceItems.items] at returned
  split at returned
  · contradiction
  · cases Option.some.inj returned
    rfl

/-- The actual numeric candidate test yields strict DER bytes of the exact
source length. The same returned numeric record is used, including its sign. -/
theorem short_signature (cells : Equiv.Perm KeyMaterial.Cell) (offsets : KeyMaterial.Cell → KeyMaterial.Offset)
    {length z0 z1 : Nat} {candidate : UniqueSigning.Candidate} {numbers : SourceItems.Numbers}
    (bounded : length ≤ 59)
    (accepted : UniqueSigning.SourcePass cells offsets length z0 z1 candidate)
    (returned : SourceItems.items z0 z1 (KeyMaterial.generated cells offsets candidate.2)
      candidate.1 = some numbers) (a b : Curve.Coordinates) (opening : Bytes) :
    parseSignature (frame numbers a b opening).short =
        some (SourceSerialization.signature PQSB.secpR numbers.shortScalar) ∧
      (frame numbers a b opening).short.length = length := by
  have same := items_short returned
  have positive : 0 < numbers.shortScalar := by
    rw [same]
    exact UniqueSigning.sourcePass_nonzero cells offsets accepted
  have maximum : numbers.shortScalar < scalarOrder := by
    rw [same]
    exact (accepted.2.2.trans (UniqueSigning.upperBound_le_radius bounded)).trans_lt
      (by decide +kernel : KeyMaterial.radius < scalarOrder)
  constructor
  · exact SourceSerialization.signature_parsed (by decide +kernel : 0 < PQSB.secpR)
      positive PQSB.secpR_lt maximum 1
  · change (SourceSerialization.signature PQSB.secpR numbers.shortScalar).bytes.length = length
    rw [SourceSerialization.signature_bytes_length, same]
    exact UniqueSigning.sourcePass_der_length cells offsets accepted

/-- Reference roots are written by their selected occurrence indices. -/
def bindOpenings (references : Fin 113 → ReferenceOpening) (openings : Fin 8 → Fin 113)
    (frames : Fin 8 → Frame) : Fin 8 → Frame :=
  fun index => { frames index with opening := (references (openings index)).bytes }

theorem bound_openings (references : Fin 113 → ReferenceOpening) (openings : Fin 8 → Fin 113)
    (frames : Fin 8 → Frame) :
    OpeningReferencesAt references (List.ofFn (bindOpenings references openings frames)) openings := by
  intro index
  refine ⟨bindOpenings references openings frames index, ?_, rfl⟩
  simp only [List.getElem?_ofFn, Fin.isLt, dite_true]

structure Built where
  left : Option Nat
  data : Option (List Bytes)

/-- Source control flow for the first tag plan and cap. A missing plan keeps
old `left`; either a rejected cap or a success stores the actual count.
Exceptions are represented by absent data, without a native exception claim. -/
def build (references : Fin 113 → ReferenceOpening) (openings : Fin 8 → Fin 113)
    (frames : Fin 8 → Frame) (ordinary script : Bytes) (oldLeft : Option Nat) : Built :=
  match TagPlanning.plan openings 1 with
  | none => ⟨oldLeft, none⟩
  | some plan => ⟨some plan.count,
      if plan.count ≤ 1 then
        some (wire (bindOpenings references openings frames) plan.solution.numbers
          (fun group => referenceTag (references (plan.solution.tags group))) ordinary script)
      else none⟩

theorem build_success (references : Fin 113 → ReferenceOpening) (openings : Fin 8 → Fin 113)
    (frames : Fin 8 → Frame) (ordinary script : Bytes) (oldLeft : Option Nat)
    (output : List Bytes) (returned : (build references openings frames ordinary script oldLeft).data = some output) :
    ∃ plan, TagPlanning.plan openings 1 = some plan ∧ plan.count ≤ 1 ∧
      (build references openings frames ordinary script oldLeft).left = some plan.count ∧
      PQSB.tagPoolRun (List.finRange 113) openings plan.solution.tags =
        some (plan.solution.numbers, plan.solution.rest) ∧
      PQSB.tagArrangementCount 113 (Finset.univ.image openings)
        (Finset.univ.image plan.solution.tags) = 1 ∧
      output = wire (bindOpenings references openings frames) plan.solution.numbers
        (fun group => referenceTag (references (plan.solution.tags group))) ordinary script := by
  unfold build at returned
  cases planned : TagPlanning.plan openings 1 with
  | none => simp only [planned] at returned; contradiction
  | some plan =>
    simp only [planned] at returned
    split at returned
    next capped =>
      refine ⟨plan, rfl, capped, ?_, (TagPlanning.plan_sound openings 1 plan planned).1,
        TagPlanning.plan_cap_one openings plan planned capped, (Option.some.inj returned).symm⟩
      simp only [build, planned]
    next rejected => contradiction

/-- The exact selected tag values occupy the verifier's three tag slots. -/
theorem bound_tags (references : Fin 113 → ReferenceOpening) (tags : Fin 3 → Fin 113)
    (frames : Fin 8 → Frame) (numbers : Fin 8 → Nat) (ordinary : Bytes) :
    TagReferencesAt references (stack frames numbers (fun group => referenceTag (references (tags group))) ordinary) tags :=
  fun group => tag_positions frames numbers _ ordinary group

end PQSBImprove.Generator.WitnessAssembly
