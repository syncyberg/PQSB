/- Exact witness-suffix operations and index preservation, without an honest layout. -/
module
public import PQSBImprove.Selection.VerifiedSelection

@[expose] public section
namespace PQSBImprove.Selection

theorem RemoveAt.append_right {α : Type} {d : Nat} {input output : List α} {value : α}
    (removed : RemoveAt d input value output) (tail : List α) :
    RemoveAt d (input ++ tail) value (output ++ tail) := by
  induction removed with
  | zero => exact .zero _ _
  | succ head _ ih => exact .succ head ih

theorem RemoveAt.append_left {α : Type} {d : Nat} {input output : List α} {value : α}
    (removed : RemoveAt d input value output) (head : List α) :
    RemoveAt (head.length + d) (head ++ input) value (head ++ output) := by
  induction head with
  | nil => simpa using removed
  | cons a head ih => simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using RemoveAt.succ a ih

theorem RemoveAt.split_below {α : Type} {head input output : List α} {d : Nat} {value : α}
    (bound : head.length ≤ d) (removed : RemoveAt d (head ++ input) value output) :
    ∃ tail, RemoveAt (d - head.length) input value tail ∧ output = head ++ tail := by
  rcases removeAt_append removed with ⟨head', hit, _⟩ | ⟨k, tail, depth, hit, result⟩
  · have lt := (List.getElem?_eq_some_iff.mp hit.erase.1).1
    omega
  · exact ⟨tail, by simpa [depth] using hit, result⟩

theorem RemoveAt.get_before {α : Type} {d i : Nat} {input output : List α} {value : α}
    (removed : RemoveAt d input value output) (before : i < d) : output[i]? = input[i]? := by
  induction removed generalizing i with
  | zero => omega
  | succ head removed ih =>
    cases i with
    | zero => rfl
    | succ i => simpa using ih (by omega)

/-- Fixed numeric fetches erase an item. Authentication either reads and retains
an opening, or consumes a tag input. Every depth here is relative to the witness
suffix after the protected numeric prefix and remaining original pool. -/
inductive WitnessAction
  | fetch (depth : Nat)
  | auth (pick : Bool) (depth : Nat) (selected : Bytes)
  deriving DecidableEq, Repr

inductive WitnessStep (hash : Bool → Bytes → Bytes) : WitnessAction → Stack → Stack → Prop
  | fetch {depth : Nat} {input output : Stack} {value : Bytes}
      (removed : RemoveAt depth input value output) : WitnessStep hash (.fetch depth) input output
  | copy {depth : Nat} {input : Stack} {opening selected : Bytes}
      (read : input[depth]? = some opening) (checked : hash true opening = selected) :
      WitnessStep hash (.auth true depth selected) input input
  | move {depth : Nat} {input output : Stack} {opening selected : Bytes}
      (removed : RemoveAt depth input opening output) (checked : hash false opening = selected) :
      WitnessStep hash (.auth false depth selected) input output

inductive WitnessRun (hash : Bool → Bytes → Bytes) : List WitnessAction → Stack → Stack → Prop
  | nil (input : Stack) : WitnessRun hash [] input input
  | cons {action : WitnessAction} {actions : List WitnessAction} {input middle output : Stack}
      (step : WitnessStep hash action input middle) (tail : WitnessRun hash actions middle output) :
      WitnessRun hash (action :: actions) input output

theorem WitnessRun.append {hash : Bool → Bytes → Bytes} {first rest : List WitnessAction}
    {input middle output : Stack} (head : WitnessRun hash first input middle)
    (tail : WitnessRun hash rest middle output) : WitnessRun hash (first ++ rest) input output := by
  induction head with
  | nil => exact tail
  | cons step _ ih => exact .cons step (ih tail)

theorem WitnessRun.split {hash : Bool → Bytes → Bytes} {first rest : List WitnessAction}
    {input output : Stack} (run : WitnessRun hash (first ++ rest) input output) :
    ∃ middle, WitnessRun hash first input middle ∧ WitnessRun hash rest middle output := by
  induction first generalizing input with
  | nil => exact ⟨input, .nil _, run⟩
  | cons action first ih =>
    cases run with
    | cons step tail =>
      obtain ⟨middle, front, back⟩ := ih tail
      exact ⟨middle, .cons step front, back⟩

def WitnessAction.preserves (index : Nat) : WitnessAction → Prop
  | .fetch depth => index < depth
  | .auth pick depth _ => pick = true ∨ index < depth

theorem WitnessStep.get_preserved {hash : Bool → Bytes → Bytes} {action : WitnessAction}
    {input output : Stack} {index : Nat} (step : WitnessStep hash action input output)
    (stable : action.preserves index) : output[index]? = input[index]? := by
  cases step with
  | fetch removed => exact removed.get_before stable
  | copy => rfl
  | move removed _ => exact removed.get_before (by simpa [WitnessAction.preserves] using stable)

theorem WitnessRun.get_preserved {hash : Bool → Bytes → Bytes} {actions : List WitnessAction}
    {input output : Stack} {index : Nat} (run : WitnessRun hash actions input output)
    (stable : ∀ action ∈ actions, action.preserves index) : output[index]? = input[index]? := by
  induction run with
  | nil => rfl
  | cons step tail ih =>
    exact (ih (fun action member => stable action (by simp [member]))).trans
      (step.get_preserved (stable _ (by simp)))

theorem WitnessRun.opening_at {hash : Bool → Bytes → Bytes} {first rest : List WitnessAction}
    {input output : Stack} {index : Nat} {selected : Bytes}
    (run : WitnessRun hash (first ++ .auth true index selected :: rest) input output)
    (stable : ∀ action ∈ rest, action.preserves index) :
    ∃ opening, output[index]? = some opening ∧ hash true opening = selected := by
  obtain ⟨middle, _, tail⟩ := run.split
  cases tail with
  | cons step tail =>
    cases step with
    | copy read checked => exact ⟨_, (tail.get_preserved stable).trans read, checked⟩

/-- Map an output index back across one erasure, keeping occurrence identity
even when witness values are equal. -/
def WitnessAction.restoreIndex : WitnessAction → Nat → Nat
  | .fetch depth, index => if index < depth then index else index + 1
  | .auth true _ _, index => index
  | .auth false depth _, index => if index < depth then index else index + 1

def restoreIndex : List WitnessAction → Nat → Nat
  | [], index => index
  | action :: actions, index => action.restoreIndex (restoreIndex actions index)

theorem WitnessStep.reindex {hash : Bool → Bytes → Bytes} {action : WitnessAction}
    {input output : Stack} (step : WitnessStep hash action input output) (index : Nat) :
    output[index]? = input[action.restoreIndex index]? := by
  cases step with
  | fetch removed =>
    rw [← removed.erase.2, List.getElem?_eraseIdx]
    split <;> simp [WitnessAction.restoreIndex, *]
  | copy => rfl
  | move removed _ =>
    rw [← removed.erase.2, List.getElem?_eraseIdx]
    split <;> simp [WitnessAction.restoreIndex, *]

theorem WitnessRun.reindex {hash : Bool → Bytes → Bytes} {actions : List WitnessAction}
    {input output : Stack} (run : WitnessRun hash actions input output) (index : Nat) :
    output[index]? = input[restoreIndex actions index]? := by
  induction run with
  | nil => rfl
  | cons step tail ih => exact ih.trans (step.reindex _)

theorem WitnessRun.authentication_input {hash : Bool → Bytes → Bytes} {first rest : List WitnessAction}
    {input output : Stack} {index : Nat} {pick : Bool} {selected : Bytes}
    (run : WitnessRun hash (first ++ .auth pick index selected :: rest) input output) :
    ∃ opening, input[restoreIndex first index]? = some opening ∧ hash pick opening = selected := by
  obtain ⟨middle, head, tail⟩ := run.split
  cases tail with
  | cons step tail =>
    cases step with
    | copy read checked => exact ⟨_, (head.reindex index).symm.trans read, checked⟩
    | move removed checked => exact ⟨_, (head.reindex index).symm.trans removed.erase.1, checked⟩

def WitnessAction.erased : WitnessAction → Nat
  | .auth true _ _ => 0
  | _ => 1

theorem WitnessStep.length {hash : Bool → Bytes → Bytes} {action : WitnessAction}
    {input output : Stack} (step : WitnessStep hash action input output) :
    output.length + action.erased = input.length := by
  cases step with
  | fetch removed => exact removed.length
  | copy => rfl
  | move removed _ => exact removed.length

theorem WitnessRun.length {hash : Bool → Bytes → Bytes} {actions : List WitnessAction}
    {input output : Stack} (run : WitnessRun hash actions input output) :
    output.length + (actions.map WitnessAction.erased).sum = input.length := by
  induction run with
  | nil => rfl
  | cons step _ ih =>
    have count := step.length
    simp only [List.map_cons, List.sum_cons]
    omega

end PQSBImprove.Selection
