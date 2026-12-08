/- Match selected commitments to surviving openings and original tag inputs. -/
module
public import PQSBImprove.Selection.WitnessProjection

@[expose] public section
namespace PQSBImprove.Selection

/-- The fixed 113/422 schedule projected onto the witness suffix. These depths
are proved from the actual stack program, not imposed as witness restrictions. -/
def selectionWitnessActions (es : Fin 8 → Bytes) (ts : Fin 3 → Bytes) : List WitnessAction :=
  [.fetch 30, .fetch 5, .fetch 0, .auth false 39 (ts 0),
   .auth true 1 (es 0), .auth true 5 (es 1),
   .fetch 23, .fetch 8, .auth false 36 (ts 1), .auth true 9 (es 2),
   .fetch 17, .fetch 12, .auth false 33 (ts 2),
   .auth true 13 (es 3), .auth true 17 (es 4), .auth true 21 (es 5), .auth true 25 (es 6),
   .fetch 28, .auth true 29 (es 7)]

theorem witness_program_eq (es : Fin 8 → Bytes) (ts : Fin 3 → Bytes) :
    witnessProgram 0 113 selectionProgram (selectedOrder es ts) = selectionWitnessActions es ts := rfl

def openingActionIndex (i : Fin 8) : Nat := ![4, 5, 9, 13, 14, 15, 16, 18] i

theorem opening_decompose (es : Fin 8 → Bytes) (ts : Fin 3 → Bytes) (i : Fin 8) :
    selectionWitnessActions es ts =
      (selectionWitnessActions es ts).take (openingActionIndex i) ++
        .auth true (4 * i.val + 1) (es i) ::
        (selectionWitnessActions es ts).drop (openingActionIndex i + 1) := by
  fin_cases i <;> rfl

theorem opening_stable (es : Fin 8 → Bytes) (ts : Fin 3 → Bytes) (i : Fin 8) :
    ∀ action ∈ (selectionWitnessActions es ts).drop (openingActionIndex i + 1),
      action.preserves (4 * i.val + 1) := by
  fin_cases i <;> simp [selectionWitnessActions, openingActionIndex, WitnessAction.preserves]

theorem opening_restore (es : Fin 8 → Bytes) (ts : Fin 3 → Bytes) (i : Fin 8) :
    restoreIndex ((selectionWitnessActions es ts).take (openingActionIndex i)) (4 * i.val + 1) =
      5 * i.val + 2 := by
  fin_cases i <;> norm_num [selectionWitnessActions, openingActionIndex, restoreIndex, WitnessAction.restoreIndex]

theorem opening_survives (es : Fin 8 → Bytes) (ts : Fin 3 → Bytes) (i : Fin 8) :
    restoreIndex (selectionWitnessActions es ts) (4 * i.val + 1) = 5 * i.val + 2 := by
  fin_cases i <;> norm_num [selectionWitnessActions, restoreIndex, WitnessAction.restoreIndex]

theorem WitnessRun.opening_binding {hash : Bool → Bytes → Bytes} {input output : Stack}
    {es : Fin 8 → Bytes} {ts : Fin 3 → Bytes}
    (run : WitnessRun hash (selectionWitnessActions es ts) input output) (i : Fin 8) :
    ∃ opening, output[4 * i.val + 1]? = some opening ∧ hash true opening = es i := by
  rw [opening_decompose es ts i] at run
  exact run.opening_at (opening_stable es ts i)

theorem WitnessRun.opening_origin {hash : Bool → Bytes → Bytes} {input output : Stack}
    {es : Fin 8 → Bytes} {ts : Fin 3 → Bytes}
    (run : WitnessRun hash (selectionWitnessActions es ts) input output) (i : Fin 8) :
    ∃ opening, input[5 * i.val + 2]? = some opening ∧ hash true opening = es i := by
  rw [opening_decompose es ts i] at run
  simpa only [opening_restore] using run.authentication_input

def tagActionIndex (i : Fin 3) : Nat := ![3, 8, 12] i

def tagDepth (i : Fin 3) : Nat := ![39, 36, 33] i

theorem tag_decompose (es : Fin 8 → Bytes) (ts : Fin 3 → Bytes) (i : Fin 3) :
    selectionWitnessActions es ts =
      (selectionWitnessActions es ts).take (tagActionIndex i) ++
        .auth false (tagDepth i) (ts i) ::
        (selectionWitnessActions es ts).drop (tagActionIndex i + 1) := by
  fin_cases i <;> rfl

theorem tag_restore (es : Fin 8 → Bytes) (ts : Fin 3 → Bytes) (i : Fin 3) :
    restoreIndex ((selectionWitnessActions es ts).take (tagActionIndex i)) (tagDepth i) = 42 - i.val := by
  fin_cases i <;> norm_num [selectionWitnessActions, tagActionIndex, tagDepth, restoreIndex, WitnessAction.restoreIndex]

theorem WitnessRun.tag_binding {hash : Bool → Bytes → Bytes} {input output : Stack}
    {es : Fin 8 → Bytes} {ts : Fin 3 → Bytes}
    (run : WitnessRun hash (selectionWitnessActions es ts) input output) (i : Fin 3) :
    ∃ opening, input[42 - i.val]? = some opening ∧ hash false opening = ts i := by
  rw [tag_decompose es ts i] at run
  simpa only [tag_restore] using run.authentication_input

theorem poolRun_length {pool remaining : Stack} {depths : List (Int × Nat)} {selected : List Bytes}
    (run : poolRun pool depths = some (selected, remaining)) :
    remaining.length + depths.length = pool.length := by
  induction depths generalizing pool selected with
  | nil =>
    have eq : pool = remaining := (by simpa [poolRun] using run : selected = [] ∧ pool = remaining).2
    simp [eq]
  | cons pair depths ih =>
    rcases pair with ⟨raw, above⟩
    unfold poolRun at run
    cases head : takeSigned pool (raw - above) with
    | none => simp [head] at run
    | some pair =>
      rcases pair with ⟨value, next⟩
      cases tail : poolRun next depths with
      | none => simp [head, tail] at run
      | some pair =>
        rcases pair with ⟨values, finalPool⟩
        have eq : value :: values = selected ∧ finalPool = remaining := by simpa [head, tail] using run
        rcases eq with ⟨rfl, rfl⟩
        have first := takeSigned_length head
        have rest := ih tail
        simp only [List.length_cons]
        omega

theorem FirstGate.same {sig : SignatureSemantics} {limit : Nat} {input output : Stack}
    (gate : FirstGate sig limit input output) : output = input := by
  cases gate
  rfl

/-- An accepted continuation supplies pool isolation. Projection then derives
the witness trace without an honest-layout or pool-range premise. -/
theorem accepted_witness_projection {decode : Bytes → Int} {hash : Bool → Bytes → Bytes}
    {sig : SignatureSemantics} {limit : Nat} {pool witness output gated : Stack}
    {raws : List Int} {es : Fin 8 → Bytes} {ts : Fin 3 → Bytes}
    (execution : Execution decode hash selectionProgram (pool ++ witness) output raws (selectedOrder es ts))
    (accepted : FirstGate sig limit (output.drop 102) gated)
    (poolSize : pool.length = 113) (digests : ∀ b ∈ pool, Digest b)
    (hashSize : ∀ mode bytes, Digest (hash mode bytes)) :
    WitnessRun hash (selectionWitnessActions es ts) witness gated := by
  obtain ⟨remaining, model⟩ := accepted_selection_refines execution accepted poolSize digests hashSize
  obtain ⟨nums, rest, outputEq, countNums, trace⟩ := execution.project (top := []) selection_safe
    (by simp) (by omega) (by simpa only [List.length_nil, poolSize] using selection_authentication_safe) model
  have empty : nums = [] := by simpa [selection_final] using countNums
  subst nums
  have remainingSize : remaining.length = 102 := by
    have size := poolRun_length model
    rw [List.length_zip, execution.length] at size
    have scheduleLength : selectionProgram.length = 11 := rfl
    have planLength : (abovePlan 0 selectionProgram).length = 11 := rfl
    rw [scheduleLength, planLength] at size
    omega
  have dropEq : output.drop 102 = rest := by
    simp only [List.nil_append] at outputEq
    rw [outputEq, ← remainingSize, List.drop_left]
  have gatedEq : gated = output.drop 102 := accepted.same
  rw [dropEq] at gatedEq
  subst gated
  simpa only [List.length_nil, poolSize, witness_program_eq] using trace

end PQSBImprove.Selection
