/- Project an accepted pool-isolated execution onto exact witness-suffix actions. -/
module
public import PQSBImprove.Selection.WitnessTrace

@[expose] public section
namespace PQSBImprove.Selection

def witnessFetches : Nat → List Nat → List WitnessAction
  | _, [] => []
  | prefixSize, depth :: depths => .fetch (depth - prefixSize) :: witnessFetches (prefixSize + 1) depths

def witnessProgram : Nat → Nat → List Block → List Bytes → List WitnessAction
  | above, count, block :: blocks, selected :: selections =>
      witnessFetches (above + count) block.fetches ++
        .auth block.pick (block.authDepth - (1 + outputAbove block above + (count - 1))) selected ::
        witnessProgram (outputAbove block above) (count - 1) blocks selections
  | _, _, _, _ => []

def AuthenticationSafe : Nat → Nat → List Block → Prop
  | _, _, [] => True
  | above, count, block :: blocks =>
      1 + outputAbove block above + (count - 1) ≤ block.authDepth ∧
        AuthenticationSafe (outputAbove block above) (count - 1) blocks

theorem selection_authentication_safe : AuthenticationSafe 0 113 selectionProgram := by
  simp [AuthenticationSafe, selectionProgram, outputAbove, preparedCount]

theorem Fetches.project {hash : Bool → Bytes → Bytes} {depths : List Nat}
    {top pool bottom output : Stack} (run : Fetches depths (top ++ (pool ++ bottom)) output)
    (safe : FetchSafe top.length depths) (poolBound : pool.length ≤ 113) :
    ∃ fresh rest, fresh.length = depths.length ∧ output = fresh ++ (top ++ (pool ++ rest)) ∧
      WitnessRun hash (witnessFetches (top.length + pool.length) depths) bottom rest := by
  generalize inputEq : top ++ (pool ++ bottom) = input at run
  induction run generalizing top bottom with
  | nil => exact ⟨[], bottom, rfl, inputEq.symm, .nil _⟩
  | @cons depth depths input middle output step tail ih =>
    subst input
    obtain ⟨value, after, removed, rfl⟩ := fixedRoll_iff.mp step
    have bound : (top ++ pool).length ≤ depth := by
      simp only [List.length_append]
      have := safe.1
      omega
    obtain ⟨rest, removal, afterEq⟩ := RemoveAt.split_below bound
      (by simpa [List.append_assoc] using removed)
    obtain ⟨fresh, final, count, outputEq, trace⟩ := ih (top := value :: top) (bottom := rest)
      (by simpa using safe.2) (by simp [afterEq, List.append_assoc])
    refine ⟨fresh ++ [value], final, by simp [count], ?_, ?_⟩
    · simpa [List.append_assoc] using outputEq
    · exact .cons (.fetch (by simpa using removal))
        (by simpa [witnessFetches, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using trace)

theorem Authenticate.project {hash : Bool → Bytes → Bytes} {pick : Bool} {depth : Nat}
    {selected : Bytes} {top pool bottom output : Stack}
    (bound : 1 + top.length + pool.length ≤ depth)
    (checked : Authenticate (hash pick) pick depth selected (top ++ (pool ++ bottom)) output) :
    ∃ rest, output = top ++ (pool ++ rest) ∧
      WitnessStep hash (.auth pick (depth - (1 + top.length + pool.length)) selected) bottom rest := by
  cases checked with
  | copy mode fetched equal =>
    rename_i opening
    subst pick
    have size : (selected :: (top ++ pool)).length = 1 + top.length + pool.length := by simp; omega
    have read : bottom[depth - (1 + top.length + pool.length)]? = some opening := by
      have h : ((selected :: (top ++ pool)) ++ bottom)[depth]? = some opening :=
        by simpa [List.append_assoc] using fetched
      rw [List.getElem?_append_right (by omega), size] at h
      exact h
    exact ⟨bottom, rfl, .copy read equal⟩
  | move mode fetched equal =>
    subst pick
    have size : (selected :: (top ++ pool)).length = 1 + top.length + pool.length := by simp; omega
    obtain ⟨rest, removed, outputEq⟩ := RemoveAt.split_below (head := selected :: (top ++ pool))
      (d := depth) (by omega) (by simpa [List.append_assoc] using fetched)
    refine ⟨rest, ?_, .move (by simpa [size] using removed) equal⟩
    simpa [List.append_assoc] using outputEq

theorem SelectExecution.project {hash : Bool → Bytes → Bytes} {pick : Bool} {depth : Nat}
    {raw : Int} {top pool next bottom output : Stack} {selected : Bytes}
    (hit : takeSigned pool (raw - top.length) = some (selected, next))
    (bound : 1 + top.length + next.length ≤ depth)
    (run : SelectExecution (hash pick) pick depth raw (top ++ (pool ++ bottom)) output selected) :
    ∃ rest, output = top ++ (next ++ rest) ∧
      WitnessStep hash (.auth pick (depth - (1 + top.length + next.length)) selected) bottom rest := by
  unfold takeSigned at hit
  split at hit
  next positive =>
    have index : raw.toNat = top.length + (raw - top.length).toNat := by omega
    have removed := ((removeAt_of_takeAtDepth hit).append_right bottom).append_left top
    rw [← index] at removed
    have afterEq : run.afterRoll = top ++ (next ++ bottom) :=
      run.rolled.erase.2.symm.trans removed.erase.2
    exact Authenticate.project bound (afterEq ▸ run.checked)
  next => contradiction

theorem poolRun_cons_success {pool rest : Stack} {raw : Int} {above : Nat}
    {depths : List (Int × Nat)} {selected : Bytes} {selections : List Bytes}
    (run : poolRun pool ((raw, above) :: depths) = some (selected :: selections, rest)) :
    ∃ next, takeSigned pool (raw - above) = some (selected, next) ∧
      poolRun next depths = some (selections, rest) := by
  unfold poolRun at run
  cases head : takeSigned pool (raw - above) with
  | none => simp [head] at run
  | some pair =>
    rcases pair with ⟨value, next⟩
    cases tail : poolRun next depths with
    | none => simp [head, tail] at run
    | some pair =>
      rcases pair with ⟨values, remaining⟩
      have eq : value = selected ∧ values = selections ∧ remaining = rest := by
        simpa [head, tail, and_assoc] using run
      rcases eq with ⟨rfl, rfl, rfl⟩
      exact ⟨next, rfl, tail⟩

theorem BlockExecution.project {decode : Bytes → Int} {hash : Bool → Bytes → Bytes}
    {block : Block} {top pool next bottom output : Stack} {raw : Int} {selected : Bytes}
    (run : BlockExecution decode hash block (top ++ (pool ++ bottom)) output raw selected)
    (safe : BlockSafe block top.length) (small : ∀ x ∈ top, Small x)
    (poolBound : pool.length ≤ 113)
    (authSafe : 1 + outputAbove block top.length + next.length ≤ block.authDepth)
    (hit : takeSigned pool (raw - outputAbove block top.length) = some (selected, next)) :
    ∃ nums rest, output = nums ++ (next ++ rest) ∧ (∀ x ∈ nums, Small x) ∧
      nums.length = outputAbove block top.length ∧
      WitnessRun hash (witnessFetches (top.length + pool.length) block.fetches ++
        [.auth block.pick (block.authDepth - (1 + outputAbove block top.length + next.length)) selected])
        bottom rest := by
  obtain ⟨fresh, middle, count, fetched, fetchTrace⟩ := run.fetch.project (hash := hash) safe.1 poolBound
  have shape := safe.2.1
  rw [← count] at shape
  obtain ⟨nums, prepared, smallNums, countNums, _⟩ := Prepare.frame small shape (fetched ▸ run.prepare)
  have numberCount : nums.length = outputAbove block top.length := by
    simpa [outputAbove, count] using countNums
  obtain ⟨rest, outputEq, step⟩ := SelectExecution.project (by simpa [numberCount] using hit)
    (by simpa [numberCount] using authSafe) (prepared ▸ run.select)
  exact ⟨nums, rest, outputEq, smallNums, numberCount,
    fetchTrace.append (.cons (by simpa [numberCount] using step) (.nil _))⟩

theorem Execution.project {decode : Bytes → Int} {hash : Bool → Bytes → Bytes}
    {blocks : List Block} {top pool bottom output remaining : Stack} {raws : List Int} {selections : List Bytes}
    (run : Execution decode hash blocks (top ++ (pool ++ bottom)) output raws selections)
    (safe : ProgramSafe top.length blocks) (small : ∀ x ∈ top, Small x)
    (poolBound : pool.length ≤ 113) (authSafe : AuthenticationSafe top.length pool.length blocks)
    (model : poolRun pool (raws.zip (abovePlan top.length blocks)) = some (selections, remaining)) :
    ∃ nums rest, output = nums ++ (remaining ++ rest) ∧ nums.length = finalAbove top.length blocks ∧
      WitnessRun hash (witnessProgram top.length pool.length blocks selections) bottom rest := by
  generalize inputEq : top ++ (pool ++ bottom) = input at run
  induction run generalizing top pool bottom remaining with
  | nil =>
    have eq : pool = remaining := by simpa [abovePlan, poolRun] using model
    subst remaining
    exact ⟨top, bottom, inputEq.symm, rfl, .nil _⟩
  | @cons block blocks input middle output raw raws selected selections step tail ih =>
    subst input
    obtain ⟨next, hit, restModel⟩ := poolRun_cons_success model
    have nextSize := takeSigned_length hit
    have nextEq : next.length = pool.length - 1 := by omega
    obtain ⟨nums, rest, middleEq, smallNums, countNums, trace⟩ := step.project safe.1 small poolBound
      (by rw [nextEq]; exact authSafe.1) hit
    obtain ⟨finalNums, finalRest, outputEq, finalCount, finalTrace⟩ := ih
      (by simpa [countNums] using safe.2) smallNums (by omega)
      (by simpa [countNums, nextEq] using authSafe.2)
      (by simpa only [countNums, List.zip_eq_zipWith] using restModel) middleEq.symm
    refine ⟨finalNums, finalRest, outputEq, ?_, ?_⟩
    · simpa [finalAbove, countNums] using finalCount
    · simpa [witnessProgram, countNums, nextEq, List.append_assoc] using trace.append finalTrace

end PQSBImprove.Selection
