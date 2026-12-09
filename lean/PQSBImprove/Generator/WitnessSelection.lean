/- Constructive fixed selection execution from the pinned tag-plan path.
The intermediate pools preserve original occurrences even if their byte
values coincide. Fixed witness layouts are certified separately; all actual
bytes, hash outputs and source witness numbers remain parameters. -/
import PQSBImprove.Generator.WitnessSelectionLayout

namespace PQSBImprove.Generator.WitnessSelection
open Selection Segwit WitnessSelectionPrimitives WitnessSelectionLayout

def raw (numbers : Fin 8 → Nat) (index : Fin 11) : Int :=
  (signedDepths (fun position => numbers position))[index.val]'index.isLt

theorem raw_small (w : Fin 8 → Nat) (bounded : ∀ index, w index ≤ 113) (index : Fin 11) :
    Selection.Small (ScriptNum.encode (raw w index)) := by
  apply number_small
  have h0 := bounded 0; have h1 := bounded 1; have h2 := bounded 2; have h3 := bounded 3
  have h4 := bounded 4; have h5 := bounded 5; have h6 := bounded 6; have h7 := bounded 7
  fin_cases index <;> simp only [raw, signedDepths, List.getElem_cons_zero, List.getElem_cons_succ] <;> omega

theorem join_correct (crypto : Bytecode.Crypto) (data : Fin 44 → Bytes) (w : Fin 8 → Nat)
    (encoded : ∀ index : Fin 8, data ⟨5 * index.val, by omega⟩ = ScriptNum.encode (w index))
    (bounded : ∀ index, w index ≤ 113) (index : Fin 11) (rest : Stack) :
    Bytecode.run crypto ((joinCode (block index).join).map Bytecode.liftOp)
      ((fetchedNumbers index).map data ++ rest) =
      some (ScriptNum.encode (raw w index) :: ((numbers index.succ).map data ++ rest)) := by
  have n0 := encoded 0; have n1 := encoded 1; have n2 := encoded 2; have n3 := encoded 3
  have n4 := encoded 4; have n5 := encoded 5; have n6 := encoded 6; have n7 := encoded 7
  change data 0 = _ at n0
  change data 5 = _ at n1
  change data 10 = _ at n2
  change data 15 = _ at n3
  change data 20 = _ at n4
  change data 25 = _ at n5
  change data 30 = _ at n6
  change data 35 = _ at n7
  have small (index : Fin 8) : Selection.Small (ScriptNum.encode (w index)) :=
    number_small _ (by have := bounded index; omega)
  have difference (left right : Fin 8) : Selection.Small (ScriptNum.encode ((w left : Int) - w right)) :=
    number_small _ (by have := bounded left; have := bounded right; omega)
  fin_cases index <;>
    simp only [block, selectionProgram, fetchedNumbers, numbers, raw, signedDepths,
      Fin.reduceFinMk, Fin.succ, Nat.reduceAdd,
      List.getElem_cons_zero, List.getElem_cons_succ, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, n0, n1, n2, n3, n4, n5, n6, n7]
  · exact triple_join crypto _ _ _ rest (small 0) (small 1) (small 6) (difference 1 0)
  · rfl
  · rfl
  · exact pair_join crypto _ _ (ScriptNum.encode (w 6) :: rest) (small 2) (small 5) (difference 5 2)
  · rfl
  · exact pair_join crypto _ _ (ScriptNum.encode (w 5) :: ScriptNum.encode (w 6) :: rest)
      (small 3) (small 4) (difference 4 3)
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl


theorem fixed_bounds : ∀ index : Fin 11,
    (∀ depth ∈ (block index).fetches, depth < 256) ∧ (block index).authDepth < 256 := by
  decide +kernel

/-- One complete source selection stage, including every numeric size check,
original-pool ROLL, and the literal PICK/ROLL authentication instructions. -/
theorem stage (crypto : Bytecode.Crypto) (data : Fin 44 → Bytes) (w : Fin 8 → Nat)
    (encoded : ∀ index : Fin 8, data ⟨5 * index.val, by omega⟩ = ScriptNum.encode (w index))
    (bounded : ∀ index, w index ≤ 113) (index : Fin 11)
    {pool next : Stack} {selected : Bytes} (poolLength : pool.length = 113 - index.val)
    (selectedAt : takeSigned pool (raw w index - (numbers index.succ).length) = some (selected, next))
    (hashed : crypto.hash (block index).pick (data (authSlot index)) = selected) :
    Bytecode.run crypto ((blockCode (block index)).map Bytecode.liftOp)
      ((numbers index.castSucc).map data ++ (pool ++ (slots index.castSucc).map data)) =
      some ((numbers index.succ).map data ++ (next ++ (slots index.succ).map data)) := by
  have nextLength : next.length = 112 - index.val := by
    have shorter := takeSigned_length selectedAt
    have bound := index.isLt
    omega
  have fetched := fetch_correct crypto data pool _ poolLength _ (fixed_bounds index).1 (fetch_certificate index)
  have joined := join_correct crypto data w encoded bounded index (pool ++ (fetchedSlots index).map data)
  have rolled := pool_roll crypto ((numbers index.succ).map data) ((fetchedSlots index).map data)
    (by simpa only [List.length_map] using selectedAt) (raw_small w bounded index)
  have depth := (auth_certificate index).1
  have authSmall : Selection.Small (ScriptNum.encode
      (1 + ((numbers index.succ).map data ++ next).length + authRelative index : Nat)) := by
    apply number_small
    have upper := (fixed_bounds index).2
    simp only [List.length_append, List.length_map, nextLength]
    omega
  have auth : Bytecode.run crypto ((authCode (block index).pick (block index).authDepth).map Bytecode.liftOp)
      (selected :: ((numbers index.succ).map data ++ (next ++ (fetchedSlots index).map data))) =
      some ((numbers index.succ).map data ++ (next ++ (slots index.succ).map data)) := by
    have depthEq : (block index).authDepth =
        1 + ((numbers index.succ).map data ++ next).length + authRelative index := by
      simpa only [List.length_append, List.length_map, nextLength, Nat.add_assoc] using depth
    cases pickEq : (block index).pick with
    | false =>
      have removed := (auth_certificate index).2
      simp only [pickEq, Bool.false_eq_true, ↓reduceIte] at removed
      have performed := authenticate_move crypto ((numbers index.succ).map data ++ next)
        selected (data (authSlot index))
        (remove_map data (removeAt_of_takeAtDepth removed)) (by simpa only [pickEq] using hashed) authSmall
      simpa only [depthEq, pickEq, List.append_assoc] using performed
    | true =>
      have facts := (auth_certificate index).2
      simp only [pickEq, ↓reduceIte] at facts
      have read : ((fetchedSlots index).map data)[authRelative index]? = some (data (authSlot index)) := by
        rw [List.getElem?_map, facts.1]
        rfl
      have performed := authenticate_copy crypto ((numbers index.succ).map data ++ next)
        ((fetchedSlots index).map data) selected (data (authSlot index)) (authRelative index)
        read (by simpa only [pickEq] using hashed) authSmall
      simpa only [depthEq, pickEq, List.append_assoc, facts.2] using performed
  simp only [blockCode, List.map_append, Bytecode.run_append, fetched, Option.bind_some, joined]
  simpa only [List.map_cons, List.map_nil, Bytecode.liftOp, Bytecode.run,
    Bytecode.execInstruction, rolled, Option.bind_some] using auth


/-- The adjacent fixed stages, ending after all eleven removals. -/
inductive Schedule : Fin 12 → List (Fin 11) → Prop
  | done : Schedule 11 []
  | step (index : Fin 11) {rest : List (Fin 11)} (tail : Schedule index.succ rest) :
      Schedule index.castSucc (index :: rest)

theorem full_schedule : Schedule 0 (List.finRange 11) := by
  exact .step 0 (.step 1 (.step 2 (.step 3 (.step 4 (.step 5
    (.step 6 (.step 7 (.step 8 (.step 9 (.step 10 .done))))))))))

def picked (crypto : Bytecode.Crypto) (data : Fin 44 → Bytes) (index : Fin 11) : Bytes :=
  crypto.hash (block index).pick (data (authSlot index))

def depths (w : Fin 8 → Nat) (indices : List (Fin 11)) : List (Int × Nat) :=
  indices.map (fun index => (raw w index, (numbers index.succ).length))

/-- The recursive composition consumes only the successful original pool
path; no byte-program execution is included in the premise. -/
theorem stages (crypto : Bytecode.Crypto) (data : Fin 44 → Bytes) (w : Fin 8 → Nat)
    (encoded : ∀ index : Fin 8, data ⟨5 * index.val, by omega⟩ = ScriptNum.encode (w index))
    (bounded : ∀ index, w index ≤ 113)
    {index : Fin 12} {indices : List (Fin 11)} (schedule : Schedule index indices)
    {pool rest : Stack} (poolLength : pool.length = 113 - index.val)
    (path : poolRun pool (depths w indices) = some (indices.map (picked crypto data), rest)) :
    Bytecode.run crypto ((indices.flatMap (fun index => blockCode (block index))).map Bytecode.liftOp)
      ((numbers index).map data ++ (pool ++ (slots index).map data)) =
      some (rest ++ (slots 11).map data) := by
  induction schedule generalizing pool with
  | done =>
    have same : pool = rest := by simpa only [depths, List.map_nil, poolRun, Option.some.injEq, Prod.mk.injEq, true_and] using path
    subst pool
    rfl
  | step index tail ih =>
    obtain ⟨next, removed, continued⟩ := poolRun_cons_success path
    have nextLength : next.length = 113 - index.succ.val := by
      have smaller := takeSigned_length removed
      have bound := index.isLt
      simp only [Fin.val_succ, Fin.val_castSucc] at *
      omega
    have first := stage crypto data w encoded bounded index poolLength removed rfl
    rw [List.flatMap_cons, List.map_append, Bytecode.run_append, first]
    exact ih nextLength continued

theorem depths_eq (w : Fin 8 → Nat) : depths w (List.finRange 11) = depthPlan w := by
  simp [depths, List.finRange_succ, raw, signedDepths, numbers, depthPlan,
    PQSB.tagJoin1, PQSB.tagJoin2, PQSB.tagJoin3]

theorem program_eq : (List.finRange 11).flatMap (fun index => blockCode (block index)) =
    programCode selectionProgram := by rfl

theorem regroup_inverse {selected rest : Stack} {es : Fin 8 → Bytes} {ts : Fin 3 → Bytes} {remaining : Stack}
    (grouped : regroup (selected, rest) = some (es, ts, remaining)) :
    selected = selectedOrder es ts ∧ rest = remaining := by
  unfold regroup at grouped
  split at grouped
  next t0 e0 e1 t1 e2 t2 e3 e4 e5 e6 e7 remaining =>
    have same := Option.some.inj grouped
    cases same
    simp_all [selectedOrder]
  next => contradiction

theorem pool_path {pool rest : Stack} {w : Fin 8 → Nat} {es : Fin 8 → Bytes} {ts : Fin 3 → Bytes}
    (path : PQSB.tagPoolRunDepth pool w = some (es, ts, rest)) :
    poolRun pool (depthPlan w) = some (selectedOrder es ts, rest) := by
  rw [← regroup_poolRun] at path
  obtain ⟨⟨selected, remaining⟩, run, grouped⟩ := Option.bind_eq_some_iff.mp path
  obtain ⟨rfl, rfl⟩ := regroup_inverse grouped
  exact run


theorem compose_ops (crypto : Bytecode.Crypto) (first second : List Op)
    (input middle output : Stack)
    (left : Bytecode.run crypto (first.map Bytecode.liftOp) input = some middle)
    (right : Bytecode.run crypto (second.map Bytecode.liftOp) middle = some output) :
    Bytecode.run crypto ((first ++ second).map Bytecode.liftOp) input = some output := by
  rw [List.map_append, Bytecode.run_append, left]
  exact right

attribute [local irreducible] Bytecode.run

/-- Composition and cleanup with the byte vector kept abstract. -/
theorem data_selection (crypto : Bytecode.Crypto) (data : Fin 44 → Bytes) (w : Fin 8 → Nat)
    (encoded : ∀ index : Fin 8, data ⟨5 * index.val, by omega⟩ = ScriptNum.encode (w index))
    (bounded : ∀ index, w index ≤ 113) {pool remaining : Stack}
    (poolLength : pool.length = 113)
    (model : poolRun pool (depths w (List.finRange 11)) =
      some ((List.finRange 11).map (picked crypto data), remaining)) :
    Bytecode.run crypto (selectionOps.map Bytecode.liftOp)
      (pool ++ (slots 0).map data) = some ((slots 11).map data) := by
  have executed := stages crypto data w encoded bounded full_schedule poolLength model
  rw [program_eq] at executed
  have remainingLength : remaining.length = 102 := by
    have count := poolRun_length model
    simp only [depths, List.length_map, List.length_finRange] at count
    omega
  change Bytecode.run crypto ((programCode selectionProgram).map Bytecode.liftOp)
      (pool ++ (slots 0).map data) = some (remaining ++ (slots 11).map data) at executed
  exact compose_ops crypto (programCode selectionProgram) (List.replicate 51 .drop2)
    _ _ _ executed (cleanup crypto 51 remaining ((slots 11).map data) remainingLength)

/-- Read the actual assembled witness, rather than substitute a separately
chosen list with the same lengths. -/
def data (frames : Fin 8 → Frame) (w : Fin 8 → Nat) (tags : Fin 3 → Bytes)
    (ordinary : Bytes) (index : Fin 44) : Bytes :=
  (WitnessAssembly.stack frames w tags ordinary)[index.val]'(by rw [WitnessAssembly.stack_length]; exact index.isLt)

theorem data_initial (frames : Fin 8 → Frame) (w : Fin 8 → Nat) (tags : Fin 3 → Bytes) (ordinary : Bytes) :
    (slots 0).map (data frames w tags ordinary) = WitnessAssembly.stack frames w tags ordinary := by
  rw [initial_slots]
  apply List.ext_getElem (by simp [WitnessAssembly.stack_length])
  intro index left right
  simp only [List.getElem_map, List.getElem_finRange, data, Fin.val_cast]

theorem data_encoded (frames : Fin 8 → Frame) (w : Fin 8 → Nat) (tags : Fin 3 → Bytes) (ordinary : Bytes)
    (index : Fin 8) : data frames w tags ordinary ⟨5 * index.val, by omega⟩ = ScriptNum.encode (w index) := by
  fin_cases index <;> rfl

theorem data_final (frames : Fin 8 → Frame) (w : Fin 8 → Nat) (tags : Fin 3 → Bytes) (ordinary : Bytes) :
    (slots 11).map (data frames w tags ordinary) = (List.ofFn frames).flatMap Frame.stack ++ [ordinary] := by
  simp [slots, data, WitnessAssembly.stack, Frame.stack, List.ofFn_succ]

theorem data_picked (crypto : Bytecode.Crypto) (frames : Fin 8 → Frame) (w : Fin 8 → Nat)
    (tags : Fin 3 → Bytes) (ordinary : Bytes) :
    (List.finRange 11).map (picked crypto (data frames w tags ordinary)) =
      selectedOrder (fun index => crypto.hash true (frames index).opening)
        (fun index => crypto.hash false (tags index)) := by rfl

/-- A valid model path for the actual witness hashes executes the full
selection bytecode and removes exactly the102 surviving pool entries. -/
theorem selection (crypto : Bytecode.Crypto) (frames : Fin 8 → Frame) (w : Fin 8 → Nat)
    (tags : Fin 3 → Bytes) (ordinary : Bytes) {pool remaining : Stack}
    (poolLength : pool.length = 113) (bounded : ∀ index, w index ≤ 113)
    (path : PQSB.tagPoolRunDepth pool w = some
      ((fun index => crypto.hash true (frames index).opening), (fun index => crypto.hash false (tags index)), remaining)) :
    Bytecode.run crypto (selectionOps.map Bytecode.liftOp)
      (pool ++ WitnessAssembly.stack frames w tags ordinary) =
      some ((List.ofFn frames).flatMap Frame.stack ++ [ordinary]) := by
  have model := pool_path path
  rw [← depths_eq, ← data_picked crypto frames w tags ordinary] at model
  have executed := data_selection crypto (data frames w tags ordinary) w
    (data_encoded frames w tags ordinary) bounded poolLength model
  rw [data_initial, data_final] at executed
  exact executed


/-- The original-index tag plan supplies every pool selection and the exact
small witness numbers. Mapping to commitments does not require injectivity. -/
theorem indexed (crypto : Bytecode.Crypto) (commitment : Fin 113 → Bytes)
    (frames : Fin 8 → Frame) (w : Fin 8 → Nat) (tags : Fin 3 → Bytes) (ordinary : Bytes)
    (openings : Fin 8 → Fin 113) (tagIndices : Fin 3 → Fin 113) (remaining : List (Fin 113))
    (plan : PQSB.tagPoolRun (List.finRange 113) openings tagIndices = some (w, remaining))
    (openingHash : ∀ index, crypto.hash true (frames index).opening = commitment (openings index))
    (tagHash : ∀ index, crypto.hash false (tags index) = commitment (tagIndices index)) :
    Bytecode.run crypto (selectionOps.map Bytecode.liftOp)
      ((List.finRange 113).map commitment ++ WitnessAssembly.stack frames w tags ordinary) =
      some ((List.ofFn frames).flatMap Frame.stack ++ [ordinary]) := by
  have path := PQSB.tagPoolRunDepth_of_tagPoolRun plan
  have mapped := tagPoolRunDepth_map commitment (List.finRange 113) w
  rw [path, Option.map_some] at mapped
  apply selection crypto frames w tags ordinary (by simp)
  · intro index
    simpa only [List.length_finRange] using PQSB.tagPoolRun_numbers_le plan index
  · simpa only [Function.comp_def, ← funext openingHash, ← funext tagHash] using mapped

/-- Successful first-plan/cap source assembly executes commitment selection.
The premises mention only the actual hash relation between a reference root
and its SHA-derived tag, not a selected execution or a verifier result. -/
theorem built (crypto : Bytecode.Crypto) (references : Fin 113 → ReferenceOpening)
    (tagHash : ∀ index, crypto.hash false (referenceTag (references index)) = crypto.hash true (references index).bytes)
    (openings : Fin 8 → Fin 113) (frames : Fin 8 → Frame) (ordinary script : Bytes)
    (oldLeft : Option Nat) {output : List Bytes}
    (returned : (WitnessAssembly.build references openings frames ordinary script oldLeft).data = some output) :
    ∃ witness,
      Transaction.splitWitness output = some (script, witness) ∧
      Bytecode.run crypto (selectionOps.map Bytecode.liftOp)
        ((List.finRange 113).map (fun index => crypto.hash true (references index).bytes) ++ witness) =
        some ((List.ofFn (WitnessAssembly.bindOpenings references openings frames)).flatMap Frame.stack ++ [ordinary]) := by
  obtain ⟨plan, planned, capped, left, path, count, rfl⟩ :=
    WitnessAssembly.build_success references openings frames ordinary script oldLeft output returned
  refine ⟨_, WitnessAssembly.split_wire _ _ _ _ _, ?_⟩
  apply indexed crypto (fun index => crypto.hash true (references index).bytes)
    (WitnessAssembly.bindOpenings references openings frames) plan.solution.numbers
    (fun group => referenceTag (references (plan.solution.tags group))) ordinary openings
    plan.solution.tags plan.solution.rest path
  · intro index
    rfl
  · intro index
    exact tagHash _

end PQSBImprove.Generator.WitnessSelection
