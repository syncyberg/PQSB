/- Constructive byte-interpreter transitions for the honest selection path.
Pool removals retain occurrence indices, and numeric size checks are proved
for the actual signed intermediates rather than omitted from the interpreter.
No selection execution or acceptance predicate is assumed. -/
import PQSBImprove.Generator.SourceGate

namespace PQSBImprove.Generator.WitnessSelectionPrimitives
open Selection Segwit

theorem small_certificate : ∀ value : Fin 256,
    Selection.Small (ScriptNum.encode (value.val : Int)) ∧ Selection.Small (ScriptNum.encode (-(value.val : Int))) := by
  unfold Selection.Small
  decide +kernel

theorem number_small (value : Int) (bounded : -256 < value ∧ value < 256) :
    Selection.Small (ScriptNum.encode value) := by
  rcases le_total 0 value with positive | negative
  · have bound : value.toNat < 256 := by omega
    simpa only [Int.toNat_of_nonneg positive] using (small_certificate ⟨value.toNat, bound⟩).1
  · have bound : (-value).toNat < 256 := by omega
    simpa only [Int.toNat_of_nonneg (by omega : 0 ≤ -value), neg_neg] using
      (small_certificate ⟨(-value).toNat, bound⟩).2

theorem roll_encoded (crypto : Bytecode.Crypto) (value : Int) (input : Stack)
    (small : Selection.Small (ScriptNum.encode value)) (positive : 0 ≤ value) :
    Bytecode.execOp crypto .roll (ScriptNum.encode value :: input) = fixedRoll value.toNat input := by
  simp only [Selection.Small] at small
  simp only [Bytecode.execOp, ScriptNum.decode_encode, small, positive, and_self, ↓reduceIte]

theorem fixed_fetch (crypto : Bytecode.Crypto) (head : Stack)
    {input output : Stack} {value : Bytes} {depth : Nat}
    (removed : RemoveAt depth input value output)
    (small : Selection.Small (ScriptNum.encode (head.length + depth : Nat))) :
    Bytecode.run crypto ([.push (head.length + depth), .roll].map Bytecode.liftOp)
      (head ++ input) = some (value :: (head ++ output)) := by
  simp only [Selection.Small] at small
  have rolled := fixedRoll_iff.mpr ⟨value, head ++ output, removed.append_left head, rfl⟩
  simp only [List.map_cons, List.map_nil, Bytecode.liftOp, Bytecode.run,
    Bytecode.execInstruction, Bytecode.execOp, ScriptNum.decode_encode,
    Int.natCast_nonneg, small, and_self, ↓reduceIte, Int.toNat_natCast,
    rolled, Option.bind_some]

theorem fixed_fetch_then (crypto : Bytecode.Crypto) (head : Stack)
    {input output : Stack} {value : Bytes} {depth : Nat} (code : List Op)
    (removed : RemoveAt depth input value output)
    (small : Selection.Small (ScriptNum.encode (head.length + depth : Nat))) :
    Bytecode.run crypto (([Op.push (head.length + depth), .roll] ++ code).map Bytecode.liftOp)
      (head ++ input) = Bytecode.run crypto (code.map Bytecode.liftOp) (value :: (head ++ output)) := by
  rw [List.map_append, Bytecode.run_append, fixed_fetch crypto head removed small]
  rfl

theorem pool_roll (crypto : Bytecode.Crypto) (top bottom : Stack)
    {pool next : Stack} {raw : Int} {selected : Bytes}
    (selectedAt : takeSigned pool (raw - top.length) = some (selected, next))
    (small : Selection.Small (ScriptNum.encode raw)) :
    Bytecode.execOp crypto .roll (ScriptNum.encode raw :: (top ++ (pool ++ bottom))) =
      some (selected :: (top ++ (next ++ bottom))) := by
  unfold takeSigned at selectedAt
  split at selectedAt
  next positive =>
    have index : raw.toNat = top.length + (raw - top.length).toNat := by omega
    rw [roll_encoded crypto raw _ small (by omega), index]
    exact fixedRoll_iff.mpr ⟨_, _, ((removeAt_of_takeAtDepth selectedAt).append_right bottom).append_left top, rfl⟩
  next => contradiction

theorem pair_join (crypto : Bytecode.Crypto) (x y : Int) (rest : Stack)
    (sx : Selection.Small (ScriptNum.encode x)) (sy : Selection.Small (ScriptNum.encode y))
    (difference : Selection.Small (ScriptNum.encode (y - x))) :
    Bytecode.run crypto ((joinCode .pair).map Bytecode.liftOp)
      (ScriptNum.encode x :: ScriptNum.encode y :: rest) =
      some (ScriptNum.encode (y - x).natAbs :: ScriptNum.encode x :: ScriptNum.encode y :: rest) := by
  simp only [Selection.Small] at sx sy difference
  simp [joinCode, Bytecode.liftOp, Bytecode.run, Bytecode.execInstruction,
    Bytecode.execOp, ScriptNum.decode_encode, sx, sy, difference]

theorem triple_join (crypto : Bytecode.Crypto) (x y z : Int) (rest : Stack)
    (sx : Selection.Small (ScriptNum.encode x)) (sy : Selection.Small (ScriptNum.encode y))
    (sz : Selection.Small (ScriptNum.encode z)) (difference : Selection.Small (ScriptNum.encode (y - x))) :
    Bytecode.run crypto ((joinCode .triple).map Bytecode.liftOp)
      (ScriptNum.encode x :: ScriptNum.encode y :: ScriptNum.encode z :: rest) =
      some (ScriptNum.encode (z - y + x) :: ScriptNum.encode x :: ScriptNum.encode y :: ScriptNum.encode z :: rest) := by
  simp only [Selection.Small] at sx sy sz difference
  have arithmetic : z - (y - x) = z - y + x := by omega
  simp [joinCode, Bytecode.liftOp, Bytecode.run, Bytecode.execInstruction,
    Bytecode.execOp, ScriptNum.decode_encode, sx, sy, sz, difference, arithmetic]

theorem authenticate_copy (crypto : Bytecode.Crypto) (head input : Stack)
    (selected opening : Bytes) (depth : Nat)
    (read : input[depth]? = some opening) (hashed : crypto.hash true opening = selected)
    (small : Selection.Small (ScriptNum.encode (1 + head.length + depth : Nat))) :
    Bytecode.run crypto ((authCode true (1 + head.length + depth)).map Bytecode.liftOp)
      (selected :: (head ++ input)) = some (head ++ input) := by
  simp only [Selection.Small] at small
  have fetched : (selected :: (head ++ input))[1 + head.length + depth]? = some opening := by
    rw [show 1 + head.length + depth = (head.length + depth) + 1 by omega,
      List.getElem?_cons_succ, List.getElem?_append_right (by omega)]
    simpa using read
  simp only [authCode, ↓reduceIte, List.map_cons, List.map_nil,
    Bytecode.liftOp, Bytecode.run, Bytecode.execInstruction,
    Bytecode.execOp, ScriptNum.decode_encode, small, Int.natCast_nonneg,
    and_self, Int.toNat_natCast, fetched, Option.map_some, Option.bind_some, hashed]

theorem authenticate_move (crypto : Bytecode.Crypto) (head : Stack)
    {input output : Stack} (selected opening : Bytes) {depth : Nat}
    (removed : RemoveAt depth input opening output) (hashed : crypto.hash false opening = selected)
    (small : Selection.Small (ScriptNum.encode (1 + head.length + depth : Nat))) :
    Bytecode.run crypto ((authCode false (1 + head.length + depth)).map Bytecode.liftOp)
      (selected :: (head ++ input)) = some (head ++ output) := by
  simp only [Selection.Small] at small
  have rolled : fixedRoll (1 + head.length + depth) (selected :: (head ++ input)) =
      some (opening :: selected :: (head ++ output)) := by
    exact fixedRoll_iff.mpr ⟨opening, selected :: (head ++ output),
      (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        (removed.append_left (selected :: head))), rfl⟩
  simp only [authCode, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil,
    Bytecode.liftOp, Bytecode.run, Bytecode.execInstruction,
    Bytecode.execOp, ScriptNum.decode_encode, small, Int.natCast_nonneg,
    and_self, Int.toNat_natCast, rolled, Option.bind_some, hashed]

/-- Fixed cleanup consumes exactly the surviving original commitments. -/
theorem cleanup (crypto : Bytecode.Crypto) (count : Nat) (pool rest : Stack)
    (length : pool.length = 2 * count) :
    Bytecode.run crypto ((List.replicate count Op.drop2).map Bytecode.liftOp)
      (pool ++ rest) = some rest := by
  induction count generalizing pool with
  | zero => have empty := List.length_eq_zero_iff.mp length; subst pool; rfl
  | succ count ih =>
    match pool with
    | [] => simp at length
    | [_] => simp at length; omega
    | first :: second :: pool =>
      have shorter : pool.length = 2 * count := by simp only [List.length_cons] at length; omega
      simpa only [List.replicate_succ, List.map_cons, Bytecode.liftOp, List.cons_append,
        Bytecode.run, Bytecode.execInstruction, Bytecode.execOp, Option.bind_some] using ih pool shorter

end PQSBImprove.Generator.WitnessSelectionPrimitives
