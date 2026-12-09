/- Fixed occurrence layout of the source witness during the eleven selection
stages. Certificates quantify over every stage of the fixed schedule, while
all witness bytes and all pool entries remain arbitrary. -/
import PQSBImprove.Generator.WitnessSelectionPrimitives

namespace PQSBImprove.Generator.WitnessSelectionLayout
open Selection Segwit WitnessSelectionPrimitives

def numbers : Fin 12 → List (Fin 44) :=
  ![[],
    [0, 5, 30],
    [5, 30],
    [30],
    [10, 25, 30],
    [25, 30],
    [15, 20, 25, 30],
    [20, 25, 30],
    [25, 30],
    [30],
    [],
    []]

def slots : Fin 12 → List (Fin 44) :=
  ![[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43],
    [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 43],
    [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 43],
    [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 43],
    [1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 43],
    [1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 43],
    [1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 23, 24, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36, 37, 38, 39, 43],
    [1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 23, 24, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36, 37, 38, 39, 43],
    [1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 23, 24, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36, 37, 38, 39, 43],
    [1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 23, 24, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36, 37, 38, 39, 43],
    [1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 23, 24, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36, 37, 38, 39, 43],
    [1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 23, 24, 26, 27, 28, 29, 31, 32, 33, 34, 36, 37, 38, 39, 43]]

def fetchedNumbers : Fin 11 → List (Fin 44) :=
  ![[0, 5, 30],
    [0, 5, 30],
    [5, 30],
    [10, 25, 30],
    [10, 25, 30],
    [15, 20, 25, 30],
    [15, 20, 25, 30],
    [20, 25, 30],
    [25, 30],
    [30],
    [35]]

def fetchedSlots : Fin 11 → List (Fin 44) :=
  ![[1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43],
    [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 43],
    [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 43],
    [1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 43],
    [1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 43],
    [1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 23, 24, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 43],
    [1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 23, 24, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36, 37, 38, 39, 43],
    [1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 23, 24, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36, 37, 38, 39, 43],
    [1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 23, 24, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36, 37, 38, 39, 43],
    [1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 23, 24, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36, 37, 38, 39, 43],
    [1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 23, 24, 26, 27, 28, 29, 31, 32, 33, 34, 36, 37, 38, 39, 43]]

def authSlot : Fin 11 → Fin 44 := ![42, 2, 7, 41, 12, 40, 17, 22, 27, 32, 37]

def authRelative : Fin 11 → Nat := ![39, 1, 5, 36, 9, 33, 13, 17, 21, 25, 29]

def block (index : Fin 11) : Block := selectionProgram[index.val]'(by have := index.isLt; exact this)

def fetchLayout (count : Nat) : List Nat → List (Fin 44) → List (Fin 44) → Option (List (Fin 44) × List (Fin 44))
  | [], top, bottom => some (top, bottom)
  | depth :: rest, top, bottom =>
      if top.length + count ≤ depth then do
        let (slot, after) ← takeAtDepth bottom (depth - top.length - count)
        fetchLayout count rest (slot :: top) after
      else none

theorem fetch_certificate : ∀ index : Fin 11,
    fetchLayout (113 - index.val) (block index).fetches (numbers index.castSucc) (slots index.castSucc) =
      some (fetchedNumbers index, fetchedSlots index) := by decide +kernel

theorem auth_certificate : ∀ index : Fin 11,
    (block index).authDepth = 1 + (numbers index.succ).length + (112 - index.val) + authRelative index ∧
    (if (block index).pick then
      (fetchedSlots index)[authRelative index]? = some (authSlot index) ∧ fetchedSlots index = slots index.succ
    else takeAtDepth (fetchedSlots index) (authRelative index) = some (authSlot index, slots index.succ)) := by
  decide +kernel

theorem initial_slots : slots 0 = List.finRange 44 := by decide +kernel

theorem remove_map {A B : Type} (f : A → B) {depth : Nat} {input output : List A} {value : A}
    (removed : RemoveAt depth input value output) : RemoveAt depth (input.map f) (f value) (output.map f) := by
  induction removed with
  | zero => exact .zero _ _
  | succ head removed ih => exact .succ (f head) ih

/-- The fixed layout evaluator is interpreted by real numeric pushes and
ROLLs around an arbitrary pool, preserving every byte and occurrence. -/
theorem fetch_correct (crypto : Bytecode.Crypto) (data : Fin 44 → Bytes) (pool : Stack)
    (count : Nat) (poolLength : pool.length = count) (depths : List Nat)
    (small : ∀ depth ∈ depths, depth < 256)
    {top bottom nextTop nextBottom : List (Fin 44)}
    (computed : fetchLayout count depths top bottom = some (nextTop, nextBottom)) :
    Bytecode.run crypto ((fetchCode depths).map Bytecode.liftOp)
      (top.map data ++ (pool ++ bottom.map data)) =
      some (nextTop.map data ++ (pool ++ nextBottom.map data)) := by
  induction depths generalizing top bottom with
  | nil =>
    have same := Option.some.inj computed
    cases same
    rfl
  | cons depth depths ih =>
    simp only [fetchLayout] at computed
    split at computed
    next positive =>
      obtain ⟨pair, removed, continued⟩ := Option.bind_eq_some_iff.mp computed
      rcases pair with ⟨slot, after⟩
      have headLength : (top.map data ++ pool).length + (depth - top.length - count) = depth := by
        simp only [List.length_append, List.length_map, poolLength]
        omega
      have fixed := fixed_fetch crypto (top.map data ++ pool)
        (remove_map data (removeAt_of_takeAtDepth removed))
        (number_small _ (by rw [headLength]; have bound := small depth (by simp); omega))
      rw [headLength] at fixed
      rw [fetchCode, List.flatMap_cons, List.map_append, Bytecode.run_append]
      rw [show top.map data ++ (pool ++ bottom.map data) = (top.map data ++ pool) ++ bottom.map data by simp only [List.append_assoc], fixed]
      simpa only [fetchCode, List.map_cons, List.cons_append, List.append_assoc, Option.bind_some] using
        ih (fun value member => small value (by simp [member])) continued
    next => contradiction

end PQSBImprove.Generator.WitnessSelectionLayout
