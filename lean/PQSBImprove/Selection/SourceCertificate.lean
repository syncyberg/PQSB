/- Source-byte certificate for the pinned Python-generated selection prefix.
The external check_source.py compares this literal with the real generator. -/
module
public import PQSBImprove.Selection.VerifiedSelection
@[expose] public section
namespace PQSBImprove.Selection

/-- Canonical literal pushes for the constants used in this template. -/
def encodeLiteral (n : Nat) : List UInt8 :=
  if n = 0 then [0] else if n ≤ 16 then [UInt8.ofNat (0x50 + n)]
  else if n < 128 then [1, UInt8.ofNat n]
  else [2, UInt8.ofNat n, 0]

def encodeOp : Op → List UInt8
  | .push n => encodeLiteral n
  | .roll => [0x7a]
  | .pick => [0x79]
  | .dup2 => [0x6e]
  | .dup3 => [0x6f]
  | .sub => [0x94]
  | .abs => [0x90]
  | .hash true => [0xa9]
  | .hash false => [0xa6]
  | .equal => [0x88]
  | .over => [0x78]
  | .size => [0x82]
  | .check => [0xad]
  | .drop2 => [0x6d]

def sourceSelectionBytes : List UInt8 :=
  [2, 143, 0, 122, 1, 119, 122, 1, 115, 122, 111, 148, 148, 122, 2, 155, 0, 122, 166, 136, 122, 1, 115, 121, 169, 136, 122, 1, 117, 121, 169, 136, 2, 134, 0, 122, 1, 120, 122, 110, 148, 144, 122, 2, 149, 0, 122, 166, 136, 122, 1, 120, 121, 169, 136, 1, 127, 122, 1, 123, 122, 110, 148, 144, 122, 2, 145, 0, 122, 166, 136, 122, 1, 123, 121, 169, 136, 122, 1, 125, 121, 169, 136, 122, 1, 127, 121, 169, 136, 122, 2, 129, 0, 121, 169, 136, 2, 131, 0, 122, 122, 2, 132, 0, 121, 169, 136]

theorem source_selection_matches :
    (programCode selectionProgram).flatMap encodeOp = sourceSelectionBytes := by decide +kernel

theorem source_cleanup_matches :
    (List.replicate 51 Op.drop2).flatMap encodeOp = List.replicate 51 (0x6d : UInt8) := by decide +kernel

theorem source_first_gate_matches :
    ∀ limit ∈ [55,56,57,58], (firstGateCode limit).flatMap encodeOp =
      [0x78,0x53,0x79,0xad,0x53,0x79,0x82,1,UInt8.ofNat limit,0x88,0x78,0xad] := by
  intro limit h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> decide +kernel

end PQSBImprove.Selection
