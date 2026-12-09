/- Exact signed-integer bitwise sequence assignment in source solver.py
search.accept. The integer is not truncated before the host packing guard. -/
module
public import Mathlib.Data.Int.Bitwise

@[expose] public section
namespace PQSBImprove.Generator.SolverSequence

def sequence (first : Nat) (job : Int) : Int := Int.lor 0x80000000 ((first : Int) + job)

theorem bit (first : Nat) (job : Int) (index : Nat) :
    Int.testBit (sequence first job) index =
      (Int.testBit 0x80000000 index || Int.testBit ((first : Int) + job) index) :=
  Int.testBit_lor _ _ _

/-- The source's disable-relative-locktime bit is set before any range check. -/
theorem no_relative (first : Nat) (job : Int) : Int.testBit (sequence first job) 31 = true := by
  rw [bit]
  have flag : Int.testBit 0x80000000 31 = true := by decide +kernel
  rw [flag, Bool.true_or]

end PQSBImprove.Generator.SolverSequence
