/- Exact syntactic query bound for the complete fixed PQSB script. All
cryptographic instructions are charged, including repeated inputs and the
ordinary final signature. No accepted-trace extraction is used for the bound. -/
import PQSBImprove.Security.OracleScript

namespace PQSBImprove.Security.ScriptQueryBudget
open Selection Segwit OracleComp OracleSpec

/-- Source instruction cost, before separator suffix decoration. -/
def instructionCost (hashes verifies : Nat) : Instruction → Nat
  | .op op => EffectfulScript.opCost hashes verifies op
  | .data _ | .separator => 0
  | .check => verifies

def cost (hashes verifies : Nat) (code : List Instruction) : Nat :=
  (code.map (instructionCost hashes verifies)).sum

theorem decorateOne_cost (hashes verifies : Nat) (instruction : Instruction) (suffix : Bytes) :
    EffectfulScript.tokenCost hashes verifies (decorateOne instruction suffix) =
      instructionCost hashes verifies instruction := by
  cases instruction with
  | op op => cases op <;> rfl
  | data _ | separator | check => rfl

theorem decorate_cost (hashes verifies : Nat) (code : List Instruction) (tail : Bytes) :
    EffectfulScript.cost hashes verifies (decorate code tail) = cost hashes verifies code := by
  induction code with
  | nil => rfl
  | cons instruction rest ih =>
    simp only [decorate, EffectfulScript.cost, List.map_cons, List.sum_cons,
      decorateOne_cost, cost] at *
    exact congrArg (instructionCost hashes verifies instruction + ·) ih

theorem cost_append (hashes verifies : Nat) (left right : List Instruction) :
    cost hashes verifies (left ++ right) = cost hashes verifies left + cost hashes verifies right := by
  simp [cost]

theorem loaded_cost (hashes verifies : Nat) (pool : Stack) (ops : List Op) :
    cost hashes verifies (loadedOps pool ops) = (ops.map (EffectfulScript.opCost hashes verifies)).sum := by
  simp [loadedOps, cost, List.map_map, Function.comp_def, instructionCost]

theorem selection_cost : (selectionOps.map (EffectfulScript.opCost 2 8)).sum = 22 := by
  decide +kernel

theorem gate_cost (limit : Nat) : cost 2 8 (gateCode limit) = 32 := by rfl

theorem gates_cost (lengths : List Nat) : cost 2 8 (gatesCode lengths) = 32 * lengths.length := by
  induction lengths with
  | nil => rfl
  | cons limit lengths ih =>
    simp only [gatesCode, List.flatMap_cons, cost_append, gate_cost] at *
    simp only [List.length_cons]
    omega

/-- Eleven commitment hashes, 32 gate signature checks and one final signature
check cost at most 286 calls using the conservative 2/8 primitive bounds. -/
theorem program_cost (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) :
    cost 2 8 (program (Bytecode.poolBytes pool) (limits first) pub) = 286 := by
  simp only [program, tailCode, cost_append, loaded_cost, selection_cost, gates_cost]
  have length : (limits first).length = 8 := by simp [limits]
  have final : cost 2 8 (finalCode pub) = 8 := rfl
  rw [length, final]

attribute [local irreducible] fullBytes

/-- This bound holds on every answer path, not only accepted executions. -/
theorem accepts_bound {bound : Nat} (terminal : ByteDoubleHash.Input bound → TypedHashChain.Terminal)
    (context : Sighash.Context) (pool : Bytecode.CommitmentPool) {first : Nat}
    (supported : first ∈ [55, 56, 57, 58]) (pub : Bytes) (pubFits : pub.length ≤ 75) (witness : Stack) :
    IsTotalQueryBound
      (EffectfulScript.accepts (OracleScript.crypto terminal context) (fullBytes pool first pub) witness) 286 := by
  have bounded := OracleScript.accepts_budget (bound := bound) terminal context (fullBytes pool first pub) witness
  simpa only [decode_full pool supported pub pubFits, Option.map_some, Option.getD_some,
    decorate_cost, program_cost] using bounded

end PQSBImprove.Security.ScriptQueryBudget
