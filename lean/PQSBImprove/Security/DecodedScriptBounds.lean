/- Bounds from the actual byte decoder, without an encoding witness. Every
accepted token consumes at least one byte; literal data pushes and numeric
pushes fit the element limit, and every separator stores a suffix of bounded
length. Unsupported opcodes and truncated pushes remain explicit failures.
These statements concern the existing witness-v0 opcode subset interpreter,
not an extension to unsupported Bitcoin Script instructions. -/
import PQSBImprove.Security.BoundedScript
import PQSBImprove.Security.EffectfulScript

namespace PQSBImprove.Security.DecodedScriptBounds
open Selection Segwit Resources

theorem byte_one {bytes rest : Bytes} {instruction : Bytecode.Instruction}
    (decoded : Bytecode.decodeOne bytes = some (instruction, rest)) :
    rest.length < bytes.length ∧ LiteralBounded (.base instruction) := by
  cases bytes with
  | nil => simp [Bytecode.decodeOne] at decoded
  | cons byte tail =>
    simp only [Bytecode.decodeOne] at decoded
    split at decoded
    · cases decoded
      simp [LiteralBounded]
    · split at decoded
      · split at decoded
        · cases decoded
          simp only [List.length_cons, List.length_drop, LiteralBounded, List.length_take]
          omega
        · contradiction
      · split at decoded
        · have width := scriptNum_length ((byte.toNat - 80 : Nat) : Int) (by simp; omega)
          have same : ((byte.toNat - 80 : Nat) : Int) = (byte.toNat : Int) - 80 := by omega
          rw [same] at width
          cases decoded
          simp only [List.length_cons, LiteralBounded]
          omega
        · split at decoded <;>
            simp only [Option.map_some, Option.map_none, Option.some.injEq, Prod.mk.injEq] at decoded
          all_goals try contradiction
          all_goals
            rcases decoded with ⟨rfl, rfl⟩
            simp [LiteralBounded]

theorem one {bytes rest : Bytes} {token : Token}
    (decoded : Segwit.decodeOne bytes = some (token, rest)) :
    rest.length < bytes.length ∧ LiteralBounded token ∧
      BoundedScript.ContextValid (fun suffix => suffix.length ≤ bytes.length) token := by
  cases bytes with
  | nil => simp [Segwit.decodeOne] at decoded
  | cons byte tail =>
    simp only [Segwit.decodeOne] at decoded
    split at decoded
    · cases decoded
      simp [LiteralBounded, BoundedScript.ContextValid]
    · split at decoded
      · cases decoded
        simp [LiteralBounded, BoundedScript.ContextValid]
      · cases basic : Bytecode.decodeOne (byte :: tail) with
        | none => simp [basic] at decoded
        | some pair =>
          rcases pair with ⟨instruction, next⟩
          simp only [basic, Option.map_some, Option.some.injEq, Prod.mk.injEq] at decoded
          rcases decoded with ⟨rfl, rfl⟩
          exact ⟨(byte_one basic).1, (byte_one basic).2, trivial⟩

theorem context_mono {token : Token} {small large : Nat} (bound : small ≤ large)
    (valid : BoundedScript.ContextValid (fun suffix => suffix.length ≤ small) token) :
    BoundedScript.ContextValid (fun suffix => suffix.length ≤ large) token := by
  cases token with
  | base _ | check => trivial
  | separator suffix => exact valid.trans bound

theorem fuel {budget : Nat} {bytes : Bytes} {code : List Token}
    (decoded : Segwit.decodeFuel budget bytes = some code) :
    code.length ≤ bytes.length ∧
      (∀ token ∈ code, LiteralBounded token) ∧
      (∀ token ∈ code, BoundedScript.ContextValid (fun suffix => suffix.length ≤ bytes.length) token) := by
  induction budget generalizing bytes code with
  | zero =>
    cases bytes with
    | nil =>
      have empty : code = [] := by simpa [Segwit.decodeFuel] using decoded.symm
      subst code
      simp
    | cons _ _ => simp [Segwit.decodeFuel] at decoded
  | succ budget ih =>
    cases bytes with
    | nil =>
      have empty : code = [] := by simpa [Segwit.decodeFuel] using decoded.symm
      subst code
      simp
    | cons byte tail =>
      cases first : Segwit.decodeOne (byte :: tail) with
      | none => simp [Segwit.decodeFuel, first] at decoded
      | some pair =>
        rcases pair with ⟨token, rest⟩
        cases later : Segwit.decodeFuel budget rest with
        | none => simp [Segwit.decodeFuel, first, later] at decoded
        | some next =>
          have exactCode : code = token :: next := by
            simpa [Segwit.decodeFuel, first, later] using decoded.symm
          subst code
          obtain ⟨progress, literal, context⟩ := one first
          obtain ⟨length, literals, contexts⟩ := ih later
          simp only [List.length_cons] at progress
          refine ⟨by simp only [List.length_cons]; omega, ?_, ?_⟩
          · intro value member
            rcases List.mem_cons.mp member with rfl | member
            · exact literal
            · exact literals value member
          · intro value member
            rcases List.mem_cons.mp member with rfl | member
            · exact context
            · exact context_mono (Nat.le_of_lt progress) (contexts value member)

theorem decoded {bytes : Bytes} {code : List Token}
    (accepted : Segwit.decode bytes = some code) :
    code.length ≤ bytes.length ∧
      (∀ token ∈ code, LiteralBounded token) ∧
      (∀ token ∈ code, BoundedScript.ContextValid (fun suffix => suffix.length ≤ bytes.length) token) :=
  fuel accepted

/-- Agreement for any byte script accepted by the actual subset decoder;
unsupported byte scripts reject on both sides without further premises. -/
theorem execute_eq (left right : Crypto)
    (hashBound : ∀ mode input, (left.hash mode input).length ≤ 520)
    (hashSame : ∀ mode input, input.length ≤ 520 → left.hash mode input = right.hash mode input)
    (bytes : Bytes)
    (verifySame : ∀ context, context.length ≤ bytes.length → ∀ signature pub,
      left.verify context signature pub = right.verify context signature pub)
    (witness : Stack) (bounded : ItemsBounded witness) :
    execute left bytes witness = execute right bytes witness := by
  cases parsed : Segwit.decode bytes with
  | none => simp [execute, parsed]
  | some code =>
    rw [execute_eq_run left witness parsed, execute_eq_run right witness parsed]
    obtain ⟨_, literals, contexts⟩ := decoded parsed
    exact BoundedScript.run_eq left right (fun context => context.length ≤ bytes.length)
      hashSame verifySame hashBound code literals contexts ⟨witness, bytes⟩ le_rfl bounded

theorem token_cost (hashes verifies : Nat) (token : Token) :
    EffectfulScript.tokenCost hashes verifies token ≤ max hashes verifies := by
  cases token with
  | base instruction =>
    cases instruction with
    | push _ => simp [EffectfulScript.tokenCost, EffectfulScript.instructionCost]
    | op op => cases op <;> simp [EffectfulScript.tokenCost, EffectfulScript.instructionCost, EffectfulScript.opCost]
  | separator _ | check => simp [EffectfulScript.tokenCost]

theorem cost_length (hashes verifies : Nat) (code : List Token) :
    EffectfulScript.cost hashes verifies code ≤ max hashes verifies * code.length := by
  induction code with
  | nil => simp [EffectfulScript.cost]
  | cons token rest ih =>
    have head := token_cost hashes verifies token
    simp only [EffectfulScript.cost, List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ] at *
    omega

theorem decoded_cost (hashes verifies : Nat) (bytes : Bytes) :
    ((Segwit.decode bytes).map (EffectfulScript.cost hashes verifies)).getD 0 ≤
      max hashes verifies * bytes.length := by
  cases parsed : Segwit.decode bytes with
  | none => simp
  | some code =>
    simp only [Option.map_some, Option.getD_some]
    exact (cost_length hashes verifies code).trans (Nat.mul_le_mul_left _ (decoded parsed).1)

end PQSBImprove.Security.DecodedScriptBounds
