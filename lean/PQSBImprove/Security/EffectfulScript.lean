/- Execute the exact reference Script semantics through charged cryptographic
programs. Hash and signature operations are OracleComp computations; numeric
operations, parsing and CODESEPARATOR handling remain the original definitions.
The refinement preserves failures and the entire returned stack/context. -/
import PQSBImprove.Segwit.Interpreter
import PQSBImprove.Security.TypedOracleProgram

namespace PQSBImprove.Security.EffectfulScript
open Selection Segwit OracleComp OracleSpec

variable {Query : Type} {spec : OracleSpec Query}

structure Crypto (spec : OracleSpec Query) where
  hash : Bool → Bytes → OracleComp spec Bytes
  verify : Bytes → Bytes → Bytes → OracleComp spec Bool

def Crypto.eval (crypto : Crypto spec) (answer : (query : Query) → spec query) : Segwit.Crypto :=
  ⟨fun mode input => evalWithAnswerFn (QueryImpl.ofFn answer) (crypto.hash mode input),
   fun context signature pub => evalWithAnswerFn (QueryImpl.ofFn answer) (crypto.verify context signature pub)⟩

private def dummy : Bytecode.Crypto := ⟨fun _ _ => [], fun _ _ => false⟩

/-- Only the two cryptographic opcode forms invoke effectful operations.
Other opcodes reuse the original numeric/stack implementation exactly. -/
def execOp (crypto : Crypto spec) (context : Bytes) : Op → Stack → OracleComp spec (Option Stack)
  | .hash mode, input :: rest => (fun value => some (value :: rest)) <$> crypto.hash mode input
  | .hash _, [] => pure none
  | .check, pub :: signature :: rest =>
      (fun checked => if checked then some rest else none) <$> crypto.verify context signature pub
  | .check, _ => pure none
  | op, stack => pure (Bytecode.execOp dummy op stack)

def execInstruction (crypto : Crypto spec) (context : Bytes) :
    Bytecode.Instruction → Stack → OracleComp spec (Option Stack)
  | .push bytes, stack => pure (some (bytes :: stack))
  | .op op, stack => execOp crypto context op stack

def exec (crypto : Crypto spec) : Token → State → OracleComp spec (Option State)
  | .base instruction, ⟨stack, context⟩ =>
      (fun result => result.map (fun output => ⟨output, context⟩)) <$> execInstruction crypto context instruction stack
  | .separator suffix, state => pure (some ⟨state.stack, suffix⟩)
  | .check, ⟨pub :: signature :: rest, context⟩ =>
      (fun checked => some ⟨(if checked then [1] else []) :: rest, context⟩) <$>
        crypto.verify context signature pub
  | .check, _ => pure none

def run (crypto : Crypto spec) : List Token → State → OracleComp spec (Option State)
  | [], state => pure (some state)
  | token :: rest, state => do
      let next ← exec crypto token state
      match next with
      | none => pure none
      | some next => run crypto rest next

def execute (crypto : Crypto spec) (script : Bytes) (witness : Stack) : OracleComp spec (Option State) :=
  match Segwit.decode script with
  | none => pure none
  | some code => run crypto code ⟨witness, script⟩

def accepts (crypto : Crypto spec) (script : Bytes) (witness : Stack) : OracleComp spec Bool :=
  (fun result => match result with
    | none => false
    | some state => decide (state.stack = [[1]])) <$> execute crypto script witness

/-- The pure interpretation is used only to state refinement of the actual
query program. It is not substituted as a free operation in that program. -/
theorem execOp_eval (crypto : Crypto spec) (answer : (query : Query) → spec query)
    (context : Bytes) (op : Op) (stack : Stack) :
    evalWithAnswerFn (QueryImpl.ofFn answer) (execOp crypto context op stack) =
      Bytecode.execOp ((crypto.eval answer).atContext context) op stack := by
  cases op with
  | hash mode => cases stack <;> simp [execOp, Bytecode.execOp, Crypto.eval, Segwit.Crypto.atContext]
  | check =>
    cases stack with
    | nil => rfl
    | cons pub rest =>
      cases rest with
      | nil => rfl
      | cons signature tail =>
        change evalWithAnswerFn (QueryImpl.ofFn answer)
          ((fun checked : Bool => if checked then some tail else none) <$> crypto.verify context signature pub) = _
        rw [evalWithAnswerFn_map]
        rfl
  | _ =>
    cases stack with
    | nil => rfl
    | cons first rest =>
      cases rest with
      | nil => rfl
      | cons second tail => cases tail <;> rfl

theorem execInstruction_eval (crypto : Crypto spec) (answer : (query : Query) → spec query)
    (context : Bytes) (instruction : Bytecode.Instruction) (stack : Stack) :
    evalWithAnswerFn (QueryImpl.ofFn answer) (execInstruction crypto context instruction stack) =
      Bytecode.execInstruction ((crypto.eval answer).atContext context) instruction stack := by
  cases instruction with
  | push bytes => rfl
  | op op => exact execOp_eval crypto answer context op stack

theorem exec_eval (crypto : Crypto spec) (answer : (query : Query) → spec query)
    (token : Token) (state : State) :
    evalWithAnswerFn (QueryImpl.ofFn answer) (exec crypto token state) =
      Segwit.exec (crypto.eval answer) token state := by
  obtain ⟨stack, context⟩ := state
  cases token with
  | base instruction => simp [exec, Segwit.exec, execInstruction_eval]
  | separator suffix => rfl
  | check =>
    cases stack with
    | nil => rfl
    | cons pub rest => cases rest with
      | nil => rfl
      | cons signature tail =>
        change evalWithAnswerFn (QueryImpl.ofFn answer)
          ((fun checked : Bool => some (⟨(if checked then [1] else []) :: tail, context⟩ : State)) <$>
            crypto.verify context signature pub) = _
        rw [evalWithAnswerFn_map]
        rfl

theorem run_eval (crypto : Crypto spec) (answer : (query : Query) → spec query)
    (code : List Token) (state : State) :
    evalWithAnswerFn (QueryImpl.ofFn answer) (run crypto code state) =
      Segwit.run (crypto.eval answer) code state := by
  induction code generalizing state with
  | nil => rfl
  | cons token rest ih =>
    simp only [run, evalWithAnswerFn_bind, exec_eval, Segwit.run]
    cases Segwit.exec (crypto.eval answer) token state <;> simp [ih]

theorem execute_eval (crypto : Crypto spec) (answer : (query : Query) → spec query)
    (script : Bytes) (witness : Stack) :
    evalWithAnswerFn (QueryImpl.ofFn answer) (execute crypto script witness) =
      Segwit.execute (crypto.eval answer) script witness := by
  simp only [execute, Segwit.execute]
  cases Segwit.decode script <;> simp [run_eval]

theorem accepts_eval (crypto : Crypto spec) (answer : (query : Query) → spec query)
    (script : Bytes) (witness : Stack) :
    evalWithAnswerFn (QueryImpl.ofFn answer) (accepts crypto script witness) =
      Segwit.accepts (crypto.eval answer) script witness := by
  simp only [accepts, evalWithAnswerFn_map, execute_eval, Segwit.accepts]
  cases Segwit.execute (crypto.eval answer) script witness <;> rfl


def opCost (hashes verifies : Nat) : Op → Nat
  | .hash _ => hashes
  | .check => verifies
  | _ => 0

def instructionCost (hashes verifies : Nat) : Bytecode.Instruction → Nat
  | .push _ => 0
  | .op op => opCost hashes verifies op

def tokenCost (hashes verifies : Nat) : Token → Nat
  | .base instruction => instructionCost hashes verifies instruction
  | .separator _ => 0
  | .check => verifies

def cost (hashes verifies : Nat) (code : List Token) : Nat :=
  (code.map (tokenCost hashes verifies)).sum

section Budget
variable (crypto : Crypto spec) (hashes verifies : Nat)
    (hashBound : ∀ mode input, IsTotalQueryBound (crypto.hash mode input) hashes)
    (verifyBound : ∀ context signature pub, IsTotalQueryBound (crypto.verify context signature pub) verifies)

include hashBound verifyBound in
theorem execOp_bound (context : Bytes) (op : Op) (stack : Stack) :
    IsTotalQueryBound (execOp crypto context op stack) (opCost hashes verifies op) := by
  cases op with
  | hash mode =>
    cases stack with
    | nil => trivial
    | cons input rest =>
      simpa only [execOp, opCost, IsTotalQueryBound, isQueryBound_map_iff] using hashBound mode input
  | check =>
    cases stack with
    | nil => trivial
    | cons pub rest =>
      cases rest with
      | nil => trivial
      | cons signature tail =>
        simpa only [execOp, opCost, IsTotalQueryBound, isQueryBound_map_iff] using verifyBound context signature pub
  | _ => trivial

include hashBound verifyBound in
theorem execInstruction_bound (context : Bytes) (instruction : Bytecode.Instruction) (stack : Stack) :
    IsTotalQueryBound (execInstruction crypto context instruction stack) (instructionCost hashes verifies instruction) := by
  cases instruction with
  | push bytes => trivial
  | op op => exact execOp_bound crypto hashes verifies hashBound verifyBound context op stack

include hashBound verifyBound in
theorem exec_bound (token : Token) (state : State) :
    IsTotalQueryBound (exec crypto token state) (tokenCost hashes verifies token) := by
  obtain ⟨stack, context⟩ := state
  cases token with
  | base instruction =>
    simpa only [exec, tokenCost, IsTotalQueryBound, isQueryBound_map_iff] using
      execInstruction_bound crypto hashes verifies hashBound verifyBound context instruction stack
  | separator suffix => trivial
  | check =>
    cases stack with
    | nil => trivial
    | cons pub rest =>
      cases rest with
      | nil => trivial
      | cons signature tail =>
        simpa only [exec, tokenCost, IsTotalQueryBound, isQueryBound_map_iff] using verifyBound context signature pub

include hashBound verifyBound in
/-- Every possible answer path, including failure, obeys the syntactic
sum of primitive costs. Repeated hash calls are counted each time. -/
theorem run_bound (code : List Token) (state : State) :
    IsTotalQueryBound (run crypto code state) (cost hashes verifies code) := by
  induction code generalizing state with
  | nil => trivial
  | cons token rest ih =>
    change IsTotalQueryBound (exec crypto token state >>= _) (tokenCost hashes verifies token + cost hashes verifies rest)
    apply isTotalQueryBound_bind (exec_bound crypto hashes verifies hashBound verifyBound token state)
    intro next
    cases next with
    | none => trivial
    | some state => exact ih state

include hashBound verifyBound in
theorem execute_bound (script : Bytes) (witness : Stack) :
    IsTotalQueryBound (execute crypto script witness)
      (((Segwit.decode script).map (cost hashes verifies)).getD 0) := by
  cases decoded : Segwit.decode script with
  | none => simp only [execute, decoded]; trivial
  | some code =>
    simpa only [execute, decoded, Option.map_some, Option.getD_some] using
      run_bound crypto hashes verifies hashBound verifyBound code ⟨witness, script⟩

include hashBound verifyBound in
theorem accepts_bound (script : Bytes) (witness : Stack) :
    IsTotalQueryBound (accepts crypto script witness)
      (((Segwit.decode script).map (cost hashes verifies)).getD 0) := by
  simpa only [accepts, IsTotalQueryBound, isQueryBound_map_iff] using
    execute_bound crypto hashes verifies hashBound verifyBound script witness
end Budget

end PQSBImprove.Security.EffectfulScript
