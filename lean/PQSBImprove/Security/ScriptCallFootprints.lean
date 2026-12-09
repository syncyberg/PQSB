/- Upper coverage of every actual Script query by its actual hash and
signature calls, including early rejection. Weighted call counts are bounded
by parsed syntax, so the fixed expected script needs no successful-execution
premise for its eight HASH160, three RIPEMD160 and 33 verification limits. -/
import PQSBImprove.Security.ScriptVerifyCalls
import PQSBImprove.Security.ExpectedScriptCost

namespace PQSBImprove.Security.ScriptCallFootprints
open OracleComp OracleSpec Selection Segwit

variable {Query : Type} {spec : OracleSpec Query}

def hashes (crypto : EffectfulScript.Crypto spec) (answer : (q : Query) → spec q)
    (calls : List (Bool × Bytes)) : QueryLog spec :=
  calls.flatMap fun call => tableQueryLog (crypto.hash call.1 call.2) answer

def verifies (crypto : EffectfulScript.Crypto spec) (answer : (q : Query) → spec q)
    (calls : List ScriptVerifyCalls.Call) : QueryLog spec :=
  calls.flatMap fun call => tableQueryLog (crypto.verify call.1 call.2.1 call.2.2) answer

theorem step (crypto : EffectfulScript.Crypto spec) (answer : (q : Query) → spec q)
    (token : Token) (state : State) :
    tableQueryLog (EffectfulScript.exec crypto token state) answer ⊆
      hashes crypto answer (ScriptHashCalls.atStep token state) ++
      verifies crypto answer (ScriptVerifyCalls.atStep token state) := by
  rcases state with ⟨stack, context⟩
  cases token with
  | separator suffix => simp [EffectfulScript.exec, tableQueryLog, runLog_pure]
  | check =>
    cases stack with
    | nil => simp [EffectfulScript.exec, tableQueryLog, runLog_pure]
    | cons pub rest => cases rest with
      | nil => simp [EffectfulScript.exec, tableQueryLog, runLog_pure]
      | cons signature rest =>
        simp only [EffectfulScript.exec, tableQueryLog, runLog_map, hashes, verifies,
          ScriptHashCalls.atStep, ScriptVerifyCalls.atStep, List.flatMap_nil,
          List.flatMap_cons, List.append_nil, List.nil_append, List.Subset.refl]
  | base instruction =>
    cases instruction with
    | push value => simp [EffectfulScript.exec, EffectfulScript.execInstruction, tableQueryLog, runLog_pure]
    | op op =>
      cases op with
      | hash mode =>
        cases stack <;> simp [EffectfulScript.exec, EffectfulScript.execInstruction, EffectfulScript.execOp,
          tableQueryLog, runLog_map, hashes, verifies, ScriptHashCalls.atStep, ScriptVerifyCalls.atStep]
      | check =>
        cases stack with
        | nil => simp [EffectfulScript.exec, EffectfulScript.execInstruction, EffectfulScript.execOp,
            tableQueryLog, runLog_pure]
        | cons pub rest => cases rest <;>
            simp [EffectfulScript.exec, EffectfulScript.execInstruction, EffectfulScript.execOp,
              tableQueryLog, runLog_map, hashes, verifies, ScriptHashCalls.atStep, ScriptVerifyCalls.atStep]
      | _ =>
        simp [EffectfulScript.exec, EffectfulScript.execInstruction, EffectfulScript.execOp,
          tableQueryLog, runLog_pure]

theorem run (crypto : EffectfulScript.Crypto spec) (answer : (q : Query) → spec q)
    (code : List Token) (state : State) :
    tableQueryLog (EffectfulScript.run crypto code state) answer ⊆
      hashes crypto answer (ScriptHashCalls.calls (crypto.eval answer) code state) ++
      verifies crypto answer (ScriptVerifyCalls.calls (crypto.eval answer) code state) := by
  induction code generalizing state with
  | nil => simp [EffectfulScript.run, tableQueryLog, runLog_pure]
  | cons token rest ih =>
    rw [EffectfulScript.run, tableQueryLog_bind, EffectfulScript.exec_eval]
    cases next : Segwit.exec (crypto.eval answer) token state with
    | none =>
      simpa only [tableQueryLog, runLog_pure, List.append_nil, ScriptHashCalls.calls,
        ScriptVerifyCalls.calls, next, hashes, verifies, List.flatMap_append, List.flatMap_nil,
        List.append_nil] using step crypto answer token state
    | some output =>
      intro entry member
      have target :
          entry ∈ (hashes crypto answer (ScriptHashCalls.atStep token state) ++
            hashes crypto answer (ScriptHashCalls.calls (crypto.eval answer) rest output)) ++
          (verifies crypto answer (ScriptVerifyCalls.atStep token state) ++
            verifies crypto answer (ScriptVerifyCalls.calls (crypto.eval answer) rest output)) := by
        rcases List.mem_append.mp member with head | tail
        · have present := step crypto answer token state head
          simp only [List.mem_append] at present ⊢
          tauto
        · have present := ih output tail
          simp only [List.mem_append] at present ⊢
          tauto
      simpa only [ScriptHashCalls.calls, ScriptVerifyCalls.calls, next, hashes, verifies,
        List.flatMap_append] using target

theorem script (crypto : EffectfulScript.Crypto spec) (answer : (q : Query) → spec q)
    (scriptBytes : Bytes) (witness : Stack) :
    tableQueryLog (EffectfulScript.accepts crypto scriptBytes witness) answer ⊆
      hashes crypto answer (ScriptHashCalls.scriptCalls (crypto.eval answer) scriptBytes witness) ++
      verifies crypto answer (ScriptVerifyCalls.scriptCalls (crypto.eval answer) scriptBytes witness) := by
  simp only [EffectfulScript.accepts, tableQueryLog, runLog_map]
  cases decoded : Segwit.decode scriptBytes with
  | none => simp [EffectfulScript.execute, decoded, runLog_pure]
  | some code =>
    simpa only [EffectfulScript.execute, decoded, ScriptHashCalls.scriptCalls, ScriptVerifyCalls.scriptCalls, tableQueryLog]
      using run crypto answer code ⟨witness, scriptBytes⟩

def callWeight (hashWeight : Bool → Nat) (verifyWeight : Nat)
    (hashCalls : List (Bool × Bytes)) (verifyCalls : List ScriptVerifyCalls.Call) : Nat :=
  (hashCalls.map fun call => hashWeight call.1).sum + verifyCalls.length * verifyWeight

theorem step_weight (hashWeight : Bool → Nat) (verifyWeight : Nat) (token : Token) (state : State) :
    callWeight hashWeight verifyWeight (ScriptHashCalls.atStep token state) (ScriptVerifyCalls.atStep token state) ≤
      ExpectedScriptCost.tokenWeight hashWeight verifyWeight token := by
  rcases state with ⟨stack, context⟩
  cases token with
  | separator suffix => simp [callWeight, ScriptHashCalls.atStep, ScriptVerifyCalls.atStep, ExpectedScriptCost.tokenWeight]
  | check =>
    cases stack with
    | nil => simp [callWeight, ScriptHashCalls.atStep, ScriptVerifyCalls.atStep, ExpectedScriptCost.tokenWeight]
    | cons first rest => cases rest <;>
        simp [callWeight, ScriptHashCalls.atStep, ScriptVerifyCalls.atStep, ExpectedScriptCost.tokenWeight]
  | base instruction =>
    cases instruction with
    | push value => simp [callWeight, ScriptHashCalls.atStep, ScriptVerifyCalls.atStep, ExpectedScriptCost.tokenWeight,
        ExpectedScriptCost.instructionWeight]
    | op op =>
      cases op <;> cases stack with
      | nil => simp [callWeight, ScriptHashCalls.atStep, ScriptVerifyCalls.atStep, ExpectedScriptCost.tokenWeight,
          ExpectedScriptCost.instructionWeight, ExpectedScriptCost.opWeight]
      | cons first rest => cases rest <;>
          simp [callWeight, ScriptHashCalls.atStep, ScriptVerifyCalls.atStep, ExpectedScriptCost.tokenWeight,
            ExpectedScriptCost.instructionWeight, ExpectedScriptCost.opWeight]

theorem run_weight (hashWeight : Bool → Nat) (verifyWeight : Nat) (crypto : Segwit.Crypto)
    (code : List Token) (state : State) :
    callWeight hashWeight verifyWeight (ScriptHashCalls.calls crypto code state) (ScriptVerifyCalls.calls crypto code state) ≤
      ExpectedScriptCost.weight hashWeight verifyWeight code := by
  induction code generalizing state with
  | nil => simp [callWeight, ScriptHashCalls.calls, ScriptVerifyCalls.calls, ExpectedScriptCost.weight]
  | cons token rest ih =>
    have head := step_weight hashWeight verifyWeight token state
    cases next : Segwit.exec crypto token state with
    | none =>
      simp only [ScriptHashCalls.calls, ScriptVerifyCalls.calls, next, List.append_nil,
        ExpectedScriptCost.weight, List.map_cons, List.sum_cons]
      exact head.trans (Nat.le_add_right _ _)
    | some output =>
      have tail := ih output
      simp only [ScriptHashCalls.calls, ScriptVerifyCalls.calls, next, callWeight,
        List.map_append, List.sum_append, List.length_append, Nat.add_mul,
        ExpectedScriptCost.weight, List.map_cons, List.sum_cons] at *
      omega

theorem full_weight (hashWeight : Bool → Nat) (verifyWeight : Nat) (crypto : Segwit.Crypto)
    (pool : Bytecode.CommitmentPool) {first : Nat} (supported : first ∈ [55,56,57,58])
    (pub : Bytes) (pubFits : pub.length ≤ 75) (witness : Stack) :
    callWeight hashWeight verifyWeight
      (ScriptHashCalls.scriptCalls crypto (fullBytes pool first pub) witness)
      (ScriptVerifyCalls.scriptCalls crypto (fullBytes pool first pub) witness) ≤
      8 * hashWeight true + 3 * hashWeight false + 33 * verifyWeight := by
  have bound : callWeight hashWeight verifyWeight
      (ScriptHashCalls.scriptCalls crypto (fullBytes pool first pub) witness)
      (ScriptVerifyCalls.scriptCalls crypto (fullBytes pool first pub) witness) ≤
      ((Segwit.decode (fullBytes pool first pub)).map (ExpectedScriptCost.weight hashWeight verifyWeight)).getD 0 := by
    cases decoded : Segwit.decode (fullBytes pool first pub) with
    | none => simp [ScriptHashCalls.scriptCalls, ScriptVerifyCalls.scriptCalls, decoded, callWeight]
    | some code =>
      simpa only [ScriptHashCalls.scriptCalls, ScriptVerifyCalls.scriptCalls, decoded, Option.map_some, Option.getD_some]
        using run_weight hashWeight verifyWeight crypto code ⟨witness, fullBytes pool first pub⟩
  rw [ExpectedScriptCost.full_weight hashWeight verifyWeight pool supported pub pubFits] at bound
  exact bound

end PQSBImprove.Security.ScriptCallFootprints
