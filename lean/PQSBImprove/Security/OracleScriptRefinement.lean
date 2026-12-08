/- Whole-script refinement of the charged SHA/RIPEMD interpreter to the
reference transaction algorithms. Finite byte bounds apply to actual
components, every reachable stack hash and every separator-context preimage.
The theorem retains the full returned state and failure behavior. -/
import PQSBImprove.Security.OracleScript
import PQSBImprove.Security.BoundedScript

namespace PQSBImprove.Security.OracleScriptRefinement
open OracleComp OracleSpec Selection Segwit Transaction Sighash
open TypedHashChain ByteOracleDomains ByteDoubleHash

variable {bound : Nat}

def reference (tables : FullTables bound) (context : Context) : Segwit.Crypto :=
  ((OraclePrimitives.algorithms tables).environment context).backend.crypto

theorem reference_hash_bound (tables : FullTables bound) (context : Context) (mode : Bool) (input : Bytes) :
    ((reference tables context).hash mode input).length ≤ 520 := by
  change (List.ofFn ((OraclePrimitives.algorithms tables).scriptHash mode input)).length ≤ 520
  simp

/-- Agreement is required only for stack elements that can actually reach a
hash instruction; their resource invariant is proved by BoundedScript. -/
theorem hash_eq (stackFits : 520 ≤ bound) (tables : FullTables bound) (context : Context)
    (mode : Bool) (input : Bytes) (fits : input.length ≤ 520) :
    (reference tables context).hash mode input =
      ((OracleScript.crypto tables.2 context).eval tables.1).hash mode input := by
  exact (OracleScript.hash_eval (by omega) tables context mode input (fits.trans stackFits)).symm

theorem execute_encoded_eval (stackFits : 520 ≤ bound) (tables : FullTables bound) (context : Context)
    (fits : OraclePrimitives.ComponentFits (bound := bound) context)
    (code : List Instruction) (encodable : ∀ instruction ∈ code, Encodable instruction)
    (scriptFits : 156 + compactWidth (encode code).length + (encode code).length ≤ bound)
    (witness : Stack) (bounded : Resources.ItemsBounded witness) :
    evalWithAnswerFn (QueryImpl.ofFn tables.1)
      (EffectfulScript.execute (OracleScript.crypto tables.2 context) (encode code) witness) =
      Segwit.execute (reference tables context) (encode code) witness := by
  rw [EffectfulScript.execute_eval]
  symm
  apply BoundedScript.execute_encoded_eq (reference tables context)
    ((OracleScript.crypto tables.2 context).eval tables.1)
    (reference_hash_bound tables context) (hash_eq stackFits tables context)
    code encodable
  · intro suffix shorter signature pub
    have width := compactWidth_mono shorter
    exact (OracleScript.verify_eval (by omega) tables context fits suffix (by omega) signature pub).symm
  · exact bounded

/-- The original generated fixed script has no additional program-validity
premise: its encoding certificate supplies that part of the refinement. -/
theorem execute_eval (stackFits : 520 ≤ bound) (tables : FullTables bound) (context : Context)
    (fits : OraclePrimitives.ComponentFits (bound := bound) context)
    (pool : Bytecode.CommitmentPool) {first : Nat} (supported : first ∈ [55, 56, 57, 58])
    (pub : Bytes) (pubFits : pub.length ≤ 75)
    (scriptFits : CanonicalFields.blockBound pool first pub ≤ bound)
    (witness : Stack) (bounded : Resources.ItemsBounded witness) :
    evalWithAnswerFn (QueryImpl.ofFn tables.1)
      (EffectfulScript.execute (OracleScript.crypto tables.2 context) (fullBytes pool first pub) witness) =
      Segwit.execute (reference tables context) (fullBytes pool first pub) witness :=
  execute_encoded_eval stackFits tables context fits _
    (program_encodable _ (Bytecode.poolBytes_digest pool) _ (limits_small supported) pub pubFits)
    scriptFits witness bounded

theorem accepts_eval (stackFits : 520 ≤ bound) (tables : FullTables bound) (context : Context)
    (fits : OraclePrimitives.ComponentFits (bound := bound) context)
    (pool : Bytecode.CommitmentPool) {first : Nat} (supported : first ∈ [55, 56, 57, 58])
    (pub : Bytes) (pubFits : pub.length ≤ 75)
    (scriptFits : CanonicalFields.blockBound pool first pub ≤ bound)
    (witness : Stack) (bounded : Resources.ItemsBounded witness) :
    evalWithAnswerFn (QueryImpl.ofFn tables.1)
      (EffectfulScript.accepts (OracleScript.crypto tables.2 context) (fullBytes pool first pub) witness) =
      Segwit.accepts (reference tables context) (fullBytes pool first pub) witness := by
  simp only [EffectfulScript.accepts, evalWithAnswerFn_map,
    execute_eval stackFits tables context fits pool supported pub pubFits scriptFits witness bounded,
    Segwit.accepts]
  cases Segwit.execute (reference tables context) (fullBytes pool first pub) witness <;> rfl

end PQSBImprove.Security.OracleScriptRefinement
