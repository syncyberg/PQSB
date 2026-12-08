/- Concrete charged primitives attached to the exact effectful Script
interpreter. Fixing the independent RIPEMD table routes only literal SHA
queries to the raw simulator, preserving the original complete observations.
Bounded primitive refinement is explicit: this module does not identify the
total failure-aware interpreter with native Script on oversized inputs. -/
import PQSBImprove.Security.OraclePrimitives
import PQSBImprove.Security.EffectfulScript

namespace PQSBImprove.Security.OracleScript
open OracleComp OracleSpec Selection Segwit Transaction Sighash
open TypedHashChain ByteOracleDomains ByteDoubleHash

variable {bound : Nat} {Result : Type}

def fullCrypto (context : Context) : EffectfulScript.Crypto (SharedBaseQueries.RawSpec bound) :=
  ⟨OraclePrimitives.hashBytes, OraclePrimitives.verify context⟩

/-- RIPEMD answers come from one fixed table. Every SHA request retains its
actual input bytes, including 32-byte inputs and canonical preimages. -/
def route (terminal : Input bound → Terminal) :
    QueryImpl (SharedBaseQueries.RawSpec bound) (OracleComp (byteSpec bound)) :=
  ⟨fun query => match query with
    | .inl input => embedMiddle <$> liftM ((byteSpec bound).query input)
    | .inr (_, input) => pure (embedTerminal (terminal input))⟩

def compile (terminal : Input bound → Terminal) (client : OracleComp (SharedBaseQueries.RawSpec bound) Result) :
    OracleComp (byteSpec bound) Result := simulateQ (route terminal) client

theorem route_eval (source : Input bound → Middle) (terminal : Input bound → Terminal)
    (query : FullInput bound) :
    evalWithAnswerFn (QueryImpl.ofFn source) (route terminal query) = liftFull (source, terminal) query := by
  cases query with
  | inl input => rfl
  | inr pair => rfl

theorem compile_eval (source : Input bound → Middle) (terminal : Input bound → Terminal)
    (client : OracleComp (SharedBaseQueries.RawSpec bound) Result) :
    evalWithAnswerFn (QueryImpl.ofFn source) (compile terminal client) =
      evalWithAnswerFn (QueryImpl.ofFn (liftFull (source, terminal))) client := by
  rw [compile, evalWithAnswerFn_simulateQ]
  congr 1
  ext query
  exact route_eval source terminal query

/-- The full base-interface log, including RIPEMD reads, remains available
as part of the unchanged client result when logging precedes compilation. -/
theorem compile_observations (source : Input bound → Middle) (terminal : Input bound → Terminal)
    (client : OracleComp (SharedBaseQueries.RawSpec bound) Result) :
    evalWithAnswerFn (QueryImpl.ofFn source) (compile terminal client.withQueryLog) =
      (evalWithAnswerFn (QueryImpl.ofFn (liftFull (source, terminal))) client,
        tableQueryLog client (liftFull (source, terminal))) := by
  rw [compile_eval, evalWithAnswerFn_withQueryLog]
  rfl

theorem compile_budget (terminal : Input bound → Terminal)
    (client : OracleComp (SharedBaseQueries.RawSpec bound) Result) (queries : Nat)
    (bounded : IsTotalQueryBound client queries) : IsTotalQueryBound (compile terminal client) queries := by
  apply bounded.simulateQ_of_step
  intro query
  cases query <;> simp [route, IsTotalQueryBound]

def crypto (terminal : Input bound → Terminal) (context : Context) : EffectfulScript.Crypto (byteSpec bound) :=
  ⟨fun mode input => compile terminal (OraclePrimitives.hashBytes mode input),
   fun script signature pub => compile terminal (OraclePrimitives.verify context script signature pub)⟩

theorem crypto_eval (source : Input bound → Middle) (terminal : Input bound → Terminal) (context : Context) :
    (crypto terminal context).eval source = (fullCrypto context).eval (liftFull (source, terminal)) := by
  apply congrArg₂ Segwit.Crypto.mk
  · funext mode input
    exact compile_eval source terminal (OraclePrimitives.hashBytes mode input)
  · funext script signature pub
    exact compile_eval source terminal (OraclePrimitives.verify context script signature pub)

theorem hash_eval (enough : 32 ≤ bound) (tables : FullTables bound) (context : Context)
    (mode : Bool) (input : Bytes) (fits : input.length ≤ bound) :
    ((crypto tables.2 context).eval tables.1).hash mode input =
      List.ofFn ((OraclePrimitives.algorithms tables).scriptHash mode input) := by
  change evalWithAnswerFn _ (compile _ _) = _
  rw [compile_eval]
  exact OraclePrimitives.hashBytes_eval enough tables mode input fits

theorem verify_eval (enough : 32 ≤ bound) (tables : FullTables bound) (context : Context)
    (fits : OraclePrimitives.ComponentFits (bound := bound) context) (script : Bytes)
    (scriptFits : 156 + compactWidth script.length + script.length ≤ bound) (signature pub : Bytes) :
    ((crypto tables.2 context).eval tables.1).verify script signature pub =
      ((OraclePrimitives.algorithms tables).environment context).backend.crypto.verify script signature pub := by
  change evalWithAnswerFn _ (compile _ _) = _
  rw [compile_eval]
  exact OraclePrimitives.verify_eval enough tables context fits script scriptFits signature pub

theorem hash_budget (terminal : Input bound → Terminal) (context : Context) (mode : Bool) (input : Bytes) :
    IsTotalQueryBound ((crypto terminal context).hash mode input) 2 :=
  compile_budget terminal _ 2 (OraclePrimitives.hashBytes_budget mode input)

theorem verify_budget (terminal : Input bound → Terminal) (context : Context) (script signature pub : Bytes) :
    IsTotalQueryBound ((crypto terminal context).verify script signature pub) 8 :=
  compile_budget terminal _ 8 (OraclePrimitives.verify_budget context script signature pub)

/-- The executable state, separator suffix and failure behavior are exactly
preserved under the same typed SHA/RIPEMD tables. -/
theorem run_eval (tables : FullTables bound) (context : Context) (code : List Token) (state : State) :
    evalWithAnswerFn (QueryImpl.ofFn tables.1) (EffectfulScript.run (crypto tables.2 context) code state) =
      Segwit.run ((fullCrypto context).eval (liftFull tables)) code state := by
  rw [EffectfulScript.run_eval, crypto_eval]

theorem accepts_budget (terminal : Input bound → Terminal) (context : Context) (script : Bytes) (witness : Stack) :
    IsTotalQueryBound (EffectfulScript.accepts (crypto terminal context) script witness)
      (((Segwit.decode script).map (EffectfulScript.cost 2 8)).getD 0) :=
  EffectfulScript.accepts_bound (crypto terminal context) 2 8
    (hash_budget terminal context) (verify_budget terminal context) script witness

end PQSBImprove.Security.OracleScript
