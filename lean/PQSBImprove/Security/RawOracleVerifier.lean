/- Charged native-P2WSH envelope and raw transaction verification. The actual
witness script is decoded and executed, including scripts differing from the
expected construction. Hash calls share the same bounded SHA/RIPEMD tables;
unsupported scripts and malformed envelopes retain reference rejection. -/
import PQSBImprove.Security.OracleScriptRefinement
import PQSBImprove.Security.DecodedScriptBounds
import PQSBImprove.Security.PreparedComponentBounds

namespace PQSBImprove.Security.RawOracleVerifier
open OracleComp OracleSpec Selection Segwit Transaction Sighash
open TypedHashChain ByteOracleDomains ByteDoubleHash

variable {bound : Nat}

/-- Noncryptographic witness-v0 resource and scriptSig checks. -/
def Envelope (scriptSig script : Bytes) (stack : Stack) : Prop :=
  scriptSig = [] ∧ script.length ≤ 10000 ∧ Resources.ItemsBounded stack

instance (scriptSig script : Bytes) (stack : Stack) : Decidable (Envelope scriptSig script stack) := by
  unfold Envelope Resources.ItemsBounded
  infer_instance

def sha (terminal : Input bound → Terminal) (input : Bytes) : OracleComp (byteSpec bound) (Option Middle) :=
  OracleScript.compile terminal (OraclePrimitives.sha input)

theorem sha_eval (tables : FullTables bound) (input : Bytes) (fits : input.length ≤ bound) :
    evalWithAnswerFn (QueryImpl.ofFn tables.1) (sha tables.2 input) =
      some ((OraclePrimitives.algorithms tables).sha256 input) := by
  rw [sha, OracleScript.compile_eval]
  exact OraclePrimitives.sha_eval tables input fits

theorem sha_bound (terminal : Input bound → Terminal) (input : Bytes) :
    IsTotalQueryBound (sha terminal input) 1 :=
  OracleScript.compile_budget terminal _ 1 (OraclePrimitives.sha_budget input)

def native (terminal : Input bound → Terminal) (context : Context)
    (scriptSig lockingScript : Bytes) (wire : List Bytes) : OracleComp (byteSpec bound) Bool :=
  match splitWitness wire with
  | none => pure false
  | some (script, stack) =>
    if Envelope scriptSig script stack then do
      match ← sha terminal script with
      | none => pure false
      | some value =>
        if lockingScript = [0, 32] ++ List.ofFn value then
          EffectfulScript.accepts (OracleScript.crypto terminal context) script stack
        else pure false
    else pure false

/-- A 10000-byte witness script has a BIP143 preimage of at most 10159 bytes. -/
theorem preimage_fits (large : 10159 ≤ bound) (script : Bytes) (fits : script.length ≤ 10000) :
    156 + compactWidth script.length + script.length ≤ bound := by
  have width := compactWidth_mono fits
  have exactWidth : compactWidth 10000 = 3 := by decide +kernel
  rw [exactWidth] at width
  omega

/-- Generic decoded-byte refinement also handles an adversarial witness script
that differs from the expected PQSB script. -/
theorem accepts_eval (large : 10159 ≤ bound) (tables : FullTables bound) (context : Context)
    (components : OraclePrimitives.ComponentFits (bound := bound) context)
    (script : Bytes) (fits : script.length ≤ 10000) (stack : Stack)
    (bounded : Resources.ItemsBounded stack) :
    evalWithAnswerFn (QueryImpl.ofFn tables.1)
      (EffectfulScript.accepts (OracleScript.crypto tables.2 context) script stack) =
      Segwit.accepts (OracleScriptRefinement.reference tables context) script stack := by
  have same := DecodedScriptBounds.execute_eq (OracleScriptRefinement.reference tables context)
    ((OracleScript.crypto tables.2 context).eval tables.1)
    (OracleScriptRefinement.reference_hash_bound tables context)
    (OracleScriptRefinement.hash_eq (by omega) tables context) script
    (fun suffix shorter signature pub =>
      (OracleScript.verify_eval (by omega) tables context components suffix
        (preimage_fits large suffix (shorter.trans fits)) signature pub).symm) stack bounded
  rw [EffectfulScript.accepts_eval]
  unfold Segwit.accepts
  rw [same]

theorem native_eval (large : 10159 ≤ bound) (tables : FullTables bound) (context : Context)
    (components : OraclePrimitives.ComponentFits (bound := bound) context)
    (scriptSig lockingScript : Bytes) (wire : List Bytes) :
    evalWithAnswerFn (QueryImpl.ofFn tables.1) (native tables.2 context scriptSig lockingScript wire) =
      verifyNative (OraclePrimitives.algorithms tables).sha256
        (OracleScriptRefinement.reference tables context) scriptSig lockingScript wire := by
  unfold native verifyNative
  cases splitWitness wire with
  | none => rfl
  | some pair =>
    rcases pair with ⟨script, stack⟩
    by_cases envelope : Envelope scriptSig script stack
    · simp only [envelope, ite_true, evalWithAnswerFn_bind,
        sha_eval tables script (by have := envelope.2.1; omega)]
      by_cases locking : lockingScript = p2wsh (OraclePrimitives.algorithms tables).sha256 script
      · simp [p2wsh] at locking
        simp [locking, NativeChecks, envelope.1, envelope.2.1, p2wsh,
          accepts_eval large tables context components script envelope.2.1 stack envelope.2.2]
        exact fun _ => envelope.2.2
      · simp [p2wsh] at locking
        simp [locking, NativeChecks, p2wsh]
    · simp only [envelope, ite_false, evalWithAnswerFn_pure]
      have bad : ¬ NativeChecks (OraclePrimitives.algorithms tables).sha256 scriptSig lockingScript script stack := by
        intro checked
        exact envelope ⟨checked.1, checked.2.2.1, checked.2.2.2⟩
      simp [bad]

/-- Envelope enforcement bounds even adversarial scripts on every answer path. -/
theorem native_bound (terminal : Input bound → Terminal) (context : Context)
    (scriptSig lockingScript : Bytes) (wire : List Bytes) :
    IsTotalQueryBound (native terminal context scriptSig lockingScript wire) 80001 := by
  unfold native
  cases splitWitness wire with
  | none => trivial
  | some pair =>
    rcases pair with ⟨script, stack⟩
    dsimp only
    split
    · rename_i envelope
      apply isTotalQueryBound_bind (sha_bound terminal script) (n₂ := 80000)
      intro value
      cases value with
      | none => trivial
      | some value =>
        dsimp only
        split
        · have cost := DecodedScriptBounds.decoded_cost 2 8 script
          change _ ≤ 8 * script.length at cost
          have scriptSize := envelope.2.1
          exact (OracleScript.accepts_budget terminal context script stack).mono (by omega)
        · trivial
    · trivial

/-- The source-shaped expected script and actual Prepared transaction are
computed once. Both expected and witness-script hashes are charged. -/
def generated (terminal : Input bound → Terminal) (pool : Bytecode.CommitmentPool) (first : Nat)
    (pub raw : Bytes) (index : Nat) (coins : UtxoSet) : OracleComp (byteSpec bound) Bool :=
  match Generator.Source.script (Bytecode.poolBytes pool) pub (limits first) with
  | none => pure false
  | some expected =>
    match prepare raw index coins with
    | none => pure false
    | some prepared => do
      match ← sha terminal expected with
      | none => pure false
      | some value =>
        if prepared.output.script = [0, 32] ++ List.ofFn value then
          native terminal prepared.context prepared.input.scriptSig prepared.output.script prepared.wire
        else pure false

/-- Raw parsing supplies every component bound; no independently supplied
transaction/hash context or component-size premise remains. -/
theorem generated_eval (large : 4000000 ≤ bound) (tables : FullTables bound)
    (pool : Bytecode.CommitmentPool) {first : Nat} (supported : first ∈ [55, 56, 57, 58])
    (pub : Bytes) (pubFits : pub.length ≤ 75) (raw : Bytes) (index : Nat) (coins : UtxoSet) :
    evalWithAnswerFn (QueryImpl.ofFn tables.1) (generated tables.2 pool first pub raw index coins) =
      OracleSoundness.verifyGenerated (OraclePrimitives.algorithms tables) pool first pub raw index coins := by
  unfold generated OracleSoundness.verifyGenerated
  rw [Generator.script_eq_fullBytes pool supported pub pubFits]
  cases found : prepare raw index coins with
  | none => rfl
  | some prepared =>
    have expectedSize := fullBytes_length_lt pool first pub pubFits
    simp only [evalWithAnswerFn_bind,
      sha_eval tables (fullBytes pool first pub) (by omega)]
    by_cases locking : prepared.output.script = p2wsh (OraclePrimitives.algorithms tables).sha256
        (fullBytes pool first pub)
    · have checked : prepared.output.script = [0, 32] ++
          List.ofFn ((OraclePrimitives.algorithms tables).sha256 (fullBytes pool first pub)) := locking
      simp only [checked, ite_true]
      rw [native_eval (by omega) tables prepared.context
        (PreparedComponentBounds.componentFits large prepared)]
      simp [p2wsh, OracleScriptRefinement.reference]
    · have failed : ¬ prepared.output.script = [0, 32] ++
          List.ofFn ((OraclePrimitives.algorithms tables).sha256 (fullBytes pool first pub)) := locking
      simp only [failed, ite_false, evalWithAnswerFn_pure, locking, decide_false, Bool.false_and]

/-- At most two envelope hash calls and 80000 primitive Script calls. This
coarse bound applies to the actual script, including a differing script. -/
theorem generated_bound (terminal : Input bound → Terminal) (pool : Bytecode.CommitmentPool) (first : Nat)
    (pub raw : Bytes) (index : Nat) (coins : UtxoSet) :
    IsTotalQueryBound (generated terminal pool first pub raw index coins) 80002 := by
  unfold generated
  cases Generator.Source.script (Bytecode.poolBytes pool) pub (limits first) with
  | none => trivial
  | some expected =>
    cases prepare raw index coins with
    | none => trivial
    | some prepared =>
      apply isTotalQueryBound_bind (sha_bound terminal expected) (n₂ := 80001)
      intro value
      cases value with
      | none => trivial
      | some value =>
        dsimp only
        split
        · exact native_bound terminal prepared.context prepared.input.scriptSig prepared.output.script prepared.wire
        · trivial

end PQSBImprove.Security.RawOracleVerifier
