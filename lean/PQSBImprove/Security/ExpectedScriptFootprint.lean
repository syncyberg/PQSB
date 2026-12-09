/- A proved fresh SHA-query budget for a public memoized execution of the
fixed expected script. All logical calls and their chronological answers
remain in the returned log. The footprint shares the transaction's four
component digests across all checks and retains actual parsed hash types,
including rejecting paths. This does not change any whole-spend bound. -/
import PQSBImprove.Security.PrimitiveFootprints
import PQSBImprove.Security.ScriptCallFootprints
import PQSBImprove.Security.MemoizedQueries

namespace PQSBImprove.Security.ExpectedScriptFootprint
open OracleComp OracleSpec Selection Segwit Transaction Sighash
open TypedHashChain ByteOracleDomains ByteDoubleHash SourceScanTrace

variable {bound : Nat}

private theorem log_length {Input : Type} {Values : Input → Type} {Result : Type}
    (client : OracleComp (ofFn Values) Result) (table : ∀ input, Values input) (queries : Nat)
    (bounded : IsTotalQueryBound client queries) : (tableQueryLog client table).length ≤ queries := by
  induction client using OracleComp.inductionOn generalizing queries with
  | pure value => simp
  | query_bind input next ih =>
    obtain ⟨positive, nextBound⟩ := isTotalQueryBound_query_bind_iff.mp bounded
    have smaller := ih (table input) _ (nextBound (table input))
    rw [tableQueryLog_query_bind, List.length_cons]
    omega

private theorem flat_length {A B : Type} (f : A → List B) (weight : A → Nat) (values : List A)
    (each : ∀ value ∈ values, (f value).length ≤ weight value) :
    (values.flatMap f).length ≤ (values.map weight).sum := by
  induction values with
  | nil => simp
  | cons value rest ih =>
    have head := each value (by simp)
    have tail := ih (fun value member => each value (by simp [member]))
    simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
    omega

/-- One same-table receipt list covers every Script query. The component
list is included once, even though execution retains every repeated read. -/
def footprint (enough : 32 ≤ bound) (tables : FullTables bound) (context : Context)
    (script : Bytes) (witness : Stack) : QueryLog (byteSpec bound) :=
  let crypto := OracleScript.crypto tables.2 context
  ScriptCallFootprints.hashes crypto tables.1
      (ScriptHashCalls.scriptCalls (crypto.eval tables.1) script witness) ++
    PrimitiveFootprints.components enough tables context ++
    (ScriptVerifyCalls.scriptCalls (crypto.eval tables.1) script witness).flatMap
      (fun call => PrimitiveFootprints.signature enough tables context call.1 call.2.1)

theorem coverage (enough : 32 ≤ bound) (tables : FullTables bound) (context : Context)
    (fits : OraclePrimitives.ComponentFits (bound := bound) context) (script : Bytes) (witness : Stack) :
    tableQueryLog (EffectfulScript.accepts (OracleScript.crypto tables.2 context) script witness) tables.1 ⊆
      footprint enough tables context script witness := by
  intro entry member
  have covered := ScriptCallFootprints.script (OracleScript.crypto tables.2 context) tables.1 script witness member
  rcases List.mem_append.mp covered with hashed | verified
  · exact List.mem_append_left _ (List.mem_append_left _ hashed)
  · obtain ⟨call, present, member⟩ := List.mem_flatMap.mp verified
    have primitive : entry ∈ PrimitiveFootprints.components enough tables context ++
        PrimitiveFootprints.signature enough tables context call.1 call.2.1 :=
      PrimitiveFootprints.verify_footprint enough tables context fits call.1 call.2.1 call.2.2 member
    rcases List.mem_append.mp primitive with component | message
    · exact List.mem_append_left _ (List.mem_append_right _ component)
    · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨call, present, message⟩)

/-- The actual HASH160 reads contribute at most eight cells, the shared
component list at most eight, and 33 actual signature calls at most 66. -/
theorem length_le (enough : 32 ≤ bound) (tables : FullTables bound) (context : Context)
    (pool : Bytecode.CommitmentPool) {first : Nat} (supported : first ∈ [55,56,57,58])
    (pub : Bytes) (pubFits : pub.length ≤ 75) (witness : Stack) :
    (footprint enough tables context (fullBytes pool first pub) witness).length ≤ 82 := by
  let crypto := OracleScript.crypto tables.2 context
  let hashCalls := ScriptHashCalls.scriptCalls (crypto.eval tables.1) (fullBytes pool first pub) witness
  let verifyCalls := ScriptVerifyCalls.scriptCalls (crypto.eval tables.1) (fullBytes pool first pub) witness
  have hashes := flat_length
    (fun call : Bool × Bytes => tableQueryLog (crypto.hash call.1 call.2) tables.1)
    (fun call => if call.1 then 1 else 0) hashCalls (fun call _ =>
      log_length _ _ _ (ExpectedScriptCost.hash_compile_bound tables.2 context call.1 call.2))
  have messages := flat_length
    (fun call : ScriptVerifyCalls.Call => PrimitiveFootprints.signature enough tables context call.1 call.2.1)
    (fun _ => 2) verifyCalls (fun call _ => PrimitiveFootprints.signature_length enough tables context call.1 call.2.1)
  have components := PrimitiveFootprints.components_length enough tables context
  have total := ScriptCallFootprints.full_weight (fun mode => if mode then 1 else 0) 2
    (crypto.eval tables.1) pool supported pub pubFits witness
  change (hashCalls.map (fun call => if call.1 then 1 else 0)).sum + verifyCalls.length * 2 ≤ 74 at total
  simp only [List.map_const', List.sum_replicate, smul_eq_mul] at messages
  change (ScriptCallFootprints.hashes crypto tables.1 hashCalls ++
    PrimitiveFootprints.components enough tables context ++
    verifyCalls.flatMap (fun call => PrimitiveFootprints.signature enough tables context call.1 call.2.1)).length ≤ 82
  simp only [List.length_append]
  change (ScriptCallFootprints.hashes crypto tables.1 hashCalls).length ≤ _ at hashes
  omega

/-- This is an actual public compiler with no answer-table parameter. It
returns the original Bool and complete chronological logical SHA log. -/
def program (terminal : Input bound → Terminal) (context : Context) (script : Bytes) (witness : Stack) :=
  MemoizedQueries.publicProgram (EffectfulScript.accepts (OracleScript.crypto terminal context) script witness)

theorem program_eval (tables : FullTables bound) (context : Context) (script : Bytes) (witness : Stack) :
    (evalWithAnswerFn (QueryImpl.ofFn tables.1) (program tables.2 context script witness)).1 =
      (evalWithAnswerFn (QueryImpl.ofFn tables.1)
        (EffectfulScript.accepts (OracleScript.crypto tables.2 context) script witness),
       tableQueryLog (EffectfulScript.accepts (OracleScript.crypto tables.2 context) script witness) tables.1) :=
  MemoizedQueries.public_eval _ _

attribute [local irreducible] fullBytes EffectfulScript.accepts

/-- All answer paths, including rejection, obey the external 82-query
budget. Repeated logical queries remain in the program's returned log. -/
theorem program_bound (enough : 32 ≤ bound) (terminal : Input bound → Terminal) (context : Context)
    (fits : OraclePrimitives.ComponentFits (bound := bound) context)
    (pool : Bytecode.CommitmentPool) {first : Nat} (supported : first ∈ [55,56,57,58])
    (pub : Bytes) (pubFits : pub.length ≤ 75) (witness : Stack) :
    IsTotalQueryBound (program terminal context (fullBytes pool first pub) witness) 82 := by
  classical
  apply MemoizedQueries.program_bound_of_footprint
  intro table _
  have covered := coverage enough (table, terminal) context fits (fullBytes pool first pub) witness
  have size := length_le enough (table, terminal) context pool supported pub pubFits witness
  have included :
      ((∅ : (byteSpec bound).QueryCache).uncached
        ((tableQueryLog (EffectfulScript.accepts (OracleScript.crypto terminal context)
          (fullBytes pool first pub) witness) table).map Sigma.fst)) ⊆
      ((footprint enough (table, terminal) context (fullBytes pool first pub) witness).map Sigma.fst).toFinset := by
    intro input member
    have original := (QueryCache.mem_uncached.mp member).1
    obtain ⟨entry, present, same⟩ := List.mem_map.mp original
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨entry, covered present, same⟩)
  exact (Finset.card_le_card included).trans
    ((List.toFinset_card_le _).trans (by simpa only [List.length_map] using size))

end PQSBImprove.Security.ExpectedScriptFootprint
