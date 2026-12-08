/- Execute the original raw native-P2WSH verifier once, then emit metadata
from its actual accepted witness. A differing accepted script remains an
explicit P2WSH hash-collision branch. The report and one completion use only
charged source queries; raw parsing supplies the context and size bounds. -/
import PQSBImprove.Security.CheckedMetadata
import PQSBImprove.Security.RawOracleVerifier
import PQSBImprove.Security.RawCollisionBound

set_option maxRecDepth 4096

namespace PQSBImprove.Security.RawCheckedMetadata
open OracleComp OracleSpec Selection Segwit Transaction Sighash
open TypedHashChain ByteOracleDomains ByteDoubleHash CompletionExecution WitnessLocality

variable {bound : Nat}

structure Report (bound : Nat) (raw : Bytes) (index : Nat) (coins : UtxoSet) where
  prepared : Prepared raw index coins
  witness : Stack
  metadata : Metadata bound

abbrev Result (bound : Nat) (raw : Bytes) (index : Nat) (coins : UtxoSet) :=
  Bool × Option (Report bound raw index coins)

theorem script_fits (large : 4000000 ≤ bound) (pool : Bytecode.CommitmentPool) (first : Nat)
    (pub : Bytes) (pubFits : pub.length ≤ 75) : CanonicalFields.blockBound pool first pub ≤ bound :=
  RawOracleVerifier.preimage_fits (by omega) (fullBytes pool first pub)
    (Nat.le_of_lt (fullBytes_length_lt pool first pub pubFits))

/-- This stage neither reruns Script nor reads an ambient hash function.
Only actual component queries populate the finite address lookup. -/
def report (large : 4000000 ≤ bound) (terminal : Input bound → Terminal)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (raw : Bytes) (index : Nat) (coins : UtxoSet) :
    OracleComp (byteSpec bound) (Option (Report bound raw index coins)) :=
  match prepare raw index coins with
  | none => pure none
  | some prepared =>
    match splitWitness prepared.wire with
    | none => pure none
    | some (script, witness) =>
      if script = fullBytes pool first pub then
        (fun metadata => metadata.map (fun value => ⟨prepared, witness, value⟩)) <$>
          OracleScript.compile terminal (MetadataProgram.witnessProgram prepared.context pool first pub witness
            (script_fits large pool first pub pubFits) (PreparedComponentBounds.componentFits large prepared))
      else pure none

attribute [local irreducible] fullBytes EffectfulScript.accepts OracleScript.compile
attribute [local irreducible] MetadataProgram.witnessProgram
attribute [local irreducible] RawOracleVerifier.sha RawOracleVerifier.native

theorem report_budget (large : 4000000 ≤ bound) (terminal : Input bound → Terminal)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (raw : Bytes) (index : Nat) (coins : UtxoSet) :
    IsTotalQueryBound (report large terminal pool first pub pubFits raw index coins) 8 := by
  unfold report
  cases prepare raw index coins with
  | none => trivial
  | some prepared =>
    dsimp only
    cases splitWitness prepared.wire with
    | none => trivial
    | some pair =>
      rcases pair with ⟨script, witness⟩
      dsimp only
      split
      · apply (isQueryBound_map_iff _ _ _ _ _).mpr
        exact OracleScript.compile_budget terminal _ 8
          (MetadataProgram.witnessProgram_budget prepared.context pool first pub witness _ _)
      · trivial

/-- A byte-level accepted trace determines a report through the executable
raw parser and the same actual component-query program. -/
theorem report_at (large : 4000000 ≤ bound) (tables : FullTables bound)
    (references : Fin 113 → ReferenceOpening) (first : Nat) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (raw : Bytes) (index : Nat) (coins : UtxoSet) (prepared : Prepared raw index coins)
    (found : prepare raw index coins = some prepared) (witness : Stack)
    (wire : prepared.wire = witness.reverse ++
      [fullBytes (referencePool (OraclePrimitives.algorithms tables).scriptHash references) first pub])
    (trace : WitnessTrace)
    (valid : trace.Valid ((OraclePrimitives.algorithms tables).environment prepared.context)
      (referencePool (OraclePrimitives.algorithms tables).scriptHash references) first pub witness) :
    ∃ metadata : Metadata bound,
      evalWithAnswerFn (QueryImpl.ofFn tables.1)
        (report large tables.2 (referencePool (OraclePrimitives.algorithms tables).scriptHash references)
          first pub pubFits raw index coins) = some ⟨prepared, witness, metadata⟩ ∧
      metadata.Interprets (OraclePrimitives.algorithms tables) prepared.context references first pub trace := by
  obtain ⟨metadata, emitted, interpreted⟩ := MetadataProgram.witnessProgram_interprets (by omega) tables
    prepared.context references first pub witness trace valid (script_fits large _ first pub pubFits)
      (PreparedComponentBounds.componentFits large prepared)
  refine ⟨metadata, ?_, interpreted⟩
  have split := (splitWitness_eq_some_iff prepared.wire _ witness).mpr wire
  simp only [report, found, split, ite_true, evalWithAnswerFn_map, OracleScript.compile_eval, emitted, Option.map_some]

/-- Acceptance is never replaced by a metadata-production bit. In particular,
an accepted differing script still returns true while retaining no report. -/
def program (large : 4000000 ≤ bound) (terminal : Input bound → Terminal)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (raw : Bytes) (index : Nat) (coins : UtxoSet) : OracleComp (byteSpec bound) (Result bound raw index coins) := do
  let accepted ← RawOracleVerifier.generated terminal pool first pub raw index coins
  if accepted then
    (fun metadata => (true, metadata)) <$> report large terminal pool first pub pubFits raw index coins
  else pure (false, none)

attribute [local irreducible] RawOracleVerifier.generated report

theorem program_budget (large : 4000000 ≤ bound) (terminal : Input bound → Terminal)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (raw : Bytes) (index : Nat) (coins : UtxoSet) :
    IsTotalQueryBound (program large terminal pool first pub pubFits raw index coins) 80010 := by
  apply isTotalQueryBound_bind (RawOracleVerifier.generated_bound terminal pool first pub raw index coins) (n₂ := 8)
  intro accepted
  cases accepted
  · trivial
  · exact (isQueryBound_map_iff _ _ _ _ _).mpr (report_budget large terminal pool first pub pubFits raw index coins)

theorem program_eval (large : 4000000 ≤ bound) (tables : FullTables bound)
    (pool : Bytecode.CommitmentPool) {first : Nat} (supported : first ∈ [55, 56, 57, 58])
    (pub : Bytes) (pubFits : pub.length ≤ 75) (raw : Bytes) (index : Nat) (coins : UtxoSet) :
    evalWithAnswerFn (QueryImpl.ofFn tables.1) (program large tables.2 pool first pub pubFits raw index coins) =
      if OracleSoundness.verifyGenerated (OraclePrimitives.algorithms tables) pool first pub raw index coins then
        (true, evalWithAnswerFn (QueryImpl.ofFn tables.1) (report large tables.2 pool first pub pubFits raw index coins))
      else (false, none) := by
  simp only [program, evalWithAnswerFn_bind,
    RawOracleVerifier.generated_eval large tables pool supported pub pubFits raw index coins]
  split
  · exact evalWithAnswerFn_map _ _ _
  · rfl

theorem acceptance_preserved (large : 4000000 ≤ bound) (tables : FullTables bound)
    (pool : Bytecode.CommitmentPool) {first : Nat} (supported : first ∈ [55, 56, 57, 58])
    (pub : Bytes) (pubFits : pub.length ≤ 75) (raw : Bytes) (index : Nat) (coins : UtxoSet) :
    (evalWithAnswerFn (QueryImpl.ofFn tables.1) (program large tables.2 pool first pub pubFits raw index coins)).1 =
      OracleSoundness.verifyGenerated (OraclePrimitives.algorithms tables) pool first pub raw index coins := by
  rw [program_eval large tables pool supported pub pubFits raw index coins]
  split <;> simp_all

/-- All actual raw-spend bindings are retained. The success branch contains
metadata derived from queries, while the exceptional branch is an actual
P2WSH equality between different scripts. -/
def Sound (tables : FullTables bound) (references : Fin 113 → ReferenceOpening) (first : Nat)
    (pub raw : Bytes) (index : Nat) (coins : UtxoSet) (result : Result bound raw index coins) : Prop :=
  result.1 = OracleSoundness.verifyGenerated (OraclePrimitives.algorithms tables)
    (referencePool (OraclePrimitives.algorithms tables).scriptHash references) first pub raw index coins ∧
  (result.1 = true → ∃ prepared : Prepared raw index coins,
    prepare raw index coins = some prepared ∧
    prepared.output.script = p2wsh (OraclePrimitives.algorithms tables).sha256
      (fullBytes (referencePool (OraclePrimitives.algorithms tables).scriptHash references) first pub) ∧
    ((∃ (actual : Bytes) (stack : Stack), prepared.wire = stack.reverse ++ [actual] ∧
      actual.length ≤ 10000 ∧ prepared.input.scriptSig = [] ∧
      HashCollision (OraclePrimitives.algorithms tables).sha256
        (fullBytes (referencePool (OraclePrimitives.algorithms tables).scriptHash references) first pub) actual ∧
      result.2 = none) ∨
    ∃ (witness : Stack) (metadata : Metadata bound) (trace : WitnessTrace),
      result.2 = some ⟨prepared, witness, metadata⟩ ∧
      prepared.wire = witness.reverse ++
        [fullBytes (referencePool (OraclePrimitives.algorithms tables).scriptHash references) first pub] ∧
      prepared.input.scriptSig = [] ∧ prepared.wire.length = 45 ∧ Resources.ItemsBounded witness ∧
      trace.Valid ((OraclePrimitives.algorithms tables).environment prepared.context)
        (referencePool (OraclePrimitives.algorithms tables).scriptHash references) first pub witness ∧
      metadata.Interprets (OraclePrimitives.algorithms tables) prepared.context references first pub trace))

theorem program_sound (large : 4000000 ≤ bound) (tables : FullTables bound)
    (references : Fin 113 → ReferenceOpening) {first : Nat} (supported : first ∈ [55, 56, 57, 58])
    (pub : Bytes) (pubFits : pub.length ≤ 75) (raw : Bytes) (index : Nat) (coins : UtxoSet) :
    Sound tables references first pub raw index coins
      (evalWithAnswerFn (QueryImpl.ofFn tables.1)
        (program large tables.2 (referencePool (OraclePrimitives.algorithms tables).scriptHash references)
          first pub pubFits raw index coins)) := by
  have same := acceptance_preserved large tables (referencePool (OraclePrimitives.algorithms tables).scriptHash references)
    supported pub pubFits raw index coins
  refine ⟨same, ?_⟩
  intro accepted
  have verified := accepted
  rw [same, OracleSoundness.verifyGenerated_eq_verify _ _ supported pub pubFits raw index coins] at verified
  obtain ⟨prepared, found, locking, cases⟩ := OracleSoundness.spend_trace (OraclePrimitives.algorithms tables)
    (referencePool (OraclePrimitives.algorithms tables).scriptHash references) supported pub pubFits raw index coins verified
  have success := same.symm.trans accepted
  refine ⟨prepared, found, locking, ?_⟩
  rcases cases with collision | honest
  · obtain ⟨actual, stack, wire, size, empty, different, hashSame⟩ := collision
    refine Or.inl ⟨actual, stack, wire, size, empty, ⟨different, hashSame⟩, ?_⟩
    rw [program_eval large tables _ supported pub pubFits raw index coins, success]
    have split := (splitWitness_eq_some_iff prepared.wire actual stack).mpr wire
    simp only [ite_true, report, found, split, Ne.symm different, ite_false, evalWithAnswerFn_pure]
  · obtain ⟨witness, wire, empty, count, bounded, trace, valid⟩ := honest
    obtain ⟨metadata, emitted, interpreted⟩ := report_at large tables references first pub pubFits raw index coins
      prepared found witness wire trace valid
    refine Or.inr ⟨witness, metadata, trace, ?_, wire, empty, count, bounded, valid, interpreted⟩
    rw [program_eval large tables _ supported pub pubFits raw index coins, success]
    simpa only [Bool.true_eq, ite_true] using emitted

def requests {raw : Bytes} {index : Nat} {coins : UtxoSet} (result : Result bound raw index coins) :
    List (Input bound) := result.2.toList.flatMap (fun report => report.metadata.requests)

theorem requests_bound {raw : Bytes} {index : Nat} {coins : UtxoSet} (result : Result bound raw index coins) :
    (requests result).length ≤ 29 := by
  rcases result with ⟨accepted, reported⟩
  cases reported with
  | none => simp [requests]
  | some report => simpa [requests] using report.metadata.requests_length

/-- Append one completion to the original verification/report program. -/
def complete (large : 4000000 ≤ bound) (terminal : Input bound → Terminal)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (raw : Bytes) (index : Nat) (coins : UtxoSet) : OracleComp (byteSpec bound) (Result bound raw index coins) :=
  shaComplete (by omega) requests (program large terminal pool first pub pubFits raw index coins)

theorem complete_eval (large : 4000000 ≤ bound) (tables : FullTables bound)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (raw : Bytes) (index : Nat) (coins : UtxoSet) :
    evalWithAnswerFn (QueryImpl.ofFn tables.1) (complete large tables.2 pool first pub pubFits raw index coins) =
      evalWithAnswerFn (QueryImpl.ofFn tables.1) (program large tables.2 pool first pub pubFits raw index coins) :=
  sha_complete_eval (by omega) requests _ tables.1

/-- 80002 verifier accesses, eight component accesses and one 58-access
completion. Parsing and report construction make no additional oracle calls. -/
theorem complete_budget (large : 4000000 ≤ bound) (terminal : Input bound → Terminal)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (raw : Bytes) (index : Nat) (coins : UtxoSet) :
    IsTotalQueryBound (complete large terminal pool first pub pubFits raw index coins) 80068 :=
  ComponentCompletion.completion_bound (by omega) requests
    (program large terminal pool first pub pubFits raw index coins) 80010 29
    (program_budget large terminal pool first pub pubFits raw index coins) requests_bound

theorem complete_sound (large : 4000000 ≤ bound) (tables : FullTables bound)
    (references : Fin 113 → ReferenceOpening) {first : Nat} (supported : first ∈ [55, 56, 57, 58])
    (pub : Bytes) (pubFits : pub.length ≤ 75) (raw : Bytes) (index : Nat) (coins : UtxoSet) :
    Sound tables references first pub raw index coins
      (evalWithAnswerFn (QueryImpl.ofFn tables.1)
        (complete large tables.2 (referencePool (OraclePrimitives.algorithms tables).scriptHash references)
          first pub pubFits raw index coins)) := by
  rw [complete_eval]
  exact program_sound large tables references supported pub pubFits raw index coins

/-- Every reported input is actually queried twice in the same execution;
the second raw address depends on the actual first response. -/
theorem complete_receipts (large : 4000000 ≤ bound) (tables : FullTables bound)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (raw : Bytes) (index : Nat) (coins : UtxoSet) (reported : Report bound raw index coins)
    (present : (evalWithAnswerFn (QueryImpl.ofFn tables.1)
      (complete large tables.2 pool first pub pubFits raw index coins)).2 = some reported)
    (input : Input bound) (selected : input ∈ reported.metadata.requests) :
    ⟨input, tables.1 input⟩ ∈ tableQueryLog (complete large tables.2 pool first pub pubFits raw index coins) tables.1 ∧
      ⟨encoded (by omega) (tables.1 input), tables.1 (encoded (by omega) (tables.1 input))⟩ ∈
        tableQueryLog (complete large tables.2 pool first pub pubFits raw index coins) tables.1 := by
  apply ComponentCompletion.completed_receipts (by omega) requests
    (program large tables.2 pool first pub pubFits raw index coins) tables.1 input
  rw [complete_eval] at present
  simpa only [requests, present, Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil] using selected

theorem sha_log (tables : FullTables bound) (input : Bytes) (fits : input.length ≤ bound) :
    tableQueryLog (RawOracleVerifier.sha tables.2 input) tables.1 =
      [⟨ofBytes input fits, tables.1 (ofBytes input fits)⟩] := by
  simp only [RawOracleVerifier.sha, OraclePrimitives.sha, fits, dite_true,
    OracleScript.compile, simulateQ_map, simulateQ_spec_query, OracleScript.route,
    tableQueryLog, runLog_map, runLog_query, QueryImpl.ofFn_apply]

theorem native_script_queried (large : 4000000 ≤ bound) (tables : FullTables bound) (context : Context)
    (scriptSig lockingScript : Bytes) (wire : List Bytes) (script : Bytes) (witness : Stack)
    (split : splitWitness wire = some (script, witness))
    (envelope : RawOracleVerifier.Envelope scriptSig script witness) :
    ⟨ofBytes script (by have := envelope.2.1; omega),
      tables.1 (ofBytes script (by have := envelope.2.1; omega))⟩ ∈
      tableQueryLog (RawOracleVerifier.native tables.2 context scriptSig lockingScript wire) tables.1 := by
  simp only [RawOracleVerifier.native, split, envelope, ite_true, tableQueryLog_bind]
  apply List.mem_append_left
  rw [sha_log tables script (by have := envelope.2.1; omega)]
  simp

theorem generated_at (terminal : Input bound → Terminal) (pool : Bytecode.CommitmentPool)
    (first : Nat) (pub raw : Bytes) (index : Nat) (coins : UtxoSet)
    (expected : Bytes) (generated : Generator.Source.script (Bytecode.poolBytes pool) pub (limits first) = some expected)
    (prepared : Prepared raw index coins) (found : prepare raw index coins = some prepared) :
    RawOracleVerifier.generated terminal pool first pub raw index coins =
      (RawOracleVerifier.sha terminal expected >>= fun value =>
        match value with
        | none => pure false
        | some hash => if prepared.output.script = [0, 32] ++ List.ofFn hash then
            RawOracleVerifier.native terminal prepared.context prepared.input.scriptSig prepared.output.script prepared.wire
          else pure false) := by
  unfold RawOracleVerifier.generated
  rw [generated, found]
  rfl

theorem generated_expected_queried (large : 4000000 ≤ bound) (tables : FullTables bound)
    (pool : Bytecode.CommitmentPool) {first : Nat} (supported : first ∈ [55, 56, 57, 58])
    (pub : Bytes) (pubFits : pub.length ≤ 75) (raw : Bytes) (index : Nat) (coins : UtxoSet)
    (prepared : Prepared raw index coins) (found : prepare raw index coins = some prepared) :
    ⟨ofBytes (fullBytes pool first pub) (by have := fullBytes_length_lt pool first pub pubFits; omega),
      tables.1 (ofBytes (fullBytes pool first pub) (by have := fullBytes_length_lt pool first pub pubFits; omega))⟩ ∈
      tableQueryLog (RawOracleVerifier.generated tables.2 pool first pub raw index coins) tables.1 := by
  rw [generated_at tables.2 pool first pub raw index coins (fullBytes pool first pub)
    (Generator.script_eq_fullBytes pool supported pub pubFits) prepared found, tableQueryLog_bind]
  apply List.mem_append_left
  rw [sha_log tables (fullBytes pool first pub) (by have := fullBytes_length_lt pool first pub pubFits; omega)]
  simp

theorem generated_native_included (large : 4000000 ≤ bound) (tables : FullTables bound)
    (pool : Bytecode.CommitmentPool) {first : Nat} (supported : first ∈ [55, 56, 57, 58])
    (pub : Bytes) (pubFits : pub.length ≤ 75) (raw : Bytes) (index : Nat) (coins : UtxoSet)
    (prepared : Prepared raw index coins) (found : prepare raw index coins = some prepared)
    (locking : prepared.output.script = p2wsh (OraclePrimitives.algorithms tables).sha256 (fullBytes pool first pub)) :
    tableQueryLog (RawOracleVerifier.native tables.2 prepared.context prepared.input.scriptSig
      prepared.output.script prepared.wire) tables.1 ⊆
      tableQueryLog (RawOracleVerifier.generated tables.2 pool first pub raw index coins) tables.1 := by
  rw [generated_at tables.2 pool first pub raw index coins (fullBytes pool first pub)
    (Generator.script_eq_fullBytes pool supported pub pubFits) prepared found, tableQueryLog_bind,
    RawOracleVerifier.sha_eval tables (fullBytes pool first pub) (by have := fullBytes_length_lt pool first pub pubFits; omega)]
  change _ ⊆ _ ++ tableQueryLog
    (if prepared.output.script = p2wsh (OraclePrimitives.algorithms tables).sha256 (fullBytes pool first pub) then _ else _) _
  rw [ite_eq_left locking]
  exact List.subset_append_right _ _

theorem complete_generated_included (large : 4000000 ≤ bound) (tables : FullTables bound)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (raw : Bytes) (index : Nat) (coins : UtxoSet) :
    tableQueryLog (RawOracleVerifier.generated tables.2 pool first pub raw index coins) tables.1 ⊆
      tableQueryLog (complete large tables.2 pool first pub pubFits raw index coins) tables.1 := by
  rw [complete, sha_complete_log, program, tableQueryLog_bind]
  intro entry member
  exact List.mem_append_left _ (List.mem_append_left _ member)

/-- The collision branch names two distinct raw inputs actually queried in
this completed execution, not an arbitrary unqueried preimage pair. -/
theorem collision_queried (large : 4000000 ≤ bound) (tables : FullTables bound)
    (pool : Bytecode.CommitmentPool) {first : Nat} (supported : first ∈ [55, 56, 57, 58])
    (pub : Bytes) (pubFits : pub.length ≤ 75) (raw : Bytes) (index : Nat) (coins : UtxoSet)
    (prepared : Prepared raw index coins) (found : prepare raw index coins = some prepared)
    (locking : prepared.output.script = p2wsh (OraclePrimitives.algorithms tables).sha256 (fullBytes pool first pub))
    (script : Bytes) (witness : Stack) (wire : prepared.wire = witness.reverse ++ [script])
    (accepted : OracleSoundness.verifyGenerated (OraclePrimitives.algorithms tables) pool first pub raw index coins = true)
    (collision : HashCollision (OraclePrimitives.algorithms tables).sha256 (fullBytes pool first pub) script) :
    RawCollisionBound.Collision
      (tableQueryLog (complete large tables.2 pool first pub pubFits raw index coins) tables.1) := by
  have split := (splitWitness_eq_some_iff prepared.wire script witness).mpr wire
  rw [OracleSoundness.verifyGenerated_eq_verify _ _ supported pub pubFits raw index coins] at accepted
  change verifyPQSB _ _ _ _ _ _ _ _ _ = true at accepted
  simp only [verifyPQSB, found, Bool.and_eq_true] at accepted
  have native := accepted.2
  simp only [verifyNative, split, Bool.and_eq_true, decide_eq_true_eq] at native
  have checked := native.1
  have envelope : RawOracleVerifier.Envelope prepared.input.scriptSig script witness :=
    ⟨checked.1, checked.2.2.1, checked.2.2.2⟩
  have expectedFits : (fullBytes pool first pub).length ≤ bound := by
    have := fullBytes_length_lt pool first pub pubFits
    omega
  have scriptFits : script.length ≤ bound := by have := envelope.2.1; omega
  have left := complete_generated_included large tables pool first pub pubFits raw index coins
    (generated_expected_queried large tables pool supported pub pubFits raw index coins prepared found)
  have right := complete_generated_included large tables pool first pub pubFits raw index coins
    (generated_native_included large tables pool supported pub pubFits raw index coins prepared found locking
      (native_script_queried large tables prepared.context prepared.input.scriptSig prepared.output.script prepared.wire
        script witness split envelope))
  have equal : tables.1 (ofBytes (fullBytes pool first pub) expectedFits) = tables.1 (ofBytes script scriptFits) := by
    simpa only [OraclePrimitives.algorithms, expectedFits, scriptFits, dite_true] using collision.2
  refine ⟨ofBytes (fullBytes pool first pub) expectedFits, ofBytes script scriptFits,
    tables.1 (ofBytes (fullBytes pool first pub) expectedFits), left, ?_, ?_⟩
  · rw [equal]
    exact right
  · intro same
    exact collision.1 (congrArg bytes same)

/-- The final classification retains the original raw transaction and UTXO
selection, or exhibits a collision in this same completed raw query log. -/
theorem complete_classify (large : 4000000 ≤ bound) (tables : FullTables bound)
    (references : Fin 113 → ReferenceOpening) {first : Nat} (supported : first ∈ [55, 56, 57, 58])
    (pub : Bytes) (pubFits : pub.length ≤ 75) (raw : Bytes) (index : Nat) (coins : UtxoSet)
    (accepted : (evalWithAnswerFn (QueryImpl.ofFn tables.1)
      (complete large tables.2 (referencePool (OraclePrimitives.algorithms tables).scriptHash references)
        first pub pubFits raw index coins)).1 = true) :
    RawCollisionBound.Collision (tableQueryLog
      (complete large tables.2 (referencePool (OraclePrimitives.algorithms tables).scriptHash references)
        first pub pubFits raw index coins) tables.1) ∨
    ∃ (reported : Report bound raw index coins) (trace : WitnessTrace),
      (evalWithAnswerFn (QueryImpl.ofFn tables.1)
        (complete large tables.2 (referencePool (OraclePrimitives.algorithms tables).scriptHash references)
          first pub pubFits raw index coins)).2 = some reported ∧
      prepare raw index coins = some reported.prepared ∧
      reported.prepared.output.script = p2wsh (OraclePrimitives.algorithms tables).sha256
        (fullBytes (referencePool (OraclePrimitives.algorithms tables).scriptHash references) first pub) ∧
      reported.prepared.wire = reported.witness.reverse ++
        [fullBytes (referencePool (OraclePrimitives.algorithms tables).scriptHash references) first pub] ∧
      reported.prepared.input.scriptSig = [] ∧ reported.prepared.wire.length = 45 ∧
      Resources.ItemsBounded reported.witness ∧
      trace.Valid ((OraclePrimitives.algorithms tables).environment reported.prepared.context)
        (referencePool (OraclePrimitives.algorithms tables).scriptHash references) first pub reported.witness ∧
      reported.metadata.Interprets (OraclePrimitives.algorithms tables) reported.prepared.context references first pub trace := by
  have sound := complete_sound large tables references supported pub pubFits raw index coins
  obtain ⟨prepared, found, locking, collision | reported⟩ := sound.2 accepted
  · obtain ⟨script, witness, wire, _, _, different, _⟩ := collision
    exact Or.inl (collision_queried large tables _ supported pub pubFits raw index coins prepared found locking
      script witness wire (sound.1.symm.trans accepted) different)
  · obtain ⟨witness, metadata, trace, present, wire, empty, count, bounded, valid, interpreted⟩ := reported
    exact Or.inr ⟨⟨prepared, witness, metadata⟩, trace, present, found, locking, wire, empty, count,
      bounded, valid, interpreted⟩

end PQSBImprove.Security.RawCheckedMetadata
