/- Emit witness-message addresses from actual charged component hashes.
Only the at most four concrete transaction component serializations are
queried to construct the finite address report. The resulting lookup is a
finite update table, not free access to an ambient hash function. -/
import PQSBImprove.Security.OracleScript
import PQSBImprove.Security.PrivateCompletion
import PQSBImprove.Security.WitnessTypeExtraction

set_option maxRecDepth 4096

namespace PQSBImprove.Security.MetadataProgram
open OracleComp OracleSpec Selection Segwit Transaction Sighash
open TypedHashChain ByteOracleDomains ByteDoubleHash CompletionExecution WitnessLocality FixedQueries

variable {bound : Nat}

def stored (hash : Hash256) : List Bytes → Hash256
  | [] => fun _ => zeroHash
  | input :: rest => Function.update (stored hash rest) input (hash input)

theorem stored_agree (hash : Hash256) (inputs : List Bytes) :
    ∀ input ∈ inputs, stored hash inputs input = hash input := by
  induction inputs with
  | nil => simp
  | cons head rest ih =>
    intro input member
    by_cases same : input = head
    · subst input
      exact Function.update_self _ _ _
    · exact (Function.update_of_ne same _ _).trans (ih input (List.mem_of_ne_of_mem same member))

def collect : List Bytes → OracleComp (SharedBaseQueries.RawSpec bound) (Option Hash256)
  | [] => pure (some (fun _ => zeroHash))
  | input :: rest => do
    let value ← OraclePrimitives.hash256 input
    let remaining ← collect rest
    pure (match value, remaining with
      | some value, some table => some (Function.update table input value)
      | _, _ => none)

theorem collect_eval (enough : 32 ≤ bound) (tables : FullTables bound) (inputs : List Bytes)
    (fits : ∀ input ∈ inputs, input.length ≤ bound) :
    evalWithAnswerFn (QueryImpl.ofFn (liftFull tables)) (collect inputs) =
      some (stored (OraclePrimitives.algorithms tables).hash256 inputs) := by
  induction inputs with
  | nil => rfl
  | cons input rest ih =>
    simp only [collect, evalWithAnswerFn_bind,
      OraclePrimitives.hash256_eval enough tables input (fits input (by simp)),
      ih (fun input member => fits input (List.mem_cons_of_mem _ member)), evalWithAnswerFn_pure]
    rfl

theorem collect_budget (inputs : List Bytes) :
    IsTotalQueryBound (collect (bound := bound) inputs) (2 * inputs.length) := by
  induction inputs with
  | nil => trivial
  | cons input rest ih =>
    rw [List.length_cons, Nat.mul_succ, Nat.add_comm]
    unfold collect
    apply isTotalQueryBound_bind (OraclePrimitives.hash256_budget input) (n₂ := 2 * rest.length)
    intro value
    exact isTotalQueryBound_bind ih (n₂ := 0) (fun _ => by trivial)

theorem component_agree (hash : Hash256) (context : Context) :
    ComponentDependencies.Agree (stored hash (ComponentDependencies.inputs context)) hash context :=
  stored_agree hash (ComponentDependencies.inputs context)

theorem component_budget (context : Context) :
    IsTotalQueryBound (collect (bound := bound) (ComponentDependencies.inputs context)) 8 :=
  (collect_budget _).mono (by have := ComponentDependencies.inputs_length context; omega)

def vector {Value : Type} {count : Nat} (items : List Value) (length : items.length = count) : Fin count → Value :=
  fun index => items[index.val]'(by omega)

theorem vector_list {Value : Type} {count : Nat} (items : List Value) (length : items.length = count) :
    List.ofFn (vector items length) = items := by
  subst count
  exact List.ofFn_getElem

def addresses (hash : Hash256) (context : Context) (pool : Bytecode.CommitmentPool)
    (first : Nat) (pub : Bytes) (types : Fin 8 → UInt8)
    (fits : CanonicalFields.blockBound pool first pub ≤ bound) : List (Input bound) :=
  (queries types).map fun query => ofBytes (queryBytes hash context pool first pub query)
    (CompletionExecution.query_bounded hash context pool first pub fits query)

theorem addresses_length (hash : Hash256) (context : Context) (pool : Bytecode.CommitmentPool)
    (first : Nat) (pub : Bytes) (types : Fin 8 → UInt8)
    (fits : CanonicalFields.blockBound pool first pub ≤ bound) :
    (addresses hash context pool first pub types fits).length = 25 := by simp [addresses]

def emit (hash : Hash256) (context : Context) (pool : Bytecode.CommitmentPool)
    (first : Nat) (pub : Bytes) (types : Fin 8 → UInt8)
    (fits : CanonicalFields.blockBound pool first pub ≤ bound)
    (components : OraclePrimitives.ComponentFits (bound := bound) context) : Metadata bound where
  witness := vector (addresses hash context pool first pub types fits)
    (addresses_length hash context pool first pub types fits)
  components := ComponentCompletion.boundedInputs (ComponentDependencies.inputs context)
    (fun input member => components input member)
  componentCount := by rw [ComponentCompletion.boundedInputs_length]; exact ComponentDependencies.inputs_length context

theorem emit_witness (hash : Hash256) (context : Context) (pool : Bytecode.CommitmentPool)
    (first : Nat) (pub : Bytes) (types : Fin 8 → UInt8)
    (fits : CanonicalFields.blockBound pool first pub ≤ bound)
    (components : OraclePrimitives.ComponentFits (bound := bound) context) :
    (List.ofFn (emit hash context pool first pub types fits components).witness).map bytes =
      (queries types).map (queryBytes hash context pool first pub) := by
  change (List.ofFn (vector (addresses hash context pool first pub types fits)
    (addresses_length hash context pool first pub types fits))).map bytes = _
  rw [vector_list]
  simp only [addresses, List.map_map, Function.comp_def, bytes_ofBytes]

/-- The emitted addresses agree with every actual witness mode whenever
the collected finite component table agrees on those concrete inputs. -/
theorem emit_interprets (actual : OracleSoundness.Algorithms) (hash : Hash256) (context : Context)
    (references : Fin 113 → ReferenceOpening) (first : Nat) (pub : Bytes) (trace : WitnessTrace)
    (same : ComponentDependencies.Agree hash actual.hash256 context)
    (fits : CanonicalFields.blockBound (referencePool actual.scriptHash references) first pub ≤ bound)
    (components : OraclePrimitives.ComponentFits (bound := bound) context) :
    (emit hash context (referencePool actual.scriptHash references) first pub (traceTypes trace) fits components).Interprets
      actual context references first pub trace := by
  constructor
  · rw [emit_witness]
    apply List.map_congr_left
    intro query _
    exact ComponentDependencies.preimage_eq same _ _
  · exact ComponentCompletion.boundedInputs_bytes _ components

def program (context : Context) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (types : Fin 8 → UInt8) (fits : CanonicalFields.blockBound pool first pub ≤ bound)
    (components : OraclePrimitives.ComponentFits (bound := bound) context) :
    OracleComp (SharedBaseQueries.RawSpec bound) (Option (Metadata bound)) :=
  (fun result => result.map (fun hash => emit hash context pool first pub types fits components)) <$>
    collect (ComponentDependencies.inputs context)

theorem program_budget (context : Context) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (types : Fin 8 → UInt8) (fits : CanonicalFields.blockBound pool first pub ≤ bound)
    (components : OraclePrimitives.ComponentFits (bound := bound) context) :
    IsTotalQueryBound (program context pool first pub types fits components) 8 :=
  (isQueryBound_map_iff _ _ _ _ _).mpr (component_budget context)

/-- No interpretation premise is assumed: actual charged table execution
constructs the address report and proves its byte-level interpretation. -/
theorem program_interprets (enough : 32 ≤ bound) (tables : FullTables bound) (context : Context)
    (references : Fin 113 → ReferenceOpening) (first : Nat) (pub : Bytes) (trace : WitnessTrace)
    (fits : CanonicalFields.blockBound (referencePool (OraclePrimitives.algorithms tables).scriptHash references)
      first pub ≤ bound) (components : OraclePrimitives.ComponentFits (bound := bound) context) :
    ∃ metadata : Metadata bound,
      evalWithAnswerFn (QueryImpl.ofFn (liftFull tables))
        (program context (referencePool (OraclePrimitives.algorithms tables).scriptHash references)
          first pub (traceTypes trace) fits components) = some metadata ∧
      metadata.Interprets (OraclePrimitives.algorithms tables) context references first pub trace := by
  refine ⟨emit (stored (OraclePrimitives.algorithms tables).hash256 (ComponentDependencies.inputs context))
    context (referencePool (OraclePrimitives.algorithms tables).scriptHash references) first pub
    (traceTypes trace) fits components, ?_, ?_⟩
  · simp only [program, evalWithAnswerFn_map, collect_eval enough tables _ components, Option.map_some]
  · exact emit_interprets _ _ context references first pub trace (component_agree _ context) fits components

/-- The caller supplies only the original stack, not an execution trace. -/
def witnessProgram (context : Context) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (witness : Stack) (fits : CanonicalFields.blockBound pool first pub ≤ bound)
    (components : OraclePrimitives.ComponentFits (bound := bound) context) :
    OracleComp (SharedBaseQueries.RawSpec bound) (Option (Metadata bound)) :=
  program context pool first pub (WitnessTypeExtraction.types witness) fits components

theorem witnessProgram_budget (context : Context) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (witness : Stack) (fits : CanonicalFields.blockBound pool first pub ≤ bound)
    (components : OraclePrimitives.ComponentFits (bound := bound) context) :
    IsTotalQueryBound (witnessProgram context pool first pub witness fits components) 8 :=
  program_budget context pool first pub _ fits components

theorem witnessProgram_interprets (enough : 32 ≤ bound) (tables : FullTables bound) (context : Context)
    (references : Fin 113 → ReferenceOpening) (first : Nat) (pub : Bytes) (witness : Stack)
    (trace : WitnessTrace)
    (valid : trace.Valid ((OraclePrimitives.algorithms tables).environment context)
      (referencePool (OraclePrimitives.algorithms tables).scriptHash references) first pub witness)
    (fits : CanonicalFields.blockBound (referencePool (OraclePrimitives.algorithms tables).scriptHash references)
      first pub ≤ bound) (components : OraclePrimitives.ComponentFits (bound := bound) context) :
    ∃ metadata : Metadata bound,
      evalWithAnswerFn (QueryImpl.ofFn (liftFull tables))
        (witnessProgram context (referencePool (OraclePrimitives.algorithms tables).scriptHash references)
          first pub witness fits components) = some metadata ∧
      metadata.Interprets (OraclePrimitives.algorithms tables) context references first pub trace := by
  unfold witnessProgram
  rw [WitnessTypeExtraction.types_eq_trace trace _ _ first pub witness valid]
  exact program_interprets enough tables context references first pub trace fits components

/-- A failed verification exposes no address report. -/
def guarded {Query : Type} {spec : OracleSpec Query} {Value : Type}
    (test : OracleComp spec Bool) (body : OracleComp spec (Option Value)) : OracleComp spec (Option Value) := do
  let accepted ← test
  if accepted then body else pure none

theorem guarded_budget {Query : Type} {spec : OracleSpec Query} {Value : Type}
    (test : OracleComp spec Bool) (body : OracleComp spec (Option Value)) (testCost bodyCost : Nat)
    (testBound : IsTotalQueryBound test testCost) (bodyBound : IsTotalQueryBound body bodyCost) :
    IsTotalQueryBound (guarded test body) (testCost + bodyCost) := by
  apply isTotalQueryBound_bind testBound (n₂ := bodyCost)
  intro accepted
  cases accepted
  · trivial
  · exact bodyBound

/-- Verify the actual Script before emitting addresses. Both verification
and finite component collection are charged to the same byte oracle. -/
def checked (terminal : Input bound → Terminal) (context : Context) (pool : Bytecode.CommitmentPool)
    (first : Nat) (pub : Bytes) (witness : Stack)
    (fits : CanonicalFields.blockBound pool first pub ≤ bound)
    (components : OraclePrimitives.ComponentFits (bound := bound) context) :
    OracleComp (byteSpec bound) (Option (Metadata bound)) :=
  guarded (EffectfulScript.accepts (OracleScript.crypto terminal context)
    (fullBytes pool first pub) witness)
    (OracleScript.compile terminal (witnessProgram context pool first pub witness fits components))

attribute [local irreducible] fullBytes EffectfulScript.accepts OracleScript.compile witnessProgram guarded

theorem checked_budget (terminal : Input bound → Terminal) (context : Context) (pool : Bytecode.CommitmentPool)
    (first : Nat) (pub : Bytes) (witness : Stack)
    (fits : CanonicalFields.blockBound pool first pub ≤ bound)
    (components : OraclePrimitives.ComponentFits (bound := bound) context) :
    IsTotalQueryBound (checked terminal context pool first pub witness fits components)
      ((((Segwit.decode (fullBytes pool first pub)).map (EffectfulScript.cost 2 8)).getD 0) + 8) := by
  exact guarded_budget
    (EffectfulScript.accepts (OracleScript.crypto terminal context) (fullBytes pool first pub) witness)
    (OracleScript.compile terminal (witnessProgram context pool first pub witness fits components))
    (((Segwit.decode (fullBytes pool first pub)).map (EffectfulScript.cost 2 8)).getD 0) 8
    (OracleScript.accepts_budget terminal context (fullBytes pool first pub) witness)
    (OracleScript.compile_budget terminal (witnessProgram context pool first pub witness fits components) 8
      (witnessProgram_budget context pool first pub witness fits components))

/-- Exact interpreted execution; bounded equivalence to ordinary Algorithms
is supplied separately by the interpreter refinement. -/
theorem checked_eval (tables : FullTables bound) (context : Context) (pool : Bytecode.CommitmentPool)
    (first : Nat) (pub : Bytes) (witness : Stack)
    (fits : CanonicalFields.blockBound pool first pub ≤ bound)
    (components : OraclePrimitives.ComponentFits (bound := bound) context) :
    evalWithAnswerFn (QueryImpl.ofFn tables.1) (checked tables.2 context pool first pub witness fits components) =
      if Segwit.accepts ((OracleScript.fullCrypto context).eval (liftFull tables))
          (fullBytes pool first pub) witness then
        evalWithAnswerFn (QueryImpl.ofFn (liftFull tables))
          (witnessProgram context pool first pub witness fits components)
      else none := by
  simp only [checked, guarded, evalWithAnswerFn_bind, EffectfulScript.accepts_eval, OracleScript.crypto_eval]
  split
  · exact OracleScript.compile_eval tables.1 tables.2 _
  · rfl

theorem checked_interprets (enough : 32 ≤ bound) (tables : FullTables bound) (context : Context)
    (references : Fin 113 → ReferenceOpening) (first : Nat) (pub : Bytes) (witness : Stack)
    (trace : WitnessTrace)
    (valid : trace.Valid ((OraclePrimitives.algorithms tables).environment context)
      (referencePool (OraclePrimitives.algorithms tables).scriptHash references) first pub witness)
    (fits : CanonicalFields.blockBound (referencePool (OraclePrimitives.algorithms tables).scriptHash references)
      first pub ≤ bound) (components : OraclePrimitives.ComponentFits (bound := bound) context)
    (metadata : Metadata bound)
    (returned : evalWithAnswerFn (QueryImpl.ofFn tables.1)
      (checked tables.2 context (referencePool (OraclePrimitives.algorithms tables).scriptHash references)
        first pub witness fits components) = some metadata) :
    metadata.Interprets (OraclePrimitives.algorithms tables) context references first pub trace := by
  obtain ⟨actual, emitted, interpreted⟩ := witnessProgram_interprets enough tables context references
    first pub witness trace valid fits components
  rw [checked_eval] at returned
  split at returned
  · rw [emitted] at returned
    cases Option.some.inj returned
    exact interpreted
  · cases returned

end PQSBImprove.Security.MetadataProgram
