/- Reconstruct a single raw answer table from the actual good cache of a
factored execution. Structural replay preserves its complete return value
and ordered raw observations. Completion then requests the actual witness
messages and all four possible component inputs, with a 58-call overhead.

This is an ideal-execution correspondence. Checked metadata interpretation
and the cryptographic transfer from a real random oracle remain explicit;
no concrete SHA distribution or acceptance-to-counting result is assumed. -/
import PQSBImprove.Security.AcceptedPrefix

namespace PQSBImprove.Security.CompletionExecution
open OracleComp OracleSpec LazyDoubleHash LazyDoubleHashFlat TypedHashChain ByteDoubleHash

section Replay
variable {Outer Middle Result : Type} [DecidableEq Outer] [DecidableEq Middle]

/-- A consistent table replays the exact adaptive branch, not only its
last returned value. This holds for any initial simulator cache. -/
theorem replay (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (client : OracleComp (spec Outer Middle) Result) (cache : Cache Outer Middle)
    (source : Outer ⊕ Middle → Middle)
    (agrees : ∀ entry ∈ (PrefixCounting.observation alpha beta flat client cache).1.2,
      source entry.1 = entry.2) :
    (evalWithAnswerFn (QueryImpl.ofFn source) client, tableQueryLog client source) =
      (PrefixCounting.observation alpha beta flat client cache).1 := by
  induction client using OracleComp.inductionOn generalizing cache with
  | pure result => rfl
  | query_bind query next ih =>
    rw [PrefixCounting.observation_query] at agrees ⊢
    let replied := (DeferredPrivateTables.answer alpha beta flat query).run cache
    have head : source query = replied.1 := agrees ⟨query, replied.1⟩ (by simp only [replied, List.mem_cons, true_or])
    have tail := ih replied.1 replied.2 (fun entry member => agrees entry (List.mem_cons_of_mem _ member))
    simp only [evalWithAnswerFn_bind, tableQueryLog_query_bind]
    change (evalWithAnswerFn (QueryImpl.ofFn source) (next (source query)),
      ⟨query, source query⟩ :: tableQueryLog (next (source query)) source) = _
    rw [head]
    exact congrArg (fun result => (result.1, ⟨query, replied.1⟩ :: result.2)) tail

variable [SampleableType Middle]

/-- Only actually stored raw answers are used; unqueried cells have an
explicit arbitrary fallback. No uniform law is assigned to this table. -/
def recovered (fallback : Middle) (cache : Cache Outer Middle) : Outer ⊕ Middle → Middle :=
  fun query => (cache.raw query).getD fallback

theorem recovered_replay (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (client : OracleComp (spec Outer Middle) Result) (fallback : Middle)
    (good : (PrefixCounting.observation alpha beta flat client (empty Outer Middle)).2.failed = false) :
    let result := PrefixCounting.observation alpha beta flat client (empty Outer Middle)
    (evalWithAnswerFn (QueryImpl.ofFn (recovered fallback result.2)) client,
      tableQueryLog client (recovered fallback result.2)) = result.1 := by
  apply replay
  have execution := (InnerSelector.table_facts alpha beta flat client).1
  rw [program, FlatAgreement.fixed_run] at execution
  have cached := FlatAgreement.logged_cached flat client (empty Outer Middle)
    (empty_invariant Outer Middle) (FlatAgreement.consistent_empty flat) _ execution good
  intro entry member
  change (((simulateQ (DeferredPrivateTables.answer alpha beta flat) client.withQueryLog).run
    (empty Outer Middle)).2.raw entry.1).getD fallback = entry.2
  rw [cached entry member]
  rfl

end Replay

open Selection Segwit Sighash CanonicalFields Transaction CausalByteHistory
open WitnessLocality FixedQueries

def byteSource {bound : Nat} (enough : 32 ≤ bound) (cache : Cache (Outside32 bound) Middle) :
    Input bound → Middle := recovered zeroHash cache ∘ queryEquiv bound enough

theorem split_byteSource {bound : Nat} (enough : 32 ≤ bound)
    (cache : Cache (Outside32 bound) Middle) :
    ByteDoubleHash.splitTable bound enough (byteSource enough cache) = recovered zeroHash cache := by
  funext query
  simp only [ByteDoubleHash.splitTable, byteSource, Function.comp_apply, Equiv.apply_symm_apply]

/-- The reconstructed table reproduces the original byte-domain result
and exact relabeled log, including repeated inputs and adaptive branches. -/
theorem byte_replay {bound : Nat} {Result : Type} (enough : 32 ≤ bound)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (client : OracleComp (byteSpec bound) Result)
    (good : (PrefixCounting.observation alpha beta flat (compile bound enough client) (empty _ _)).2.failed = false) :
    let result := PrefixCounting.observation alpha beta flat (compile bound enough client) (empty _ _)
    let source := byteSource enough result.2
    (evalWithAnswerFn (QueryImpl.ofFn source) client, relabel enough (tableQueryLog client source)) = result.1 := by
  dsimp only
  let result := PrefixCounting.observation alpha beta flat (compile bound enough client) (empty _ _)
  let source := byteSource enough result.2
  have replayed := recovered_replay alpha beta flat (compile bound enough client) zeroHash good
  change (evalWithAnswerFn (QueryImpl.ofFn (recovered zeroHash result.2)) _,
    tableQueryLog _ (recovered zeroHash result.2)) = result.1 at replayed
  rw [← split_byteSource enough result.2, compile_eval, compile_log] at replayed
  have renamed := actual_relabel enough client source
  exact (congrArg (Prod.mk (evalWithAnswerFn (QueryImpl.ofFn source) client)) renamed.symm).trans replayed

/-- A returned address report has exactly 25 witness slots and at most four
component inputs. The report is ordinary client data, not an oracle reader. -/
structure Metadata (bound : Nat) where
  witness : Fin 25 → Input bound
  components : List (Input bound)
  componentCount : components.length ≤ 4

def Metadata.requests {bound : Nat} (metadata : Metadata bound) : List (Input bound) :=
  List.ofFn metadata.witness ++ metadata.components

theorem Metadata.requests_length {bound : Nat} (metadata : Metadata bound) :
    metadata.requests.length ≤ 29 := by
  simp only [Metadata.requests, List.length_append, List.length_ofFn]
  have := metadata.componentCount
  omega

/-- The checked interpretation states only byte-address correctness.
It neither assumes a valid signature nor a counting or locality conclusion. -/
def Metadata.Interprets {bound : Nat} (metadata : Metadata bound)
    (algorithms : OracleSoundness.Algorithms) (context : Context)
    (references : Fin 113 → ReferenceOpening) (first : Nat) (pub : Bytes) (trace : WitnessTrace) : Prop :=
  (List.ofFn metadata.witness).map bytes = byteQueries algorithms context references first pub trace ∧
    metadata.components.map bytes = ComponentDependencies.inputs context

theorem Metadata.includes_witness {bound : Nat} (metadata : Metadata bound)
    (algorithms : OracleSoundness.Algorithms) (context : Context)
    (references : Fin 113 → ReferenceOpening) (first : Nat) (pub : Bytes) (trace : WitnessTrace)
    (checked : metadata.Interprets algorithms context references first pub trace)
    (input : Input bound) (member : bytes input ∈ byteQueries algorithms context references first pub trace) :
    input ∈ metadata.requests := by
  rw [← checked.1] at member
  obtain ⟨other, present, same⟩ := List.mem_map.mp member
  have equal := bytes_injective bound same
  subst other
  exact List.mem_append_left _ present

theorem Metadata.includes_component {bound : Nat} (metadata : Metadata bound)
    (algorithms : OracleSoundness.Algorithms) (context : Context)
    (references : Fin 113 → ReferenceOpening) (first : Nat) (pub : Bytes) (trace : WitnessTrace)
    (checked : metadata.Interprets algorithms context references first pub trace)
    (input : Bytes) (member : input ∈ ComponentDependencies.inputs context) :
    ∃ actual ∈ metadata.requests, bytes actual = input := by
  rw [← checked.2] at member
  obtain ⟨actual, present, same⟩ := List.mem_map.mp member
  exact ⟨actual, List.mem_append_right _ present, same⟩

theorem Metadata.component_bounded {bound : Nat} (metadata : Metadata bound)
    (algorithms : OracleSoundness.Algorithms) (context : Context)
    (references : Fin 113 → ReferenceOpening) (first : Nat) (pub : Bytes) (trace : WitnessTrace)
    (checked : metadata.Interprets algorithms context references first pub trace) :
    ∀ input ∈ ComponentDependencies.inputs context, input.length ≤ bound := by
  intro input member
  obtain ⟨actual, _, same⟩ := metadata.includes_component algorithms context references first pub trace checked input member
  rw [← same]
  exact bytes_bound actual

theorem query_bounded {bound : Nat} (hash : Hash256) (context : Context)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound) (query : Query) :
    (queryBytes hash context pool first pub query).length ≤ bound := by
  have bounded := block_bounded pool first pub (ofContext hash context) query.1
  rw [block_length] at bounded
  change (preimage hash context (actualGateContext pool first pub query.1) query.2).length ≤ bound
  rw [preimage_length]
  exact bounded.trans fits

/-- The entire completion budget follows from returned data sizes. Every
component, including a 32-byte component, still costs its two raw SHA calls. -/
theorem completion_budget {bound : Nat} {Result : Type} (enough : 32 ≤ bound)
    (metadata : Result → Metadata bound) (client : OracleComp (byteSpec bound) Result)
    (queries : Nat) (bounded : IsTotalQueryBound client queries) :
    IsTotalQueryBound (shaComplete enough (fun result => (metadata result).requests) client) (queries + 58) :=
  ObservedCompletion.raw_budget enough _ client queries bounded (fun result => (metadata result).requests_length)

/-- Extend the recovered finite raw table only to interpret the verifier's
total deterministic algorithm interface. Out-of-domain inputs receive the
explicit zero fallback; all transferred receipt inputs are bounded. -/
def algorithms {bound : Nat} (source : Input bound → Middle)
    (ripemd : Bytes → Fin 20 → UInt8) : OracleSoundness.Algorithms where
  sha256 input := if bounded : input.length ≤ bound then source (ofBytes input bounded) else zeroHash
  ripemd160 := ripemd

theorem algorithms_source {bound : Nat} (source : Input bound → Middle)
    (ripemd : Bytes → Fin 20 → UInt8) (input : Input bound) :
    source input = (algorithms source ripemd).sha256 (bytes input) := by
  simp only [algorithms, dite_eq_left (bytes_bound input)]
  have same : input = ofBytes (bytes input) (bytes_bound input) := bytes_injective bound rfl
  exact congrArg source same

theorem completed_replay {bound : Nat} {Result : Type} (enough : 32 ≤ bound)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (requested : Result → List (Input bound)) (client : OracleComp (byteSpec bound) Result)
    (good : (PrefixCounting.observation alpha beta flat
      (compile bound enough (shaComplete enough requested client)) (empty _ _)).2.failed = false) :
    let result := PrefixCounting.observation alpha beta flat
      (compile bound enough (shaComplete enough requested client)) (empty _ _)
    let source := byteSource enough result.2
    ((evalWithAnswerFn (QueryImpl.ofFn source) client,
      relabel enough (tableQueryLog (shaComplete enough requested client) source)), result.2) = result := by
  dsimp only
  have same := byte_replay enough alpha beta flat (shaComplete enough requested client) good
  dsimp only at same
  rw [sha_complete_eval] at same
  exact congrArg (fun pair => (pair, (PrefixCounting.observation alpha beta flat
    (compile bound enough (shaComplete enough requested client)) (empty _ _)).2)) same

theorem partition_reconstruct {bound : Nat} (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound) (table : Outside32 bound → Middle) :
    let partition := CanonicalBlocks.splitTable bound pool first pub fits (CanonicalBlocks.wordTable bound table)
    PrefixCounting.flat bound pool first pub fits partition.1 partition.2 = table := by
  dsimp only [PrefixCounting.flat]
  rw [Prod.mk.eta, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

def execution {bound : Nat} {Result : Type} (enough : 32 ≤ bound)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (metadata : Result → Metadata bound) (client : OracleComp (byteSpec bound) Result) :=
  PrefixCounting.observation alpha beta flat
    (compile bound enough (shaComplete enough (fun result => (metadata result).requests) client)) (empty _ _)

/-- Construct the previously supplied Completion object from the actual
factored execution. Only the returned report's checked byte interpretation
is required: its request inclusion, bounds and same-run equality are proved.
The canonical partition here is algebraic; a sampling argument must still
use the independently justified generated pool. -/
noncomputable def completion {bound : Nat} {Result : Type} (enough : 32 ≤ bound)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (metadata : Result → Metadata bound) (client : OracleComp (byteSpec bound) Result)
    (good : (execution enough alpha beta flat metadata client).2.failed = false)
    (ripemd : Bytes → Fin 20 → UInt8) (context : Context) (references : Fin 113 → ReferenceOpening)
    (first : Nat) (pub : Bytes) (trace : WitnessTrace)
    (checked : (metadata (execution enough alpha beta flat metadata client).1.1).Interprets
      (algorithms (byteSource enough (execution enough alpha beta flat metadata client).2) ripemd)
      context references first pub trace)
    (fits : blockBound (referencePool
      (algorithms (byteSource enough (execution enough alpha beta flat metadata client).2) ripemd).scriptHash references)
      first pub ≤ bound) :
    AcceptedPrefix.Completion bound Result
      (algorithms (byteSource enough (execution enough alpha beta flat metadata client).2) ripemd)
      context references first pub trace := by
  let requested := fun result => (metadata result).requests
  let result := PrefixCounting.observation alpha beta flat
    (compile bound enough (shaComplete enough requested client)) (empty _ _)
  let source := byteSource enough result.2
  let actual := algorithms source ripemd
  let pool := referencePool actual.scriptHash references
  let partition := CanonicalBlocks.splitTable bound pool first pub fits (CanonicalBlocks.wordTable bound flat)
  have returned := completed_replay enough alpha beta flat requested client good
  change ((evalWithAnswerFn (QueryImpl.ofFn source) client,
    relabel enough (tableQueryLog (shaComplete enough requested client) source)), result.2) = result at returned
  have sameValue := congrArg (fun observation => observation.1.1) returned
  change evalWithAnswerFn (QueryImpl.ofFn source) client = result.1.1 at sameValue
  change (metadata result.1.1).Interprets actual context references first pub trace at checked
  have componentsBound := (metadata result.1.1).component_bounded actual context references first pub trace checked
  refine { enough := enough
           client := client
           requested := requested
           source := source
           sameSource := algorithms_source source ripemd
           alpha := alpha
           beta := beta
           fits := fits
           outside := partition.1
           answers := partition.2
           cache := result.2
           returned := ?_
           good := good
           bounded := query_bounded actual.hash256 context pool first pub fits
           included := ?_
           componentBound := componentsBound
           components := ?_ }
  · have flatEq : PrefixCounting.flat bound pool first pub fits partition.1 partition.2 = flat :=
      partition_reconstruct pool first pub fits flat
    exact returned.trans (congrArg (fun table => PrefixCounting.observation alpha beta table
      (compile bound enough (shaComplete enough requested client)) (empty _ _)) flatEq.symm)
  · intro query member
    change _ ∈ (metadata (evalWithAnswerFn (QueryImpl.ofFn source) client)).requests
    rw [sameValue]
    apply (metadata result.1.1).includes_witness actual context references first pub trace checked
    exact List.mem_map.mpr ⟨query, member, rfl⟩
  · intro input member
    change _ ∈ (metadata (evalWithAnswerFn (QueryImpl.ofFn source) client)).requests
    rw [sameValue]
    obtain ⟨actualInput, included, bytesEq⟩ :=
      (metadata result.1.1).includes_component actual context references first pub trace checked input member
    have equal : actualInput = ofBytes input (componentsBound input member) := bytes_injective bound bytesEq
    rwa [← equal]

end PQSBImprove.Security.CompletionExecution
