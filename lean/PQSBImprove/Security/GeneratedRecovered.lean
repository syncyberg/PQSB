/- The recovered byte oracle retains the actual generated-root setup.
The full client first makes all 113 literal root SHA queries and may then
run an arbitrary answer-dependent continuation, including signing, raw
verification and receipt completion. On the same complete good run, the
recovered source agrees with alpha at every generated root. Hence its
reference commitments equal the generated public pool without a supplied
pool-equality premise or a verifier-only empty-cache restart.

The result is deterministic. It assigns no uniform law to the recovered
source and makes no claim that a continuation may inspect secret setup
state in a public adversary interface. -/
import PQSBImprove.Security.GeneratedSetup
import PQSBImprove.Security.CompletionExecution
import PQSBImprove.Security.OraclePrimitives

namespace PQSBImprove.Security.GeneratedRecovered
open OracleComp OracleSpec Selection Segwit Sighash Transaction Generator
open TypedHashChain ByteDoubleHash LazyDoubleHash LazyDoubleHashFlat CausalByteHistory

variable {bound : Nat} {Result : Type}

/-- The literal raw loader records every input in order, with repeats. -/
theorem rawScan_log (inputs : List (Input bound)) (source : Input bound → Middle) :
    tableQueryLog (GeneratedPool.rawScan inputs) source =
      inputs.map (fun input => ⟨input, source input⟩) := by
  induction inputs with
  | nil => rfl
  | cons input rest ih =>
    simp only [GeneratedPool.rawScan, tableQueryLog_bind, tableQueryLog_query,
      tableQueryLog_pure, List.append_nil, ih, List.map_cons, List.singleton_append]

/-- Every setup query remains in the complete original client log,
regardless of what its answer-dependent continuation does. -/
theorem prefix_receipt (inputs : List (Input bound))
    (continuation : List Middle → OracleComp (byteSpec bound) Result)
    (source : Input bound → Middle) (input : Input bound) (member : input ∈ inputs) :
    (⟨input, source input⟩ : Sigma (byteSpec bound)) ∈
      tableQueryLog (GeneratedPool.rawScan inputs >>= continuation) source := by
  rw [tableQueryLog_bind, rawScan_log]
  exact List.mem_append_left _ (List.mem_map.mpr ⟨input, member, rfl⟩)

/-- Replaying a complete good execution retains the same first-layer
response at each actually logged outer address. No equality is asserted
at unqueried addresses of the recovered table. -/
theorem recovered_outer (enough : 32 ≤ bound)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (client : OracleComp (byteSpec bound) Result)
    (good : (PrefixCounting.observation alpha beta flat (compile bound enough client) (empty _ _)).2.failed = false)
    (input : Outside32 bound)
    (recorded :
      let result := PrefixCounting.observation alpha beta flat (compile bound enough client) (empty _ _)
      let source := CompletionExecution.byteSource enough result.2
      (⟨input.val, source input.val⟩ : Sigma (byteSpec bound)) ∈ tableQueryLog client source) :
    let result := PrefixCounting.observation alpha beta flat (compile bound enough client) (empty _ _)
    CompletionExecution.byteSource enough result.2 input.val = alpha input := by
  let result := PrefixCounting.observation alpha beta flat (compile bound enough client) (empty _ _)
  let source := CompletionExecution.byteSource enough result.2
  have replayed := CompletionExecution.byte_replay enough alpha beta flat client good
  have sameLog : result.1.2 = relabel enough (tableQueryLog client source) :=
    (congrArg Prod.snd replayed).symm
  have logged : (⟨Sum.inl input, source input.val⟩ : Sigma (splitSpec bound)) ∈ result.1.2 := by
    rw [sameLog]
    change _ ∈ (tableQueryLog client source).map
      (fun entry => (⟨queryEquiv bound enough entry.1, entry.2⟩ : Sigma (splitSpec bound)))
    apply List.mem_map.mpr
    refine ⟨⟨input.val, source input.val⟩, recorded, ?_⟩
    exact congrArg (fun query => (⟨query, source input.val⟩ : Sigma (splitSpec bound)))
      (queryEquiv_outside bound enough input)
  have supported := (InnerSelector.table_facts alpha beta flat (compile bound enough client)).1
  rw [LazyDoubleHashFlat.program, FlatAgreement.fixed_run] at supported
  have cached := FlatAgreement.logged_cached flat (compile bound enough client) (empty _ _)
    (empty_invariant _ _) (FlatAgreement.consistent_empty flat) result supported good _ logged
  have consistent := (InnerSelector.table_facts alpha beta flat (compile bound enough client)).2
  exact (consistent.first input (source input.val) cached).symm

/-- The complete generated client, with no restriction on subsequent
hash queries or on the continuation's return value. -/
def client (enough : 60 ≤ bound) (cells : Equiv.Perm KeyMaterial.Cell)
    (offsets : KeyMaterial.Cell → KeyMaterial.Offset)
    (continuation : List Middle → OracleComp (byteSpec bound) Result) : OracleComp (byteSpec bound) Result :=
  GeneratedPool.rawScan (List.ofFn fun index => (GeneratedPool.root enough cells offsets index).val) >>= continuation

/-- Appending verification, completion or any other adaptive continuation
retains the original generated setup prefix in the same program. -/
theorem client_bind (enough : 60 ≤ bound) (cells : Equiv.Perm KeyMaterial.Cell)
    (offsets : KeyMaterial.Cell → KeyMaterial.Offset)
    (continuation : List Middle → OracleComp (byteSpec bound) Result)
    {Next : Type} (next : Result → OracleComp (byteSpec bound) Next) :
    client enough cells offsets continuation >>= next =
      client enough cells offsets (fun roots => continuation roots >>= next) := by
  simp only [client, bind_assoc]

/-- The byte-level generated prefix is exactly the existing split-interface
root scan, followed by the same compiled continuation. -/
theorem client_compile (enough : 60 ≤ bound) (cells : Equiv.Perm KeyMaterial.Cell)
    (offsets : KeyMaterial.Cell → KeyMaterial.Offset)
    (continuation : List Middle → OracleComp (byteSpec bound) Result) :
    compile bound (by omega : 32 ≤ bound) (client enough cells offsets continuation) =
      GeneratedPool.scan (List.ofFn (GeneratedPool.root enough cells offsets)) >>=
        fun roots => compile bound (by omega : 32 ≤ bound) (continuation roots) := by
  have prefixEq : compile bound (by omega : 32 ≤ bound)
      (GeneratedPool.rawScan (List.ofFn fun index => (GeneratedPool.root enough cells offsets index).val)) =
        GeneratedPool.scan (List.ofFn (GeneratedPool.root enough cells offsets)) := by
    simpa only [List.map_ofFn, Function.comp_def] using GeneratedPool.compile_rawScan (by omega : 32 ≤ bound)
      (List.ofFn (GeneratedPool.root enough cells offsets))
  change simulateQ _ (_ >>= _) = _
  rw [simulateQ_bind]
  change compile bound (by omega) (GeneratedPool.rawScan _) >>= _ = _
  rw [prefixEq]
  rfl

/-- All 113 recovered root values are derived from the actual full run. -/
theorem recovered_roots (enough : 60 ≤ bound) (cells : Equiv.Perm KeyMaterial.Cell)
    (offsets : KeyMaterial.Cell → KeyMaterial.Offset)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (continuation : List Middle → OracleComp (byteSpec bound) Result)
    (good : (PrefixCounting.observation alpha beta flat
      (compile bound (by omega : 32 ≤ bound) (client enough cells offsets continuation)) (empty _ _)).2.failed = false)
    (index : Fin 113) :
    let result := PrefixCounting.observation alpha beta flat
      (compile bound (by omega : 32 ≤ bound) (client enough cells offsets continuation)) (empty _ _)
    CompletionExecution.byteSource (by omega : 32 ≤ bound) result.2
      (GeneratedPool.root enough cells offsets index).val = GeneratedPool.tags enough cells offsets alpha index := by
  apply recovered_outer (by omega) alpha beta flat (client enough cells offsets continuation) good
    (GeneratedPool.root enough cells offsets index)
  dsimp only
  apply prefix_receipt
  exact List.mem_ofFn.mpr ⟨index, rfl⟩

/-- SHA values in the total verifier interpretation coincide with actual
setup tags at every exact generated 60-byte DER opening. -/
theorem recovered_sha (enough : 60 ≤ bound) (cells : Equiv.Perm KeyMaterial.Cell)
    (offsets : KeyMaterial.Cell → KeyMaterial.Offset)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (ripemd : Bytes → Terminal)
    (continuation : List Middle → OracleComp (byteSpec bound) Result)
    (good : (PrefixCounting.observation alpha beta flat
      (compile bound (by omega : 32 ≤ bound) (client enough cells offsets continuation)) (empty _ _)).2.failed = false)
    (index : Fin 113) :
    let result := PrefixCounting.observation alpha beta flat
      (compile bound (by omega : 32 ≤ bound) (client enough cells offsets continuation)) (empty _ _)
    (CompletionExecution.algorithms (CompletionExecution.byteSource (by omega) result.2) ripemd).sha256
      (ReferenceKeys.references cells offsets index).bytes = GeneratedPool.tags enough cells offsets alpha index := by
  have same := recovered_roots enough cells offsets alpha beta flat continuation good index
  dsimp only at same ⊢
  rw [← GeneratedPool.root_bytes enough cells offsets index, ← CompletionExecution.algorithms_source]
  exact same

/-- The recovery algorithm's exact reference commitments are the public
pool computed by the actual generated setup, for the same RIPEMD table. -/
theorem recovered_pool (enough : 60 ≤ bound) (cells : Equiv.Perm KeyMaterial.Cell)
    (offsets : KeyMaterial.Cell → KeyMaterial.Offset)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (ripemd : Bytes → Terminal)
    (continuation : List Middle → OracleComp (byteSpec bound) Result)
    (good : (PrefixCounting.observation alpha beta flat
      (compile bound (by omega : 32 ≤ bound) (client enough cells offsets continuation)) (empty _ _)).2.failed = false) :
    let result := PrefixCounting.observation alpha beta flat
      (compile bound (by omega : 32 ≤ bound) (client enough cells offsets continuation)) (empty _ _)
    referencePool (CompletionExecution.algorithms
      (CompletionExecution.byteSource (by omega) result.2) ripemd).scriptHash (ReferenceKeys.references cells offsets) =
        GeneratedPool.pool enough cells offsets alpha ripemd := by
  dsimp only
  funext index
  change ripemd (List.ofFn ((CompletionExecution.algorithms _ ripemd).sha256
    (ReferenceKeys.references cells offsets index).bytes)) = ripemd (List.ofFn (GeneratedPool.tags enough cells offsets alpha index))
  rw [recovered_sha enough cells offsets alpha beta flat ripemd continuation good index]

/-- Bounded RIPEMD interpretation used by the charged primitive compiler. -/
def terminalBytes (terminal : Input bound → Terminal) (input : Bytes) : Terminal :=
  if fits : input.length ≤ bound then terminal (ofBytes input fits) else fun _ => 0

/-- The two recovered verifier interfaces are literally the same functions. -/
theorem algorithms_eq (source : Input bound → Middle) (terminal : Input bound → Terminal) :
    OraclePrimitives.algorithms (source, terminal) = CompletionExecution.algorithms source (terminalBytes terminal) := rfl

/-- The charged raw verifier obtains the same exact public pool. The
RIPEMD calls use their original bounded byte addresses and table. -/
theorem primitive_pool (enough : 60 ≤ bound) (cells : Equiv.Perm KeyMaterial.Cell)
    (offsets : KeyMaterial.Cell → KeyMaterial.Offset)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (terminal : Input bound → Terminal)
    (continuation : List Middle → OracleComp (byteSpec bound) Result)
    (good : (PrefixCounting.observation alpha beta flat
      (compile bound (by omega : 32 ≤ bound) (client enough cells offsets continuation)) (empty _ _)).2.failed = false) :
    let result := PrefixCounting.observation alpha beta flat
      (compile bound (by omega : 32 ≤ bound) (client enough cells offsets continuation)) (empty _ _)
    referencePool (OraclePrimitives.algorithms
      (CompletionExecution.byteSource (by omega) result.2, terminal)).scriptHash (ReferenceKeys.references cells offsets) =
        GeneratedPool.pool enough cells offsets alpha (terminalBytes terminal) := by
  dsimp only
  rw [algorithms_eq]
  exact recovered_pool enough cells offsets alpha beta flat (terminalBytes terminal) continuation good

end PQSBImprove.Security.GeneratedRecovered
