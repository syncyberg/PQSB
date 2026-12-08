/- The post-only recovered source retains every generated setup root from
an actual earlier execution. Restoration may replace beta/flat cached values,
but keeps alpha, ownership and presence. Final-good post execution supplies
its own source table and preserves those initial root answers. No one source
is asserted to replay both the original prefix and a programmed suffix. -/
import PQSBImprove.Security.RestoredPostCache
import PQSBImprove.Security.GeneratedRecovered
import PQSBImprove.Security.HonestOracleLocality
import PQSBImprove.Transaction.OracleDisclosure

namespace PQSBImprove.Security.RestoredGeneratedSource
open OracleComp OracleSpec Selection Segwit Sighash Generator Transaction Introspection.Malleable
open TypedHashChain ByteDoubleHash LazyDoubleHash DeferredPrivateTables CausalByteHistory

section Generic
variable {Outer Value Result : Type} [DecidableEq Outer] [DecidableEq Value] [SampleableType Value]

theorem observation_invariant (alpha : Outer → Value) (beta : Value → Value) (flat : Outer → Value)
    (client : OracleComp (spec Outer Value) Result) (cache : Cache Outer Value)
    (valid : cache.Invariant) (agrees : FlatAgreement.Consistent flat cache) :
    (PrefixCounting.observation alpha beta flat client cache).2.Invariant :=
  (FlatAgreement.run_facts flat client.withQueryLog cache valid agrees _
    (InnerSelector.run_supported alpha beta flat client.withQueryLog cache)).1

omit [SampleableType Value] in
theorem observation_consistent (alpha : Outer → Value) (beta : Value → Value) (flat : Outer → Value)
    (client : OracleComp (spec Outer Value) Result) (cache : Cache Outer Value)
    (valid : Consistent alpha beta flat cache) :
    Consistent alpha beta flat (PrefixCounting.observation alpha beta flat client cache).2 :=
  run_consistent alpha beta flat client.withQueryLog cache valid

theorem observation_good (alpha : Outer → Value) (beta : Value → Value) (flat : Outer → Value)
    (client : OracleComp (spec Outer Value) Result) (cache : Cache Outer Value)
    (valid : cache.Invariant) (agrees : FlatAgreement.Consistent flat cache)
    (good : (PrefixCounting.observation alpha beta flat client cache).2.failed = false) : cache.failed = false :=
  ((FlatAgreement.run_facts flat client.withQueryLog cache valid agrees _
    (InnerSelector.run_supported alpha beta flat client.withQueryLog cache)).2.2 good).1

theorem restored_good (alpha : Outer → Value) (beta : Value → Value) (flat : Outer → Value)
    (client : OracleComp (spec Outer Value) Result) (cache : Cache Outer Value)
    (valid : cache.Invariant) (compatible : RestoredPostCache.FirstCompatible alpha cache)
    (good : (PrefixCounting.observation alpha beta flat client
      (RestoredPostCache.restore alpha beta flat (RoutingSafety.capture cache))).2.failed = false) :
    cache.failed = false :=
  observation_good alpha beta flat client (RestoredPostCache.restore alpha beta flat (RoutingSafety.capture cache))
    (RestoredPostCache.invariant alpha beta flat cache valid compatible)
    (RestoredPostCache.consistent alpha beta flat (RoutingSafety.capture cache)).flat good

end Generic

variable {bound : Nat} {Before After : Type}


attribute [local irreducible] GeneratedPool.rawScan GeneratedPool.root Cache.Invariant PrefixCounting.observation ByteDoubleHash.compile

theorem prefix_invariant (enough : 60 ≤ bound) (cells : Equiv.Perm KeyMaterial.Cell)
    (offsets : KeyMaterial.Cell → KeyMaterial.Offset)
    (before : List Middle → OracleComp (byteSpec bound) Before)
    (alpha : Outside32 bound → Middle) (oldBeta : Middle → Middle) (oldFlat : Outside32 bound → Middle) :
    (PrefixCounting.observation alpha oldBeta oldFlat
      (compile bound (by omega) (GeneratedRecovered.client enough cells offsets before)) (empty _ _)).2.Invariant := by
  exact observation_invariant alpha oldBeta oldFlat
    (compile bound (by omega) (GeneratedRecovered.client enough cells offsets before))
    (empty _ _) (empty_invariant _ _) (FlatAgreement.consistent_empty oldFlat)

theorem prefix_consistent (enough : 60 ≤ bound) (cells : Equiv.Perm KeyMaterial.Cell)
    (offsets : KeyMaterial.Cell → KeyMaterial.Offset)
    (before : List Middle → OracleComp (byteSpec bound) Before)
    (alpha : Outside32 bound → Middle) (oldBeta : Middle → Middle) (oldFlat : Outside32 bound → Middle) :
    Consistent alpha oldBeta oldFlat (PrefixCounting.observation alpha oldBeta oldFlat
      (compile bound (by omega) (GeneratedRecovered.client enough cells offsets before)) (empty _ _)).2 :=
  observation_consistent alpha oldBeta oldFlat
    (compile bound (by omega) (GeneratedRecovered.client enough cells offsets before))
    (empty _ _) (consistent_empty alpha oldBeta oldFlat)

/-- A recorded outer reply is stored in the actual final cache. -/
theorem stored_outer (enough : 32 ≤ bound)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (client : OracleComp (byteSpec bound) Before)
    (good : (PrefixCounting.observation alpha beta flat (compile bound enough client) (empty _ _)).2.failed = false)
    (input : Outside32 bound)
    (recorded :
      let result := PrefixCounting.observation alpha beta flat (compile bound enough client) (empty _ _)
      let source := CompletionExecution.byteSource enough result.2
      (⟨input.val, source input.val⟩ : Sigma (byteSpec bound)) ∈ tableQueryLog client source) :
    (PrefixCounting.observation alpha beta flat (compile bound enough client) (empty _ _)).2.first input =
      some (alpha input) := by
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
  have cached := RestoredPostCache.logged_cached alpha beta flat (compile bound enough client)
    (empty _ _) (empty_invariant _ _) (FlatAgreement.consistent_empty flat) good _ logged
  have consistent := observation_consistent alpha beta flat (compile bound enough client)
    (empty _ _) (consistent_empty alpha beta flat)
  change result.2.first input = some (source input.val) at cached
  exact cached.trans (congrArg some (consistent.first input (source input.val) cached).symm)

/-- Actual setup receipts, not a supplied root-cache hypothesis, establish
all initial root entries on the same original good prefix execution. -/
theorem prefix_roots (enough : 60 ≤ bound) (cells : Equiv.Perm KeyMaterial.Cell)
    (offsets : KeyMaterial.Cell → KeyMaterial.Offset)
    (before : List Middle → OracleComp (byteSpec bound) Before)
    (alpha : Outside32 bound → Middle) (oldBeta : Middle → Middle) (oldFlat : Outside32 bound → Middle)
    (good : (PrefixCounting.observation alpha oldBeta oldFlat
      (compile bound (by omega) (GeneratedRecovered.client enough cells offsets before)) (empty _ _)).2.failed = false) (index : Fin 113) :
    (PrefixCounting.observation alpha oldBeta oldFlat
      (compile bound (by omega) (GeneratedRecovered.client enough cells offsets before)) (empty _ _)).2.first
      (GeneratedPool.root enough cells offsets index) = some (GeneratedPool.tags enough cells offsets alpha index) := by
  apply stored_outer (by omega) alpha oldBeta oldFlat
    (GeneratedRecovered.client enough cells offsets before) good (GeneratedPool.root enough cells offsets index)
  dsimp only
  apply GeneratedRecovered.prefix_receipt
  exact List.mem_ofFn.mpr ⟨index, rfl⟩

/-- The final-good suffix derives the original prefix's good flag because
restoration retains that flag and the actual handler never clears it. -/
theorem prefix_good (enough : 60 ≤ bound) (cells : Equiv.Perm KeyMaterial.Cell)
    (offsets : KeyMaterial.Cell → KeyMaterial.Offset)
    (before : List Middle → OracleComp (byteSpec bound) Before)
    (alpha : Outside32 bound → Middle) (oldBeta : Middle → Middle) (oldFlat : Outside32 bound → Middle)
    (beta : Middle → Middle) (flat : Outside32 bound → Middle) (post : OracleComp (byteSpec bound) After)
    (good : (PrefixCounting.observation alpha beta flat (compile bound (by omega) post)
      (RestoredPostCache.restore alpha beta flat
        (RoutingSafety.capture (PrefixCounting.observation alpha oldBeta oldFlat
      (compile bound (by omega) (GeneratedRecovered.client enough cells offsets before)) (empty _ _)).2))).2.failed = false) :
    (PrefixCounting.observation alpha oldBeta oldFlat
      (compile bound (by omega) (GeneratedRecovered.client enough cells offsets before)) (empty _ _)).2.failed = false := by
  exact restored_good alpha beta flat (compile bound (by omega) post) _
    (prefix_invariant enough cells offsets before alpha oldBeta oldFlat)
    (prefix_consistent enough cells offsets before alpha oldBeta oldFlat).first good

theorem restored_outer (enough : 32 ≤ bound)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (post : OracleComp (byteSpec bound) After) (cache : Cache (Outside32 bound) Middle)
    (valid : cache.Invariant) (compatible : RestoredPostCache.FirstCompatible alpha cache)
    (good : (PrefixCounting.observation alpha beta flat (compile bound enough post)
      (RestoredPostCache.restore alpha beta flat (RoutingSafety.capture cache))).2.failed = false)
    (root : Outside32 bound) (known : cache.first root = some (alpha root)) :
    let actual := PrefixCounting.observation alpha beta flat (compile bound enough post)
      (RestoredPostCache.restore alpha beta flat (RoutingSafety.capture cache))
    CompletionExecution.byteSource enough actual.2 root.val = alpha root := by
  have restored : (RestoredPostCache.restore alpha beta flat (RoutingSafety.capture cache)).raw (.inl root) =
      some (alpha root) := by
    change (if (cache.first root).isSome then some (alpha root) else none) = _
    rw [known]
    rfl
  have preserved := RestoredPostCache.recovered_prior alpha beta flat (compile bound enough post)
    (RestoredPostCache.restore alpha beta flat (RoutingSafety.capture cache))
    (RestoredPostCache.invariant alpha beta flat cache valid compatible)
    (RestoredPostCache.consistent alpha beta flat (RoutingSafety.capture cache)).flat zeroHash good
    (.inl root) (alpha root) restored
  dsimp only
  unfold CompletionExecution.byteSource
  rw [Function.comp_apply, queryEquiv_outside]
  exact preserved

/-- Initial setup answers survive in the post-only recovered table even
when the post client never rereads those roots. -/
theorem recovered_root (enough : 60 ≤ bound) (cells : Equiv.Perm KeyMaterial.Cell)
    (offsets : KeyMaterial.Cell → KeyMaterial.Offset)
    (before : List Middle → OracleComp (byteSpec bound) Before)
    (alpha : Outside32 bound → Middle) (oldBeta : Middle → Middle) (oldFlat : Outside32 bound → Middle)
    (beta : Middle → Middle) (flat : Outside32 bound → Middle) (post : OracleComp (byteSpec bound) After)
    (good : (PrefixCounting.observation alpha beta flat (compile bound (by omega) post)
      (RestoredPostCache.restore alpha beta flat
        (RoutingSafety.capture (PrefixCounting.observation alpha oldBeta oldFlat
      (compile bound (by omega) (GeneratedRecovered.client enough cells offsets before)) (empty _ _)).2))).2.failed = false)
    (index : Fin 113) :
    let actual := PrefixCounting.observation alpha beta flat (compile bound (by omega) post)
      (RestoredPostCache.restore alpha beta flat
        (RoutingSafety.capture (PrefixCounting.observation alpha oldBeta oldFlat
      (compile bound (by omega) (GeneratedRecovered.client enough cells offsets before)) (empty _ _)).2))
    CompletionExecution.byteSource (by omega) actual.2 (GeneratedPool.root enough cells offsets index).val =
      GeneratedPool.tags enough cells offsets alpha index := by
  apply restored_outer (by omega) alpha beta flat post _
    (prefix_invariant enough cells offsets before alpha oldBeta oldFlat)
    (prefix_consistent enough cells offsets before alpha oldBeta oldFlat).first good
    (GeneratedPool.root enough cells offsets index)
  exact prefix_roots enough cells offsets before alpha oldBeta oldFlat
    (prefix_good enough cells offsets before alpha oldBeta oldFlat beta flat post good) index

/-- Source-local identities are proved before specializing the large cache expression. -/
theorem source_sha (enough : 60 ≤ bound) (cells : Equiv.Perm KeyMaterial.Cell)
    (offsets : KeyMaterial.Cell → KeyMaterial.Offset) (alpha : Outside32 bound → Middle)
    (source : Input bound → Middle)
    (same : ∀ index, source (GeneratedPool.root enough cells offsets index).val = GeneratedPool.tags enough cells offsets alpha index)
    (ripemd : Bytes → Terminal) (index : Fin 113) :
    (CompletionExecution.algorithms source ripemd).sha256 (ReferenceKeys.references cells offsets index).bytes =
      GeneratedPool.tags enough cells offsets alpha index := by
  rw [← GeneratedPool.root_bytes enough cells offsets index, ← CompletionExecution.algorithms_source]
  exact same index

theorem source_pool (enough : 60 ≤ bound) (cells : Equiv.Perm KeyMaterial.Cell)
    (offsets : KeyMaterial.Cell → KeyMaterial.Offset) (alpha : Outside32 bound → Middle)
    (source : Input bound → Middle)
    (same : ∀ index, source (GeneratedPool.root enough cells offsets index).val = GeneratedPool.tags enough cells offsets alpha index)
    (ripemd : Bytes → Terminal) :
    referencePool (CompletionExecution.algorithms source ripemd).scriptHash (ReferenceKeys.references cells offsets) =
      GeneratedPool.pool enough cells offsets alpha ripemd := by
  funext index
  change ripemd (List.ofFn ((CompletionExecution.algorithms source ripemd).sha256
    (ReferenceKeys.references cells offsets index).bytes)) = ripemd (List.ofFn (GeneratedPool.tags enough cells offsets alpha index))
  rw [source_sha enough cells offsets alpha source same ripemd index]

theorem source_agreement (enough : 60 ≤ bound) (wide : 520 ≤ bound) (cells : Equiv.Perm KeyMaterial.Cell)
    (offsets : KeyMaterial.Cell → KeyMaterial.Offset) (alpha : Outside32 bound → Middle)
    (source : Input bound → Middle)
    (same : ∀ index, source (GeneratedPool.root enough cells offsets index).val = GeneratedPool.tags enough cells offsets alpha index)
    (terminal : Input bound → Terminal) :
    let physical := liftTable (OracleDisclosure.tables (OraclePrimitives.algorithms (source, terminal)))
    let honest := liftTable (HonestOracleLocality.view wide alpha (GeneratedRecovered.terminalBytes terminal))
    let key := HonestOracleLocality.key wide alpha (GeneratedRecovered.terminalBytes terminal) cells offsets
    HonestOracleLocality.SameRoots physical honest key ∧ HashChain.commit physical key.1 = HashChain.commit honest key.1 := by
  apply HonestOracleLocality.generated_agreement wide alpha (GeneratedRecovered.terminalBytes terminal) cells offsets
  · intro index
    simp only [OracleDisclosure.tables, OraclePrimitives.algorithms,
      dite_eq_left ((bytes_bound (HonestOracleLocality.roots cells offsets index)).trans wide)]
    have inputEq : ofBytes (bytes (HonestOracleLocality.roots cells offsets index))
        ((bytes_bound _).trans wide) = (GeneratedPool.root enough cells offsets index).val := bytes_injective bound (by
      rw [bytes_ofBytes, GeneratedPool.root_bytes]
      rfl)
    rw [inputEq]
    exact same index
  · intro index
    rfl

/-- The physical post-only reference pool is the same generated public pool. -/
theorem recovered_pool (enough : 60 ≤ bound) (cells : Equiv.Perm KeyMaterial.Cell)
    (offsets : KeyMaterial.Cell → KeyMaterial.Offset)
    (before : List Middle → OracleComp (byteSpec bound) Before)
    (alpha : Outside32 bound → Middle) (oldBeta : Middle → Middle) (oldFlat : Outside32 bound → Middle)
    (beta : Middle → Middle) (flat : Outside32 bound → Middle) (post : OracleComp (byteSpec bound) After)
    (good : (PrefixCounting.observation alpha beta flat (compile bound (by omega) post)
      (RestoredPostCache.restore alpha beta flat
        (RoutingSafety.capture (PrefixCounting.observation alpha oldBeta oldFlat
      (compile bound (by omega) (GeneratedRecovered.client enough cells offsets before)) (empty _ _)).2))).2.failed = false)
    (ripemd : Bytes → Terminal) :
    let actual := PrefixCounting.observation alpha beta flat (compile bound (Nat.le_trans (by decide : 32 ≤ 60) enough) post)
      (RestoredPostCache.restore alpha beta flat (RoutingSafety.capture
        (PrefixCounting.observation alpha oldBeta oldFlat
          (compile bound (Nat.le_trans (by decide : 32 ≤ 60) enough)
            (GeneratedRecovered.client enough cells offsets before)) (empty _ _)).2))
    referencePool (CompletionExecution.algorithms (CompletionExecution.byteSource (Nat.le_trans (by decide : 32 ≤ 60) enough) actual.2) ripemd).scriptHash
      (ReferenceKeys.references cells offsets) = GeneratedPool.pool enough cells offsets alpha ripemd := by
  exact source_pool enough cells offsets alpha _
    (recovered_root enough cells offsets before alpha oldBeta oldFlat beta flat post good) ripemd

/-- Actual root and terminal agreement retains the honest key. -/
theorem honest_agreement (enough : 60 ≤ bound) (cells : Equiv.Perm KeyMaterial.Cell)
    (offsets : KeyMaterial.Cell → KeyMaterial.Offset)
    (before : List Middle → OracleComp (byteSpec bound) Before)
    (alpha : Outside32 bound → Middle) (oldBeta : Middle → Middle) (oldFlat : Outside32 bound → Middle)
    (beta : Middle → Middle) (flat : Outside32 bound → Middle) (post : OracleComp (byteSpec bound) After)
    (good : (PrefixCounting.observation alpha beta flat (compile bound (by omega) post)
      (RestoredPostCache.restore alpha beta flat
        (RoutingSafety.capture (PrefixCounting.observation alpha oldBeta oldFlat
      (compile bound (by omega) (GeneratedRecovered.client enough cells offsets before)) (empty _ _)).2))).2.failed = false)
    (wide : 520 ≤ bound) (terminal : Input bound → Terminal) :
    let actual := PrefixCounting.observation alpha beta flat (compile bound (Nat.le_trans (by decide : 32 ≤ 60) enough) post)
      (RestoredPostCache.restore alpha beta flat (RoutingSafety.capture
        (PrefixCounting.observation alpha oldBeta oldFlat
          (compile bound (Nat.le_trans (by decide : 32 ≤ 60) enough)
            (GeneratedRecovered.client enough cells offsets before)) (empty _ _)).2))
    let physical := liftTable (OracleDisclosure.tables (OraclePrimitives.algorithms (CompletionExecution.byteSource (Nat.le_trans (by decide : 32 ≤ 60) enough) actual.2, terminal)))
    let honest := liftTable (HonestOracleLocality.view wide alpha (GeneratedRecovered.terminalBytes terminal))
    let key := HonestOracleLocality.key wide alpha (GeneratedRecovered.terminalBytes terminal) cells offsets
    HonestOracleLocality.SameRoots physical honest key ∧ HashChain.commit physical key.1 = HashChain.commit honest key.1 := by
  exact source_agreement enough wide cells offsets alpha _
    (recovered_root enough cells offsets before alpha oldBeta oldFlat beta flat post good) terminal

/-- The same request-only tree retains its full payload and request transcript. -/
theorem release_run (enough : 60 ≤ bound) (cells : Equiv.Perm KeyMaterial.Cell)
    (offsets : KeyMaterial.Cell → KeyMaterial.Offset)
    (before : List Middle → OracleComp (byteSpec bound) Before)
    (alpha : Outside32 bound → Middle) (oldBeta : Middle → Middle) (oldFlat : Outside32 bound → Middle)
    (beta : Middle → Middle) (flat : Outside32 bound → Middle) (post : OracleComp (byteSpec bound) After)
    (good : (PrefixCounting.observation alpha beta flat (compile bound (by omega) post)
      (RestoredPostCache.restore alpha beta flat
        (RoutingSafety.capture (PrefixCounting.observation alpha oldBeta oldFlat
      (compile bound (by omega) (GeneratedRecovered.client enough cells offsets before)) (empty _ _)).2))).2.failed = false)
    (wide : 520 ≤ bound) (terminal : Input bound → Terminal)
    (secrets : ProbComp (Fin 113 → Item)) {Output : Type}
    (tree : Introspection.Script.SimTree UpstreamInput Item ConstructionRequests.Entry ConstructionRequests.Value 11 Output)
    (bounded : tree.Within 0) (requests : Requests ConstructionRequests.Entry ConstructionRequests.Value 11) :
    let actual := PrefixCounting.observation alpha beta flat (compile bound (Nat.le_trans (by decide : 32 ≤ 60) enough) post)
      (RestoredPostCache.restore alpha beta flat (RoutingSafety.capture
        (PrefixCounting.observation alpha oldBeta oldFlat
          (compile bound (Nat.le_trans (by decide : 32 ≤ 60) enough)
            (GeneratedRecovered.client enough cells offsets before)) (empty _ _)).2))
    let physical := liftTable (OracleDisclosure.tables (OraclePrimitives.algorithms (CompletionExecution.byteSource (Nat.le_trans (by decide : 32 ≤ 60) enough) actual.2, terminal)))
    let honest := liftTable (HonestOracleLocality.view wide alpha (GeneratedRecovered.terminalBytes terminal))
    let key := HonestOracleLocality.key wide alpha (GeneratedRecovered.terminalBytes terminal) cells offsets
    tree.run (ConstructionRequests.base secrets) physical key requests =
      tree.run (ConstructionRequests.base secrets) honest key requests := by
  apply HonestOracleLocality.request_run_eq
  exact HonestOracleLocality.sign_eq secrets _ _ _
    (honest_agreement enough cells offsets before alpha oldBeta oldFlat beta flat post good wide terminal).1
  exact bounded

end PQSBImprove.Security.RestoredGeneratedSource
