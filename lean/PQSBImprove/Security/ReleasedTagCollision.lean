/- A released canonical word cannot equal a generated honest SHA tag on
the same collision-free physical run. The word has an actual32-byte H2
receipt and the tag has its actual60-byte generated-root receipt. The
selected candidate's query membership follows from physical first success,
not from a hypothetical scan of unvisited candidates. -/
import PQSBImprove.Security.SourceScanOrder
import PQSBImprove.Security.GeneratedRecovered

namespace PQSBImprove.Security.ReleasedTagCollision
open OracleComp OracleSpec Selection Segwit Sighash CanonicalFields Generator
open TypedHashChain ByteDoubleHash ByteOracleDomains SourceScan SourceScanTrace

variable {bound : Nat}

theorem root_ne_inner (enough : 60 ≤ bound) (cells : Equiv.Perm KeyMaterial.Cell)
    (offsets : KeyMaterial.Cell → KeyMaterial.Offset) (index : Fin 113) (middle : Middle) :
    (GeneratedPool.root enough cells offsets index).val ≠ encoded (by omega) middle := by
  intro equal
  have length := congrArg (fun input : Input bound => (bytes input).length) equal
  simp only [GeneratedPool.root_bytes, ReferenceKeys.references_bytes_length,
    bytes_encoded, List.length_ofFn] at length
  omega

theorem root_inner_collision (enough : 60 ≤ bound) (cells : Equiv.Perm KeyMaterial.Cell)
    (offsets : KeyMaterial.Cell → KeyMaterial.Offset) (raw : QueryLog (byteSpec bound))
    (index : Fin 113) (middle value : Middle)
    (rootReceipt : (⟨(GeneratedPool.root enough cells offsets index).val, value⟩ : Sigma (byteSpec bound)) ∈ raw)
    (innerReceipt : (⟨encoded (by omega) middle, value⟩ : Sigma (byteSpec bound)) ∈ raw) :
    ObservedCompletion.RawCollision raw :=
  ⟨_, _, value, rootReceipt, innerReceipt, root_ne_inner enough cells offsets index middle⟩

/-- Each returned canonical coordinate retains its actual second SHA
address and answer in the same canonical-query log. -/
theorem canonical_receipt (enough : 520 ≤ bound) (tables : FullTables bound)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound) (fields : Fields) (gate : Fin 9) :
    ∃ middle,
      (⟨encoded (by omega) middle, CanonicalBlocks.responseEquiv.symm
        ((evalWithAnswerFn (QueryImpl.ofFn (liftFull tables))
          (FullChallengeProgram.canonical enough pool first pub fits fields)) gate)⟩ : Sigma (byteSpec bound)) ∈
        rawLog tables (FullChallengeProgram.canonical enough pool first pub fits fields) := by
  let input := (CanonicalBlocks.input bound pool first pub fits (fields, gate)).val
  have value : CanonicalBlocks.responseEquiv.symm
      ((evalWithAnswerFn (QueryImpl.ofFn (liftFull tables))
        (FullChallengeProgram.canonical enough pool first pub fits fields)) gate) =
      tables.1 (encoded (by omega) (tables.1 input)) := by
    simp only [FullChallengeProgram.canonical, evalWithAnswerFn_fin_mOfFn,
      FullChallengeProgram.wordDigest, evalWithAnswerFn_map, FullChallengeProgram.digest_full]
    exact CanonicalBlocks.responseEquiv.symm_apply_apply _
  refine ⟨tables.1 input, ?_⟩
  rw [value, FullChallengeProgram.canonical, rawLog_family]
  apply List.mem_flatten.mpr
  refine ⟨_, List.mem_ofFn.mpr ⟨gate, rfl⟩, ?_⟩
  rw [FullChallengeProgram.wordDigest, rawLog_map, SourceScanTrace.digest_log]
  exact List.mem_cons_of_mem _ List.mem_cons_self

theorem candidate_receipt (enough : 520 ≤ bound) (tables : FullTables bound)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound) (context : Context) (values : Middle × Middle)
    (nonce : SourceByteBounds.Nonce) (gate : Fin 9) :
    ∃ middle,
      (⟨encoded (by omega) middle, CanonicalBlocks.responseEquiv.symm
        ((evalWithAnswerFn (QueryImpl.ofFn (liftFull tables))
          (afterPreread enough pool first pub fits context values nonce)) gate)⟩ : Sigma (byteSpec bound)) ∈
        rawLog tables (afterPreread enough pool first pub fits context values nonce) := by
  simp only [afterPreread, evalWithAnswerFn_bind, rawLog_bind]
  obtain ⟨middle, present⟩ := canonical_receipt enough tables pool first pub fits
    (preparedFields context values nonce (evalWithAnswerFn (QueryImpl.ofFn (liftFull tables))
      (FullChallengeProgram.digest enough
        (ofBytes (littleEndian 4 nonce.1.toNat) (by simp only [littleEndian_length]; omega))))) gate
  exact ⟨middle, List.mem_append_right _ present⟩

/-- This receipt is in the actual first-success scan, including repeated
schedule entries. No signature is attributed to an unvisited suffix. -/
theorem released_receipt {Nonce Payload : Type} (enough : 520 ≤ bound) (tables : FullTables bound)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound) (context : Context) (values : Middle × Middle)
    (nonces : Nonce → SourceByteBounds.Nonce) (accept : SigningWordFibers.WordBlock → Option Payload)
    (schedule : List Nonce) (chosen : Nonce) (payload : Payload) (words : SigningWordFibers.WordBlock)
    (returned : evalWithAnswerFn (QueryImpl.ofFn (liftFull tables))
      (scan accept (fun nonce => afterPreread enough pool first pub fits context values (nonces nonce)) schedule) =
        some (chosen, payload, words)) (gate : Fin 9) :
    ∃ middle, (⟨encoded (by omega) middle, CanonicalBlocks.responseEquiv.symm (words gate)⟩ : Sigma (byteSpec bound)) ∈
      rawLog tables (scan accept (fun nonce => afterPreread enough pool first pub fits context values (nonces nonce)) schedule) := by
  let attempt := fun nonce => afterPreread enough pool first pub fits context values (nonces nonce)
  obtain ⟨before, after, _, _, selected, _, visitedEq⟩ :=
    SourceScanOrder.success_split accept attempt (liftFull tables) schedule chosen payload words returned
  have visited : chosen ∈ SourceScanTrace.visited accept
      (fun nonce => evalWithAnswerFn (QueryImpl.ofFn (liftFull tables)) (attempt nonce)) schedule := by
    rw [visitedEq]
    exact List.mem_append_right _ List.mem_cons_self
  obtain ⟨middle, present⟩ := candidate_receipt enough tables pool first pub fits context values (nonces chosen) gate
  change ∃ middle, _
  refine ⟨middle, ?_⟩
  have inclusion := rawLog_mono tables (attempt chosen) (scan accept attempt schedule)
    (visited_log accept attempt (liftFull tables) schedule chosen visited)
  have same := congrFun selected gate
  rw [same] at present
  exact inclusion present

/-- A caller may append arbitrary pre/post/verification work, but both
receipts must belong to that same actual log. -/
theorem released_disjoint {Nonce Payload : Type} (enough : 520 ≤ bound) (tables : FullTables bound)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound) (context : Context) (values : Middle × Middle)
    (nonces : Nonce → SourceByteBounds.Nonce) (accept : SigningWordFibers.WordBlock → Option Payload)
    (schedule : List Nonce) (chosen : Nonce) (payload : Payload) (words : SigningWordFibers.WordBlock)
    (returned : evalWithAnswerFn (QueryImpl.ofFn (liftFull tables))
      (scan accept (fun nonce => afterPreread enough pool first pub fits context values (nonces nonce)) schedule) =
        some (chosen, payload, words))
    (cells : Equiv.Perm KeyMaterial.Cell) (offsets : KeyMaterial.Cell → KeyMaterial.Offset)
    (raw : QueryLog (byteSpec bound))
    (roots : ∀ index, (⟨(GeneratedPool.root (by omega) cells offsets index).val,
      tables.1 (GeneratedPool.root (by omega) cells offsets index).val⟩ : Sigma (byteSpec bound)) ∈ raw)
    (scanIncluded : rawLog tables (scan accept
      (fun nonce => afterPreread enough pool first pub fits context values (nonces nonce)) schedule) ⊆ raw)
    (safe : ¬ ObservedCompletion.RawCollision raw) (gate : Fin 9) (index : Fin 113) :
    CanonicalBlocks.responseEquiv.symm (words gate) ≠
      tables.1 (GeneratedPool.root (by omega) cells offsets index).val := by
  intro same
  obtain ⟨middle, present⟩ := released_receipt enough tables pool first pub fits context values nonces accept
    schedule chosen payload words returned gate
  rw [same] at present
  exact safe (root_inner_collision (by omega) cells offsets raw index middle _ (roots index) (scanIncluded present))

/-- The literal generated loader supplies all honest-root receipts even
when subsequent work never rereads a root. -/
theorem generated_roots {Result : Type} (enough : 60 ≤ bound)
    (cells : Equiv.Perm KeyMaterial.Cell) (offsets : KeyMaterial.Cell → KeyMaterial.Offset)
    (continuation : List Middle → OracleComp (byteSpec bound) Result)
    (source : Input bound → Middle) (index : Fin 113) :
    (⟨(GeneratedPool.root enough cells offsets index).val,
      source (GeneratedPool.root enough cells offsets index).val⟩ : Sigma (byteSpec bound)) ∈
      tableQueryLog (GeneratedRecovered.client enough cells offsets continuation) source :=
  GeneratedRecovered.prefix_receipt
    (List.ofFn fun index => (GeneratedPool.root enough cells offsets index).val)
    continuation source _ (List.mem_ofFn.mpr ⟨index, rfl⟩)

theorem generated_disjoint {Nonce Payload Result : Type} (enough : 520 ≤ bound) (tables : FullTables bound)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound) (context : Context) (values : Middle × Middle)
    (nonces : Nonce → SourceByteBounds.Nonce) (accept : SigningWordFibers.WordBlock → Option Payload)
    (schedule : List Nonce) (chosen : Nonce) (payload : Payload) (words : SigningWordFibers.WordBlock)
    (returned : evalWithAnswerFn (QueryImpl.ofFn (liftFull tables))
      (scan accept (fun nonce => afterPreread enough pool first pub fits context values (nonces nonce)) schedule) =
        some (chosen, payload, words))
    (cells : Equiv.Perm KeyMaterial.Cell) (offsets : KeyMaterial.Cell → KeyMaterial.Offset)
    (continuation : List Middle → OracleComp (byteSpec bound) Result)
    (scanIncluded : rawLog tables (scan accept
      (fun nonce => afterPreread enough pool first pub fits context values (nonces nonce)) schedule) ⊆
        tableQueryLog (GeneratedRecovered.client (by omega) cells offsets continuation) tables.1)
    (safe : ¬ ObservedCompletion.RawCollision
      (tableQueryLog (GeneratedRecovered.client (by omega) cells offsets continuation) tables.1))
    (gate : Fin 9) (index : Fin 113) :
    CanonicalBlocks.responseEquiv.symm (words gate) ≠
      tables.1 (GeneratedPool.root (by omega) cells offsets index).val :=
  released_disjoint enough tables pool first pub fits context values nonces accept schedule chosen payload words returned
    cells offsets _ (generated_roots (by omega) cells offsets continuation tables.1) scanIncluded safe gate index

/-- A typed middle phase is a sublog of the literal generated loader and
the actual answer-dependent typed pre/middle/post pipeline. -/
theorem generated_typed_included {Before Reply Result : Type} (enough : 60 ≤ bound)
    (tables : FullTables bound) (cells : Equiv.Perm KeyMaterial.Cell)
    (offsets : KeyMaterial.Cell → KeyMaterial.Offset)
    (pre : List Middle → OracleComp (SharedBaseQueries.RawSpec bound) Before)
    (middle : Before → OracleComp (SharedBaseQueries.RawSpec bound) Reply)
    (post : Before → Reply → OracleComp (SharedBaseQueries.RawSpec bound) Result) :
    let roots := evalWithAnswerFn (QueryImpl.ofFn tables.1)
      (GeneratedPool.rawScan (List.ofFn fun index => (GeneratedPool.root enough cells offsets index).val))
    let before := evalWithAnswerFn (QueryImpl.ofFn (liftFull tables)) (pre roots)
    rawLog tables (middle before) ⊆
      tableQueryLog (GeneratedRecovered.client enough cells offsets (fun roots =>
        OracleScript.compile tables.2 (do
          let before ← pre roots
          let reply ← middle before
          post before reply))) tables.1 := by
  dsimp only
  rw [GeneratedRecovered.client, tableQueryLog_bind]
  change _ ⊆ _ ++ rawLog tables _
  rw [rawLog_bind, rawLog_bind]
  intro entry member
  exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ member))

/-- The full generated typed pipeline discharges receipt containment.
Only the actual scan return and actual same-log collision exclusion remain
as event conditions; no root/candidate query provenance is supplied. -/
theorem pipeline_disjoint {Nonce Payload Before Result : Type} (enough : 520 ≤ bound)
    (tables : FullTables bound) (cells : Equiv.Perm KeyMaterial.Cell)
    (offsets : KeyMaterial.Cell → KeyMaterial.Offset)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound)
    (pre : List Middle → OracleComp (SharedBaseQueries.RawSpec bound) Before)
    (contexts : Before → Context) (values : Before → Middle × Middle)
    (nonces : Nonce → SourceByteBounds.Nonce) (accept : SigningWordFibers.WordBlock → Option Payload)
    (schedule : List Nonce)
    (post : Before → Option (Nonce × Payload × SigningWordFibers.WordBlock) →
      OracleComp (SharedBaseQueries.RawSpec bound) Result)
    (chosen : Nonce) (payload : Payload) (words : SigningWordFibers.WordBlock) :
    let roots := evalWithAnswerFn (QueryImpl.ofFn tables.1)
      (GeneratedPool.rawScan (List.ofFn fun index => (GeneratedPool.root (by omega) cells offsets index).val))
    let before := evalWithAnswerFn (QueryImpl.ofFn (liftFull tables)) (pre roots)
    let scanning := fun before => scan accept (fun nonce =>
      afterPreread enough pool first pub fits (contexts before) (values before) (nonces nonce)) schedule
    let client := GeneratedRecovered.client (by omega) cells offsets (fun roots =>
      OracleScript.compile tables.2 (do
        let before ← pre roots
        let released ← scanning before
        post before released))
    evalWithAnswerFn (QueryImpl.ofFn (liftFull tables)) (scanning before) = some (chosen, payload, words) →
      ¬ ObservedCompletion.RawCollision (tableQueryLog client tables.1) →
      ∀ gate index, CanonicalBlocks.responseEquiv.symm (words gate) ≠
        tables.1 (GeneratedPool.root (by omega) cells offsets index).val := by
  dsimp only
  intro returned safe gate index
  apply generated_disjoint enough tables pool first pub fits _ _ nonces accept schedule chosen payload words returned
    cells offsets _ _ safe gate index
  exact generated_typed_included (by omega) tables cells offsets pre
    (fun before => scan accept (fun nonce =>
      afterPreread enough pool first pub fits (contexts before) (values before) (nonces nonce)) schedule) post

/-- In an actual good generated execution the same disjointness uses the
setup table's honest tags. This keeps the event independent of how the
unread part of the recovered source is completed. -/
theorem recovered_disjoint {Nonce Payload Result : Type} (enough : 520 ≤ bound)
    (cells : Equiv.Perm KeyMaterial.Cell) (offsets : KeyMaterial.Cell → KeyMaterial.Offset)
    (alpha : ByteDoubleHash.Outside32 bound → Middle) (beta : Middle → Middle)
    (flat : ByteDoubleHash.Outside32 bound → Middle) (terminal : BoundedBytes bound → Terminal)
    (continuation : List Middle → OracleComp (byteSpec bound) Result)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound) (context : Context) (values : Middle × Middle)
    (nonces : Nonce → SourceByteBounds.Nonce) (accept : SigningWordFibers.WordBlock → Option Payload)
    (schedule : List Nonce) (chosen : Nonce) (payload : Payload) (words : SigningWordFibers.WordBlock) :
    let result := PrefixCounting.observation alpha beta flat
      (ByteDoubleHash.compile bound (by omega : 32 ≤ bound)
        (GeneratedRecovered.client (by omega) cells offsets continuation)) (LazyDoubleHash.empty _ _)
    let source := CompletionExecution.byteSource (by omega : 32 ≤ bound) result.2
    let tables : FullTables bound := (source, terminal)
    result.2.failed = false →
    evalWithAnswerFn (QueryImpl.ofFn (liftFull tables))
      (scan accept (fun nonce => afterPreread enough pool first pub fits context values (nonces nonce)) schedule) =
        some (chosen, payload, words) →
    rawLog tables (scan accept
      (fun nonce => afterPreread enough pool first pub fits context values (nonces nonce)) schedule) ⊆
        tableQueryLog (GeneratedRecovered.client (by omega) cells offsets continuation) source →
    ¬ ObservedCompletion.RawCollision
      (tableQueryLog (GeneratedRecovered.client (by omega) cells offsets continuation) source) →
    ∀ gate index, CanonicalBlocks.responseEquiv.symm (words gate) ≠
      GeneratedPool.tags (by omega) cells offsets alpha index := by
  dsimp only
  intro good returned included safe gate index
  have different := generated_disjoint enough _ pool first pub fits context values nonces accept
    schedule chosen payload words returned cells offsets continuation included safe gate index
  dsimp only [Prod.fst] at different
  rw [GeneratedRecovered.recovered_roots (by omega) cells offsets alpha beta flat continuation good index] at different
  exact different

end PQSBImprove.Security.ReleasedTagCollision
