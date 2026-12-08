/- Exclude a programmed released word equalling an honest generated SHA
root tag using the actual visible log. The root loader contributes a60-byte
input and the retained released scan contributes a32-byte input. No rejected
reply, global collision-resistance assumption or new probability charge is
needed once visible raw collision safety has been established. -/
import PQSBImprove.Security.SourceRetainedHistory
import PQSBImprove.Security.ReleasedTagCollision

namespace PQSBImprove.Security.RetainedTagDisjoint
open OracleComp OracleSpec Selection Segwit Sighash CanonicalFields Generator
open TypedHashChain ByteDoubleHash CausalByteHistory LazyDoubleHash CausalErasure

variable {bound : Nat}

attribute [local irreducible] PrefixCounting.observation GeneratedRecovered.client
  GeneratedPool.rawScan GeneratedPool.root ByteDoubleHash.compile

/-- The promoted successful candidate contains each actual released word. -/
theorem visible_inner {Nonce : Type} [DecidableEq Nonce]
    (enough : 520 ≤ bound) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound) (alpha : Outside32 bound → Middle)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
    (context : Context) (values : Middle × Middle)
    (nonces : Nonce → SourceByteBounds.Nonce) (attempted : List Nonce)
    (selected : Nonce) (visited : selected ∈ attempted) (words : FixedQueries.AllWords) (gate : Fin 9) :
    (⟨Sum.inr (alpha (CanonicalBlocks.input bound pool first pub fits
      (SourceComponentLocality.label bound enough pool first pub fits outside context values (nonces selected), gate))),
      CanonicalBlocks.responseEquiv.symm (words gate)⟩ : Sigma (splitSpec bound)) ∈
      SourceRetainedHistory.visibleScan enough pool first pub fits alpha outside context values nonces attempted (some selected) words := by
  rw [SourceRetainedHistory.visibleScan, MinimalScanAnnotations.kept_flatMap]
  apply List.mem_flatMap.mpr
  refine ⟨selected, visited, ?_⟩
  rw [ReleasedScanAnnotations.reveal_kept, ite_eq_left rfl]
  apply List.mem_map.mpr
  refine ⟨(false, _), ?_, rfl⟩
  apply List.mem_append_right
  apply List.mem_flatten.mpr
  exact ⟨_, List.mem_ofFn.mpr ⟨gate, rfl⟩, List.mem_cons_of_mem _ List.mem_cons_self⟩

private theorem scan_log {Outer Value : Type} [DecidableEq Outer] [DecidableEq Value]
    (alpha : Outer → Value) (beta : Value → Value) (flat : Outer → Value)
    (inputs : List Outer) (cache : Cache Outer Value)
    (valid : DeferredPrivateTables.Consistent alpha beta flat cache) :
    (PrefixCounting.observation alpha beta flat (GeneratedPool.scan inputs) cache).1.2 =
      inputs.map (fun input => (⟨Sum.inl input, alpha input⟩ : Sigma (spec Outer Value))) := by
  induction inputs generalizing cache with
  | nil => simp only [GeneratedPool.scan, PrefixCounting.observation_pure, List.map_nil]
  | cons input rest ih =>
    change (PrefixCounting.observation alpha beta flat
      (liftM ((spec Outer Value).query (.inl input)) >>= fun value =>
        GeneratedPool.scan rest >>= fun values => pure (value :: values)) cache).1.2 = _
    rw [PrefixCounting.observation_query]
    simp only [SourceExecution.observation_bind, PrefixCounting.observation_pure,
      List.append_nil, List.map_cons]
    rw [ih _ (DeferredPrivateTables.answer_consistent alpha beta flat (Sum.inl input) cache valid),
      DeferredPrivateTables.answer_value alpha beta flat (Sum.inl input) cache valid]

private theorem scan_member {Outer Value Result : Type} [DecidableEq Outer] [DecidableEq Value]
    (alpha : Outer → Value) (beta : Value → Value) (flat : Outer → Value)
    (inputs : List Outer) (next : List Value → OracleComp (spec Outer Value) Result)
    (input : Outer) (member : input ∈ inputs) :
    (⟨Sum.inl input, alpha input⟩ : Sigma (spec Outer Value)) ∈
      (PrefixCounting.observation alpha beta flat (GeneratedPool.scan inputs >>= next) (empty _ _)).1.2 := by
  rw [SourceExecution.observation_bind]
  apply List.mem_append_left
  rw [scan_log alpha beta flat inputs (empty _ _) (DeferredPrivateTables.consistent_empty alpha beta flat)]
  exact List.mem_map.mpr ⟨input, member, rfl⟩

private theorem unlabel_outer (enough : 32 ≤ bound) (log : QueryLog (splitSpec bound))
    (input : Outside32 bound) (value : Middle)
    (member : (⟨Sum.inl input, value⟩ : Sigma (splitSpec bound)) ∈ log) :
    (⟨input.val, value⟩ : Sigma (byteSpec bound)) ∈ unlabel enough log := by
  apply List.mem_map.mpr
  refine ⟨⟨Sum.inl input, value⟩, member, ?_⟩
  apply congrArg (fun query => (⟨query, value⟩ : Sigma (byteSpec bound)))
  exact (queryEquiv bound enough).symm_apply_eq.mpr (queryEquiv_outside bound enough input).symm

/-- Every actual generated prefix records its honest tag at the root. -/
theorem generated_root {Result : Type} (enough : 60 ≤ bound)
    (cells : Equiv.Perm KeyMaterial.Cell) (offsets : KeyMaterial.Cell → KeyMaterial.Offset)
    (continuation : List Middle → OracleComp (byteSpec bound) Result)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (index : Fin 113) :
    (⟨(GeneratedPool.root enough cells offsets index).val, GeneratedPool.tags enough cells offsets alpha index⟩ : Sigma (byteSpec bound)) ∈
      unlabel (by omega) (PrefixCounting.observation alpha beta flat
        (compile bound (by omega) (GeneratedRecovered.client enough cells offsets continuation)) (empty _ _)).1.2 := by
  apply unlabel_outer
  rw [GeneratedRecovered.client_compile]
  exact scan_member alpha beta flat (List.ofFn (GeneratedPool.root enough cells offsets))
    (fun roots => compile bound (by omega) (continuation roots))
    (GeneratedPool.root enough cells offsets index) (List.mem_ofFn.mpr ⟨index, rfl⟩)

/-- Only actual visible-history safety is consumed. The complete generated
prefix and the promoted released scan provide both distinct raw receipts. -/
theorem disjoint {Nonce Result : Type} [DecidableEq Nonce]
    (enough : 520 ≤ bound) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
    (context : Context) (values : Middle × Middle)
    (nonces : Nonce → SourceByteBounds.Nonce) (attempted : List Nonce)
    (selected : Nonce) (visited : selected ∈ attempted) (words : FixedQueries.AllWords)
    (cells : Equiv.Perm KeyMaterial.Cell) (offsets : KeyMaterial.Cell → KeyMaterial.Offset)
    (continuation : List Middle → OracleComp (byteSpec bound) Result)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (post : QueryLog (splitSpec bound)) :
    let pre := (PrefixCounting.observation alpha beta flat
      (compile bound (by omega) (GeneratedRecovered.client (by omega) cells offsets continuation)) (empty _ _)).1.2
    let scan := SourceRetainedHistory.visibleScan enough pool first pub fits alpha outside context values nonces attempted (some selected) words
    ¬ ObservedCompletion.RawCollision (unlabel (by omega) (pre ++ scan ++ post)) →
      ∀ gate index, CanonicalBlocks.responseEquiv.symm (words gate) ≠ GeneratedPool.tags (by omega) cells offsets alpha index := by
  dsimp only
  intro safe gate index same
  let pre := (PrefixCounting.observation alpha beta flat
    (compile bound (by omega : 32 ≤ bound) (GeneratedRecovered.client (by omega) cells offsets continuation)) (empty _ _)).1.2
  let scan := SourceRetainedHistory.visibleScan enough pool first pub fits alpha outside context values nonces attempted (some selected) words
  let target := CanonicalBlocks.input bound pool first pub fits
    (SourceComponentLocality.label bound enough pool first pub fits outside context values (nonces selected), gate)
  have root := generated_root (by omega) cells offsets continuation alpha beta flat index
  have inner := visible_inner enough pool first pub fits alpha outside context values nonces attempted selected visited words gate
  have rawInner : (⟨encoded (by omega) (alpha target), CanonicalBlocks.responseEquiv.symm (words gate)⟩ : Sigma (byteSpec bound)) ∈
      unlabel (by omega) scan := by
    apply List.mem_map.mpr
    refine ⟨⟨Sum.inr (alpha target), CanonicalBlocks.responseEquiv.symm (words gate)⟩, inner, ?_⟩
    apply congrArg (fun query => (⟨query, CanonicalBlocks.responseEquiv.symm (words gate)⟩ : Sigma (byteSpec bound)))
    exact (queryEquiv bound (by omega)).symm_apply_eq.mpr (queryEquiv_encoded bound (by omega) (alpha target)).symm
  change ¬ ObservedCompletion.RawCollision (unlabel (by omega : 32 ≤ bound) (pre ++ scan ++ post)) at safe
  simp only [unlabel, rename, List.map_append] at safe
  rw [same] at rawInner
  exact safe (ReleasedTagCollision.root_inner_collision (by omega) cells offsets _ index (alpha target) _
    (List.mem_append_left _ (List.mem_append_left _ root))
    (List.mem_append_left _ (List.mem_append_right _ rawInner)))

end PQSBImprove.Security.RetainedTagDisjoint
