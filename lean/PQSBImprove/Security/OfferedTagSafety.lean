/- The actual offered visible history excludes a released word equalling an
honest generated SHA tag. Both receipts are in that same history: the real
113-root prephase and the promoted successful candidate. No rejected reply
or global source equality is needed. -/
import PQSBImprove.Security.GeneratedFreshClassification
import PQSBImprove.Security.RetainedTagDisjoint

namespace PQSBImprove.Security.OfferedTagSafety
open OracleComp OracleSpec Selection Segwit Sighash CanonicalFields Transaction
open TypedHashChain ByteOracleDomains ByteDoubleHash LazyDoubleHash CausalByteHistory
open Generator SigningWordFibers Introspection.Malleable Introspection.Script ReleasedContextHistory

attribute [local irreducible] PrefixCounting.observation GeneratedRecovered.client GeneratedPool.rawScan GeneratedPool.root ByteDoubleHash.compile

variable {bound : Nat} {Result Before : Type}

/-- Logging the typed result retains the complete underlying SHA receipts. -/
theorem logged_receipts (enough : 520 ≤ bound) (terminal : Input bound → Terminal)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (client : OracleComp (SharedBaseQueries.RawSpec bound) Result) (cache : Cache (Outside32 bound) Middle) :
    (PrefixCounting.observation alpha beta flat (SourceExecution.compileTyped enough terminal client.withQueryLog) cache).1.2 =
      (PrefixCounting.observation alpha beta flat (SourceExecution.compileTyped enough terminal client) cache).1.2 := by
  have erased := congrArg (fun program => PrefixCounting.observation alpha beta flat
    (SourceExecution.compileTyped enough terminal program) cache) (FlatQueryLog.forget_log client)
  have mapped : SourceExecution.compileTyped enough terminal (Prod.fst <$> client.withQueryLog) =
      Prod.fst <$> SourceExecution.compileTyped enough terminal client.withQueryLog := by
    simp only [SourceExecution.compileTyped, OracleScript.compile, ByteDoubleHash.compile, simulateQ_map]
  rw [mapped, GeneratedPhysicalCompletion.map_observation] at erased
  exact congrArg (fun result => result.1.2) erased

/-- Every generated root reply is an actual receipt in the carried enriched
prephase, including the typed-log instrumentation. -/
theorem root_receipt (enough : 520 ≤ bound)
    (cells : Equiv.Perm KeyMaterial.Cell) (offsets : KeyMaterial.Cell → KeyMaterial.Offset)
    (terminal : Input bound → Terminal)
    (publicPre : Bytecode.CommitmentPool → OracleComp (SharedBaseQueries.RawSpec bound) Before)
    (contexts : Before → Context) (components : ∀ before, FullChallengeProgram.ComponentFits bound (contexts before))
    (pre : OracleComp (SharedBaseQueries.RawSpec bound) Before)
    (generated : pre = GeneratedSourcePrephase.generated (by omega : 60 ≤ bound) cells offsets terminal publicPre)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (position : Fin 113) :
    (⟨(GeneratedPool.root (by omega : 60 ≤ bound) cells offsets position).val,
      GeneratedPool.tags (by omega : 60 ≤ bound) cells offsets alpha position⟩ : Sigma (byteSpec bound)) ∈
      unlabel (by omega : 32 ≤ bound) (PrefixCounting.observation alpha beta flat
        (SourceExecution.compileTyped enough terminal
          (SourceSigningPrephase.enrich enough contexts components pre).withQueryLog) (empty _ _)).1.2 := by
  rw [logged_receipts, generated]
  unfold SourceExecution.compileTyped
  rw [GeneratedOfferedRoots.enriched_compile]
  exact RetainedTagDisjoint.generated_root (by omega) cells offsets
    (fun roots => OracleScript.compile terminal (SourceSigningPrephase.enrich enough contexts components
      (publicPre (GeneratedSetup.publicPool (GeneratedRecovered.terminalBytes terminal) roots))))
    alpha beta flat position

/-- Only the actual retained raw collision exclusion is consumed. -/
theorem visible_disjoint {Nonce : Type} [DecidableEq Nonce]
    (enough : 520 ≤ bound) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
    (terminal : Input bound → Terminal)
    (cells : Equiv.Perm KeyMaterial.Cell) (offsets : KeyMaterial.Cell → KeyMaterial.Offset)
    (publicPre : Bytecode.CommitmentPool → OracleComp (SharedBaseQueries.RawSpec bound) Before)
    (contexts : Before → Context) (components : ∀ before, FullChallengeProgram.ComponentFits bound (contexts before))
    (pre : OracleComp (SharedBaseQueries.RawSpec bound) Before)
    (generated : pre = GeneratedSourcePrephase.generated (by omega : 60 ≤ bound) cells offsets terminal publicPre)
    (context : Context) (values : Middle × Middle) (nonces : Nonce → SourceByteBounds.Nonce)
    (attempted : List Nonce) (selected : Nonce) (visited : selected ∈ attempted) (words : WordBlock)
    (postLog : QueryLog (splitSpec bound))
    (safe : ¬ ObservedCompletion.RawCollision (unlabel (by omega : 32 ≤ bound)
      ((PrefixCounting.observation alpha beta flat (SourceExecution.compileTyped enough terminal
        (SourceSigningPrephase.enrich enough contexts components pre).withQueryLog) (empty _ _)).1.2 ++
        SourceRetainedHistory.visibleScan enough pool first pub fits alpha outside context values nonces attempted (some selected) words ++ postLog))) :
    ∀ gate position, CanonicalBlocks.responseEquiv.symm (words gate) ≠ GeneratedPool.tags (by omega : 60 ≤ bound) cells offsets alpha position := by
  intro gate position same
  let target := CanonicalBlocks.input bound pool first pub fits
    (SourceComponentLocality.label bound enough pool first pub fits outside context values (nonces selected), gate)
  have root := root_receipt enough cells offsets terminal publicPre contexts components pre generated alpha beta flat position
  have inner := RetainedTagDisjoint.visible_inner enough pool first pub fits alpha outside context values nonces attempted selected visited words gate
  have rawInner : (⟨encoded (by omega : 32 ≤ bound) (alpha target), CanonicalBlocks.responseEquiv.symm (words gate)⟩ : Sigma (byteSpec bound)) ∈
      unlabel (by omega : 32 ≤ bound) (SourceRetainedHistory.visibleScan enough pool first pub fits alpha outside context values nonces attempted (some selected) words) := by
    apply List.mem_map.mpr
    refine ⟨⟨Sum.inr (alpha target), CanonicalBlocks.responseEquiv.symm (words gate)⟩, inner, ?_⟩
    apply congrArg (fun query => (⟨query, CanonicalBlocks.responseEquiv.symm (words gate)⟩ : Sigma (byteSpec bound)))
    exact (ByteDoubleHash.queryEquiv bound (by omega)).symm_apply_eq.mpr (queryEquiv_encoded bound (by omega) (alpha target)).symm
  simp only [unlabel, rename, List.map_append] at safe
  rw [same] at rawInner
  exact safe (ReleasedTagCollision.root_inner_collision (by omega) cells offsets _ position (alpha target) _
    (List.mem_append_left _ (List.mem_append_left _ root))
    (List.mem_append_left _ (List.mem_append_right _ rawInner)))


/-- The actual source-visible safety predicate supplies the complete
nine-by113 inequalities required by the public overlap-aware decoder. -/
theorem view_disjoint {count : Nat} {After : Type}
    (enough : 520 ≤ bound) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
    (terminal : Input bound → Terminal)
    (cells : Equiv.Perm KeyMaterial.Cell) (offsets : KeyMaterial.Cell → KeyMaterial.Offset)
    (publicPre : Bytecode.CommitmentPool → OracleComp (SharedBaseQueries.RawSpec bound) Before)
    (contexts : Before → Context) (components : ∀ before, FullChallengeProgram.ComponentFits bound (contexts before))
    (pre : OracleComp (SharedBaseQueries.RawSpec bound) Before)
    (generated : pre = GeneratedSourcePrephase.generated (by omega : 60 ≤ bound) cells offsets terminal publicPre)
    (nonces : Fin count → SourceByteBounds.Nonce)
    (post : SourceExecution.Prior bound Before → SourceExecution.Release count GeneralPayload.Payload →
      OracleComp (SharedBaseQueries.RawSpec bound) After)
    (oracle : UpstreamTable) (answers : AdaptiveBlocks.Answers Fields)
    (selected : Fin count) (payload : GeneralPayload.Payload) (words : WordBlock)
    (safe : SourcePhysicalSafety.SafeView enough pool first pub fits outside alpha contexts nonces
      (OfferedRestoredExecution.view enough pool first pub fits alpha beta outside terminal contexts components pre nonces post
        oracle answers selected payload words)) :
    ∀ gate position, CanonicalBlocks.responseEquiv.symm (words gate) ≠ GeneratedPool.tags (by omega : 60 ≤ bound) cells offsets alpha position := by
  unfold SourcePhysicalSafety.SafeView SourcePhysicalSafety.beforeRecord at safe
  rw [OfferedRestoredExecution.view_before, OfferedRestoredExecution.view_release] at safe
  have rawPre := SourceTypedHistory.observed enough terminal alpha beta
    (PrefixCounting.flat bound pool first pub fits outside answers)
    (SourceSigningPrephase.enrich enough contexts components pre) (empty _ _)
  change (OfferedRestoredExecution.before enough pool first pub fits alpha beta outside terminal contexts components pre answers).1.2 =
    SourceTypedHistory.typedRawLog (by omega : 32 ≤ bound)
      (OfferedRestoredExecution.before enough pool first pub fits alpha beta outside terminal contexts components pre answers).1.1.2 at rawPre
  dsimp only at safe
  rw [← rawPre] at safe
  simp only [SourcePhysicalSafety.positions, SourcePhysicalSafety.chosen,
    SourcePhysicalSafety.releasedWords, Option.map_some] at safe
  have visited : selected ∈ (List.ofFn (id : Fin count → Fin count)).take (selected.val + 1) := by
    apply List.mem_of_getElem? (i := selected.val)
    simp only [List.getElem?_take, Nat.lt_add_one, ↓reduceIte, List.getElem?_ofFn,
      selected.isLt, ↓reduceDIte, Fin.eta, id_eq]
  exact visible_disjoint enough pool first pub fits alpha beta _ outside terminal cells offsets publicPre contexts components pre generated
    _ _ nonces _ selected visited words _ safe.1

end PQSBImprove.Security.OfferedTagSafety
