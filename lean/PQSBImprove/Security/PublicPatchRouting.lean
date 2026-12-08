/- Exact byte-level routing of the public nine-address SHA patch into the
split-cache model. The selected byte addresses are the actual first SHA
answers; no length restriction is imposed on forged root values. RIPEMD
queries remain original, and every inner SHA overlap is intercepted by the
same ordered public choice. The final cache comparison is restricted to
the actual restored-good branch. -/
import PQSBImprove.Security.PublicWitnessPrograms
import PQSBImprove.Security.LocalPatchCache
import PQSBImprove.Security.SourceExecution

noncomputable section
namespace PQSBImprove.Security.PublicPatchRouting
open OracleComp OracleSpec Selection Segwit Sighash CanonicalFields
open TypedHashChain ByteOracleDomains ByteDoubleHash LazyDoubleHash Generator SigningWordFibers
open RoutingSafety DeferredPrivateTables
noncomputable local instance : DecidableEq Fields := Classical.decEq _

variable {bound : Nat} {Result : Type}

/-- Encoding an actual 32-byte reply preserves equality exactly. -/
theorem encoded_injective (enough : 32 ≤ bound) : Function.Injective (encoded enough) := by
  intro left right same
  have decoded := congrArg (ByteDoubleHash.queryEquiv bound enough) same
  simpa only [queryEquiv_encoded, Sum.inr.injEq] using decoded

theorem choose_inner (enough : 32 ≤ bound) (patch : PublicWitnessPrograms.Patch) (middle : Middle) :
    PublicWitnessPrograms.choose enough patch (.inl (encoded enough middle)) =
      LocalPatchCache.choose patch.addresses middle := by
  unfold PublicWitnessPrograms.choose LocalPatchCache.choose
  congr 1
  funext index
  simp only [Sum.inl.injEq, (encoded_injective enough).eq_iff]

theorem choose_outer (enough : 32 ≤ bound) (patch : PublicWitnessPrograms.Patch) (outer : Outside32 bound) :
    PublicWitnessPrograms.choose enough patch (.inl outer.val) = none := by
  apply (PublicWitnessPrograms.choose_none enough patch _).mpr
  intro index same
  have length := congrArg (fun input : Input bound => (bytes input).length) (Sum.inl.inj same)
  exact outer.property (by simpa only [bytes_encoded, List.length_ofFn] using length)

theorem choose_terminal (enough : 32 ≤ bound) (patch : PublicWitnessPrograms.Patch)
    (depth : Fin 1) (input : Input bound) :
    PublicWitnessPrograms.choose enough patch (.inr (depth, input)) = none :=
  (PublicWitnessPrograms.choose_none enough patch _).mpr (fun _ impossible => by cases impossible)

/-- The public raw addresses and the split-cache interception use the same
finite ordered choice, even when addresses repeat. -/
def patch (alpha : Outside32 bound → Middle) (selected : Fin 9 → Outside32 bound) (words : WordBlock) :
    PublicWitnessPrograms.Patch := ⟨alpha ∘ selected, words⟩

def values (words : WordBlock) : Fin 9 → Middle := fun index => CanonicalBlocks.responseEquiv.symm (words index)

theorem handler_compile (enough : 520 ≤ bound) (terminal : Input bound → Terminal)
    (alpha : Outside32 bound → Middle) (selected : Fin 9 → Outside32 bound) (words : WordBlock)
    (query : FullInput bound) :
    SourceExecution.compileTyped enough terminal (PublicWitnessPrograms.handler (by omega) (patch alpha selected words) query) =
      simulateQ (LocalPatchCache.patch alpha selected (values words))
        (SourceExecution.compileTyped enough terminal (liftM ((SharedBaseQueries.RawSpec bound).query query))) := by
  cases query with
  | inl input =>
    obtain ⟨split, rfl⟩ := (ByteDoubleHash.queryEquiv bound (by omega)).symm.surjective input
    cases split with
    | inl outer =>
      change SourceExecution.compileTyped enough terminal
        (PublicWitnessPrograms.handler (by omega) (patch alpha selected words) (.inl outer.val)) = _
      simp only [PublicWitnessPrograms.handler, choose_outer, SourceExecution.compileTyped,
        OracleScript.compile, ByteDoubleHash.compile, simulateQ_spec_query, OracleScript.route,
        simulateQ_map, ByteDoubleHash.route, LocalPatchCache.patch]
      have located := ByteDoubleHash.queryEquiv_outside bound (by omega) outer
      have left := congrArg (fun query => (embedMiddle <$> liftM ((splitSpec bound).query query) : OracleComp (splitSpec bound) Item)) located
      have right := congrArg (fun query => embedMiddle <$> LocalPatchCache.patch alpha selected (values words) query) located
      exact left.trans right.symm
    | inr middle =>
      change SourceExecution.compileTyped enough terminal
        (PublicWitnessPrograms.handler (by omega) (patch alpha selected words) (.inl (encoded (by omega) middle))) = _
      cases chosen : LocalPatchCache.choose (alpha ∘ selected) middle with
      | none =>
        simp only [PublicWitnessPrograms.handler, choose_inner, patch, chosen,
          SourceExecution.compileTyped, OracleScript.compile, ByteDoubleHash.compile,
          simulateQ_spec_query, OracleScript.route, simulateQ_map, ByteDoubleHash.route,
          LocalPatchCache.patch]
        simp [ByteDoubleHash.queryEquiv, decode32_encoded, chosen]
      | some index =>
        simp only [PublicWitnessPrograms.handler, choose_inner, patch, chosen,
          SourceExecution.compileTyped, OracleScript.compile, ByteDoubleHash.compile,
          simulateQ_spec_query, OracleScript.route, simulateQ_map, ByteDoubleHash.route,
          LocalPatchCache.patch, simulateQ_pure, PublicWitnessPrograms.reply, values]
        simp [ByteDoubleHash.queryEquiv, decode32_encoded, chosen]
  | inr pair =>
    rcases pair with ⟨depth, input⟩
    simp only [PublicWitnessPrograms.handler, choose_terminal, SourceExecution.compileTyped,
      OracleScript.compile, ByteDoubleHash.compile, simulateQ_spec_query, OracleScript.route, simulateQ_pure]

/-- Compile before or after the concrete public patch: the adaptive program
is identical, including every answer-selected continuation. -/
theorem execute_compile (enough : 520 ≤ bound) (terminal : Input bound → Terminal)
    (alpha : Outside32 bound → Middle) (selected : Fin 9 → Outside32 bound) (words : WordBlock)
    (client : OracleComp (SharedBaseQueries.RawSpec bound) Result) :
    SourceExecution.compileTyped enough terminal (PublicWitnessPrograms.execute (by omega) (patch alpha selected words) client) =
      simulateQ (LocalPatchCache.patch alpha selected (values words)) (SourceExecution.compileTyped enough terminal client) := by
  induction client using OracleComp.inductionOn with
  | pure value => rfl
  | query_bind query next ih =>
    simp only [PublicWitnessPrograms.execute] at ih ⊢
    simp only [simulateQ_bind, simulateQ_spec_query,
      SourceExecution.compileTyped_bind, handler_compile]
    simp only [SourceExecution.compileTyped, OracleScript.compile, ByteDoubleHash.compile] at ih ⊢
    simp only [simulateQ_spec_query]
    congr 1
    funext value
    exact ih value

/-- Forget only the auxiliary split log, retaining the complete explicit
client result and actual resulting cache. -/
theorem patched_forget (alpha : Outside32 bound → Middle) (beta : Middle → Middle)
    (flat : Outside32 bound → Middle) (selected : Fin 9 → Outside32 bound) (words : WordBlock)
    (client : OracleComp (splitSpec bound) Result) (cache : Cache (Outside32 bound) Middle) :
    (simulateQ (answer alpha beta flat) (simulateQ (LocalPatchCache.patch alpha selected (values words)) client)).run cache =
      let actual := (simulateQ (answer alpha beta flat)
        (simulateQ (LocalPatchCache.patch alpha selected (values words)) client.withQueryLog)).run cache
      (actual.1.1, actual.2) := by
  have equal := congrArg (fun program => (simulateQ (answer alpha beta flat)
      (simulateQ (LocalPatchCache.patch alpha selected (values words)) program)).run cache)
    (FlatQueryLog.forget_log client)
  simp only [simulateQ_map, StateT.run_map] at equal
  exact equal.symm

/-- The actual public patched program and the restored program return the
same full value and presence/ownership state on the restored-good branch.
The client may itself return its complete raw log, which remains unchanged. -/
theorem restored_result (enough : 520 ≤ bound) (terminal : Input bound → Terminal)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (selected : Fin 9 → Outside32 bound) (words : WordBlock) (injective : Function.Injective selected)
    (client : OracleComp (SharedBaseQueries.RawSpec bound) Result) (cache : Cache (Outside32 bound) Middle)
    (valid : Consistent alpha beta flat cache) (invariant : cache.Invariant)
    (firsts : ∀ index, cache.first (selected index) = some (alpha (selected index)))
    (seconds : ∀ index, (cache.second (alpha (selected index))).isSome = true)
    (good : (PrefixCounting.observation alpha beta (LocalPatchCache.flatPatch selected (values words) flat)
      (SourceExecution.compileTyped enough terminal client)
      (RestoredPostCache.restore alpha beta (LocalPatchCache.flatPatch selected (values words) flat) (capture cache))).2.failed = false) :
    let actual := (simulateQ (answer alpha beta flat)
      (SourceExecution.compileTyped enough terminal
        (PublicWitnessPrograms.execute (by omega) (patch alpha selected words) client))).run cache
    let restored := (simulateQ (answer alpha beta (LocalPatchCache.flatPatch selected (values words) flat))
      (SourceExecution.compileTyped enough terminal client)).run
      (RestoredPostCache.restore alpha beta (LocalPatchCache.flatPatch selected (values words) flat) (capture cache))
    (actual.1, capture actual.2) = (restored.1, capture restored.2) := by
  have equality := LocalPatchCache.restored_observations alpha beta flat selected (values words) injective
    (SourceExecution.compileTyped enough terminal client) cache valid invariant firsts seconds good
  have projected := congrArg (fun result => (result.1.1, result.2)) equality
  dsimp only at projected ⊢
  rw [execute_compile,
    patched_forget alpha beta flat selected words (SourceExecution.compileTyped enough terminal client) cache,
    SourceExecution.forget_observation alpha beta (LocalPatchCache.flatPatch selected (values words) flat)
      (SourceExecution.compileTyped enough terminal client)
      (RestoredPostCache.restore alpha beta (LocalPatchCache.flatPatch selected (values words) flat) (capture cache))]
  exact projected

/-- The finite selected-outer update is the actual single nine-word block
update, with every outside byte cell retained. -/
theorem flatPatch_block (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
    (answers : AdaptiveBlocks.Answers Fields) (fields : Fields) (words : WordBlock) :
    LocalPatchCache.flatPatch (fun index => CanonicalBlocks.input bound pool first pub fits (fields, index))
      (values words) (PrefixCounting.flat bound pool first pub fits outside answers) =
      PrefixCounting.flat bound pool first pub fits outside (Function.update answers fields words) := by
  classical
  apply LocalPatchCache.flatPatch_eq
  · intro index
    simp only [PrefixCounting.flat_at, Function.update_self, values]
  · intro outer different
    exact PrefixCounting.flat_update_outside bound pool first pub fits outside answers fields words outer different

/-- The good-branch relation for the literal canonical block update.
Instantiation with client.withQueryLog retains the original full typed raw
post transcript, including RIPEMD reads and overlapping forged openings. -/
theorem restored_block (enough : 520 ≤ bound) (terminal : Input bound → Terminal)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
    (answers : AdaptiveBlocks.Answers Fields) (fields : Fields) (words : WordBlock)
    (client : OracleComp (SharedBaseQueries.RawSpec bound) Result) (cache : Cache (Outside32 bound) Middle)
    (valid : Consistent alpha beta (PrefixCounting.flat bound pool first pub fits outside answers) cache)
    (invariant : cache.Invariant)
    (firsts : ∀ index, cache.first (CanonicalBlocks.input bound pool first pub fits (fields, index)) =
      some (alpha (CanonicalBlocks.input bound pool first pub fits (fields, index))))
    (seconds : ∀ index, (cache.second (alpha (CanonicalBlocks.input bound pool first pub fits (fields, index)))).isSome = true)
    (good : (PrefixCounting.observation alpha beta
      (PrefixCounting.flat bound pool first pub fits outside (Function.update answers fields words))
      (SourceExecution.compileTyped enough terminal client)
      (RestoredPostCache.restore alpha beta
        (PrefixCounting.flat bound pool first pub fits outside (Function.update answers fields words)) (capture cache))).2.failed = false) :
    let actual := (simulateQ (answer alpha beta (PrefixCounting.flat bound pool first pub fits outside answers))
      (SourceExecution.compileTyped enough terminal
        (PublicWitnessPrograms.execute (by omega)
          (patch alpha (fun index => CanonicalBlocks.input bound pool first pub fits (fields, index)) words) client))).run cache
    let restored := (simulateQ (answer alpha beta
      (PrefixCounting.flat bound pool first pub fits outside (Function.update answers fields words)))
      (SourceExecution.compileTyped enough terminal client)).run
      (RestoredPostCache.restore alpha beta
        (PrefixCounting.flat bound pool first pub fits outside (Function.update answers fields words)) (capture cache))
    (actual.1, capture actual.2) = (restored.1, capture restored.2) := by
  have selectedInjective : Function.Injective (fun index : Fin 9 =>
      CanonicalBlocks.input bound pool first pub fits (fields, index)) := by
    intro left right same
    exact (Prod.mk.inj ((CanonicalBlocks.input_injective bound pool first pub fits) same)).2
  have result := restored_result enough terminal alpha beta
    (PrefixCounting.flat bound pool first pub fits outside answers)
    (fun index => CanonicalBlocks.input bound pool first pub fits (fields, index)) words selectedInjective
    client cache valid invariant firsts seconds
    (by simpa only [flatPatch_block] using good)
  simpa only [flatPatch_block] using result

end PQSBImprove.Security.PublicPatchRouting
