/- Convert the actual restored public witness output into an original-source
base event. Both the output and its reconstructed source come from the same
good execution. Honest provenance is transported only at honest roots outside
the 32-byte patch domain. Arbitrary forged 32-byte openings remain permitted,
with the concrete programmed-word/honest-tag exception kept explicit. -/
import PQSBImprove.Security.RecoveredPatchSource
import PQSBImprove.Security.IdleAcceptedWitness

noncomputable section
namespace PQSBImprove.Security.RecoveredWitnessBase
open OracleComp OracleSpec Selection Segwit Transaction Sighash
open TypedHashChain ByteOracleDomains ByteDoubleHash Generator SigningWordFibers
open LazyDoubleHash DeferredPrivateTables RoutingSafety Introspection.Malleable
open WitnessBaseReduction

variable {bound : Nat} {Result : Type}

/-- Replay preserves the complete public typed return under the source
reconstructed from this same actual restored execution. -/
theorem restored_eval (enough : 520 ≤ bound)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (terminal : Input bound → Terminal) (client : OracleComp (SharedBaseQueries.RawSpec bound) Result)
    (cache : Cache (Outside32 bound) Middle) (invariant : cache.Invariant)
    (first : RestoredPostCache.FirstCompatible alpha cache)
    (good : (PrefixCounting.observation alpha beta flat (SourceExecution.compileTyped enough terminal client)
      (RestoredPostCache.restore alpha beta flat (capture cache))).2.failed = false) :
    let actual := PrefixCounting.observation alpha beta flat (SourceExecution.compileTyped enough terminal client)
      (RestoredPostCache.restore alpha beta flat (capture cache))
    evalWithAnswerFn (QueryImpl.ofFn (liftFull (CompletionExecution.byteSource (by omega) actual.2, terminal))) client =
      actual.1.1 := by
  have replay := RestoredPostCache.restored_byte_replay (by omega : 32 ≤ bound) alpha beta flat
    (OracleScript.compile terminal client) cache invariant first good
  have result := congrArg Prod.fst replay
  rw [OracleScript.compile_eval] at result
  exact result

/-- The actual post program followed by the charged public decoder. -/
def patchedDecoder (enough : 520 ≤ bound) (patch : PublicWitnessPrograms.Patch)
    (client : Program bound) : PublicOfferedWitness.PairProgram bound := do
  let output ← PublicWitnessPrograms.execute (by omega) patch client
  PatchedWitnessDecoder.program enough patch output

theorem patchedDecoder_eval (enough : 520 ≤ bound) (patch : PublicWitnessPrograms.Patch)
    (tables : FullTables bound) (client : Program bound) :
    evalWithAnswerFn (QueryImpl.ofFn (liftFull tables)) (patchedDecoder enough patch client) =
      PatchedWitnessDecoder.decode enough patch tables
        (evalWithAnswerFn (QueryImpl.ofFn (liftFull (PatchedWitnessDecoder.modified (by omega) patch tables))) client) := by
  rw [patchedDecoder, evalWithAnswerFn_bind, PublicWitnessPrograms.execute_eval,
    ← PatchedWitnessDecoder.lift_modified, PatchedWitnessDecoder.program_eval]

theorem patchedDecoder_bound (enough : 520 ≤ bound) (patch : PublicWitnessPrograms.Patch)
    (client : Program bound) (queries : Nat) (bounded : IsTotalQueryBound client queries) :
    IsTotalQueryBound (patchedDecoder enough patch client) (queries + 19) :=
  isTotalQueryBound_bind (PublicWitnessPrograms.execute_bound (by omega) patch client queries bounded)
    (PatchedWitnessDecoder.program_bound enough patch)

/-- Proof instrumentation may retain receipts from an arbitrary suffix,
while the public witness remains the projection of the original return. -/
def observed {Aux : Type} (client : OracleComp (SharedBaseQueries.RawSpec bound) Result)
    (project : Result → WitnessBaseReduction.Output)
    (suffix : Result → OracleComp (SharedBaseQueries.RawSpec bound) Aux) : Program bound := do
  let result ← client
  let _ ← suffix result
  pure (project result)

theorem observed_eval {Aux : Type} (client : OracleComp (SharedBaseQueries.RawSpec bound) Result)
    (project : Result → WitnessBaseReduction.Output)
    (suffix : Result → OracleComp (SharedBaseQueries.RawSpec bound) Aux)
    (oracle : FullInput bound → Item) :
    evalWithAnswerFn (QueryImpl.ofFn oracle) (observed client project suffix) =
      evalWithAnswerFn (QueryImpl.ofFn oracle) (project <$> client) := by
  simp only [observed, evalWithAnswerFn_bind, evalWithAnswerFn_pure, evalWithAnswerFn_map]

/-- Static original-oracle execution erases only the discarded suffix.
It does not assert equality of lazy caches or erase any retained output. -/
theorem observed_wins_iff {Aux : Type} (enough : 520 ≤ bound) (patch : PublicWitnessPrograms.Patch)
    (tables : FullTables bound) (secrets : ProbComp (Fin 113 → Item)) (key : ByteChainSecurity.Key)
    (client : OracleComp (SharedBaseQueries.RawSpec bound) Result) (project : Result → WitnessBaseReduction.Output)
    (suffix : Result → OracleComp (SharedBaseQueries.RawSpec bound) Aux) (prior : Transcript) :
    WinsFrom (fullScheme bound enough (PatchedWitnessDecoder.base secrets)) (liftFull tables) key
      (PublicOfferedWitness.finish (patchedDecoder enough patch (observed client project suffix))) prior ↔
    WinsFrom (fullScheme bound enough (PatchedWitnessDecoder.base secrets)) (liftFull tables) key
      (PublicOfferedWitness.finish (patchedDecoder enough patch (project <$> client))) prior := by
  rw [PublicOfferedWitness.finish_wins, PublicOfferedWitness.finish_wins,
    patchedDecoder_eval, patchedDecoder_eval, observed_eval]

/-- The same exact erasure holds for the no-release decoder. -/
theorem observed_idle_wins_iff {Aux : Type} (enough : 520 ≤ bound)
    (tables : FullTables bound) (secrets : ProbComp (Fin 113 → Item)) (key : ByteChainSecurity.Key)
    (client : OracleComp (SharedBaseQueries.RawSpec bound) Result) (project : Result → WitnessBaseReduction.Output)
    (suffix : Result → OracleComp (SharedBaseQueries.RawSpec bound) Aux) (prior : Transcript) :
    WinsFrom (fullScheme bound enough (PatchedWitnessDecoder.base secrets)) (liftFull tables) key
      (PublicOfferedWitness.finish (PublicOfferedWitness.idle (observed client project suffix))) prior ↔
    WinsFrom (fullScheme bound enough (PatchedWitnessDecoder.base secrets)) (liftFull tables) key
      (PublicOfferedWitness.finish (PublicOfferedWitness.idle (project <$> client))) prior := by
  rw [PublicOfferedWitness.finish_wins, PublicOfferedWitness.finish_wins,
    PublicOfferedWitness.idle_eval enough, PublicOfferedWitness.idle_eval enough, observed_eval]

/-- Only honest root lengths are constrained, never forged openings. -/
theorem honest_original (enough : 520 ≤ bound) (patch : PublicWitnessPrograms.Patch)
    (tables : FullTables bound) (roots : Fin 113 → Item)
    (outside : ∀ index, (bytes (roots index)).length ≠ 32) (prior : Transcript)
    (honest : DerivableIndices.HonestRequests
      (liftTable (PatchedWitnessDecoder.typed (PatchedWitnessDecoder.modified (by omega) patch tables))) roots prior) :
    DerivableIndices.HonestRequests (liftTable (PatchedWitnessDecoder.typed tables)) roots prior := by
  intro slot entry value recorded
  exact (honest slot entry value recorded).trans
    (PatchedWitnessDecoder.honest_values enough patch tables roots outside entry.1 entry.2)

/-- The source/evaluation helper is specialized below with both facts
proved from the same actual execution. -/
theorem decoded_wins_or_equalTag (enough : 520 ≤ bound) (patch : PublicWitnessPrograms.Patch)
    (tables restored : FullTables bound) (same : PatchedWitnessDecoder.modified (by omega) patch tables = restored)
    (client : Program bound) (output : WitnessBaseReduction.Output)
    (returned : evalWithAnswerFn (QueryImpl.ofFn (liftFull restored)) client = output)
    (secrets : ProbComp (Fin 113 → Item)) (key : ByteChainSecurity.Key)
    (publicKey : key.2 = fun index => embedTerminal (output.pool index))
    (unique : Function.Injective output.pool) (context : Context) (first : Nat) (pub : Bytes)
    (bounded : WitnessPayloadDecoder.Bounded output.witness) (trace : WitnessTrace)
    (valid : trace.Valid ((OraclePrimitives.algorithms restored).environment context)
      output.pool first pub output.witness)
    (outside : ∀ index, (bytes (key.1 index)).length ≠ 32) (prior : Transcript)
    (honest : DerivableIndices.HonestRequests (liftTable (PatchedWitnessDecoder.typed restored)) key.1 prior)
    (notDerived : ¬ (WitnessPayloadDecoder.decode (OraclePrimitives.algorithms restored)
      output.pool output.witness).Derivable (OraclePrimitives.algorithms restored) prior) :
    WinsFrom (fullScheme bound enough (PatchedWitnessDecoder.base secrets)) (liftFull tables) key
      (PublicOfferedWitness.finish (patchedDecoder enough patch client)) prior ∨
      PatchedWitnessDecoder.EqualTag enough patch tables output key.1 := by
  have matched := (WitnessPayloadDecoder.decoded_spec (OraclePrimitives.algorithms restored)
    output.pool unique context first pub output.witness bounded trace valid).1
  have honestOld := honest_original enough patch tables key.1 outside prior (by rw [same]; exact honest)
  have accepted := PatchedWitnessDecoder.accepted_or_equalTag enough patch tables output unique context first pub
    bounded trace (by rw [same]; exact valid) secrets key.1 outside prior honestOld
    (by rw [same]; exact ⟨_, matched, notDerived⟩)
  rcases accepted with winning | exception
  · left
    rw [PublicOfferedWitness.finish_wins, patchedDecoder_eval, same, returned,
      PublicOfferedWitness.full_verify, PublicOfferedWitness.full_mall]
    change (PatchedWitnessDecoder.base secrets).verify (liftTable (PatchedWitnessDecoder.typed tables)) key.2 _ _ = true ∧
      _ ∉ (PatchedWitnessDecoder.base secrets).mall (liftTable (PatchedWitnessDecoder.typed tables)) key.2 prior
    rw [publicKey]
    exact winning
  · exact Or.inr exception

/-- Both sources and the returned witness below are actual execution
projections. Source equality and evaluation are derived, not supplied. -/
theorem patched_wins_or_equalTag (enough : 520 ≤ bound)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (terminal : Input bound → Terminal) (selected : Fin 9 → Outside32 bound) (words : WordBlock)
    (injective : Function.Injective selected) (client : Program bound)
    (cache : Cache (Outside32 bound) Middle) (consistent : Consistent alpha beta flat cache)
    (invariant : cache.Invariant)
    (firsts : ∀ index, cache.first (selected index) = some (alpha (selected index)))
    (seconds : ∀ index, (cache.second (alpha (selected index))).isSome = true)
    (good : (PrefixCounting.observation alpha beta (LocalPatchCache.flatPatch selected (PublicPatchRouting.values words) flat)
      (SourceExecution.compileTyped enough terminal client)
      (RestoredPostCache.restore alpha beta (LocalPatchCache.flatPatch selected (PublicPatchRouting.values words) flat)
        (capture cache))).2.failed = false)
    (secrets : ProbComp (Fin 113 → Item)) (key : ByteChainSecurity.Key) (context : Context)
    (first : Nat) (pub : Bytes) (prior : Transcript) (trace : WitnessTrace) :
    let old := (simulateQ (answer alpha beta flat) (SourceExecution.compileTyped enough terminal
      (PublicWitnessPrograms.execute (by omega) (PublicPatchRouting.patch alpha selected words) client))).run cache
    let actual := PrefixCounting.observation alpha beta (LocalPatchCache.flatPatch selected (PublicPatchRouting.values words) flat)
      (SourceExecution.compileTyped enough terminal client)
      (RestoredPostCache.restore alpha beta (LocalPatchCache.flatPatch selected (PublicPatchRouting.values words) flat) (capture cache))
    let oldTables : FullTables bound := (CompletionExecution.byteSource (by omega) old.2, terminal)
    let tables : FullTables bound := (CompletionExecution.byteSource (by omega) actual.2, terminal)
    let output := actual.1.1
    key.2 = (fun index => embedTerminal (output.pool index)) →
    Function.Injective output.pool → WitnessPayloadDecoder.Bounded output.witness →
    trace.Valid ((OraclePrimitives.algorithms tables).environment context) output.pool first pub output.witness →
    (∀ index, (bytes (key.1 index)).length ≠ 32) →
    DerivableIndices.HonestRequests (liftTable (PatchedWitnessDecoder.typed tables)) key.1 prior →
    (¬ (WitnessPayloadDecoder.decode (OraclePrimitives.algorithms tables) output.pool output.witness).Derivable
      (OraclePrimitives.algorithms tables) prior) →
    WinsFrom (fullScheme bound enough (PatchedWitnessDecoder.base secrets)) (liftFull oldTables) key
      (PublicOfferedWitness.finish (patchedDecoder enough (PublicPatchRouting.patch alpha selected words) client)) prior ∨
      PatchedWitnessDecoder.EqualTag enough (PublicPatchRouting.patch alpha selected words) oldTables output key.1 := by
  dsimp only
  intro publicKey unique bounded valid outside honest notDerived
  exact decoded_wins_or_equalTag enough (PublicPatchRouting.patch alpha selected words) _ _
    (RecoveredPatchSource.final_byte_sources enough alpha beta flat terminal selected words injective client
      cache consistent invariant firsts seconds good) client _
    (restored_eval enough alpha beta _ terminal client cache invariant consistent.first good)
    secrets key publicKey unique context first pub bounded trace valid outside prior honest notDerived

/-- The idle branch uses its actual output and empty transcript. -/
theorem idle_wins (enough : 520 ≤ bound)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (terminal : Input bound → Terminal) (client : Program bound)
    (cache : Cache (Outside32 bound) Middle) (invariant : cache.Invariant) (firsts : RestoredPostCache.FirstCompatible alpha cache)
    (good : (PrefixCounting.observation alpha beta flat (SourceExecution.compileTyped enough terminal client)
      (RestoredPostCache.restore alpha beta flat (capture cache))).2.failed = false)
    (secrets : ProbComp (Fin 113 → Item)) (key : ByteChainSecurity.Key) (context : Context)
    (first : Nat) (pub : Bytes) (trace : WitnessTrace) :
    let actual := PrefixCounting.observation alpha beta flat (SourceExecution.compileTyped enough terminal client)
      (RestoredPostCache.restore alpha beta flat (capture cache))
    let tables : FullTables bound := (CompletionExecution.byteSource (by omega) actual.2, terminal)
    let output := actual.1.1
    key.2 = (fun index => embedTerminal (output.pool index)) →
    Function.Injective output.pool → WitnessPayloadDecoder.Bounded output.witness →
    trace.Valid ((OraclePrimitives.algorithms tables).environment context) output.pool first pub output.witness →
    wins (fullScheme bound enough (PatchedWitnessDecoder.base secrets)) (liftFull tables) key
      (PublicOfferedWitness.finish (PublicOfferedWitness.idle client)) := by
  dsimp only
  intro publicKey unique bounded valid
  exact IdleAcceptedWitness.accepted enough secrets _ key client _
    (restored_eval enough alpha beta flat terminal client cache invariant firsts good)
    publicKey unique context first pub bounded trace valid

end PQSBImprove.Security.RecoveredWitnessBase
