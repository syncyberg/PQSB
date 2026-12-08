/- Exact completion placement for the generated physical source program.
Its actual root-reply list and dependent raw verifier result are retained,
and setup is absorbed only after the literal loader has produced its replies.
No good-cache condition or acceptance-to-security premise is needed. -/
import PQSBImprove.Security.SourcePostCompletion

namespace PQSBImprove.Security.GeneratedPhysicalCompletion
open OracleComp OracleSpec Selection Segwit Transaction Sighash CanonicalFields
open TypedHashChain ByteDoubleHash LazyDoubleHash DeferredPrivateTables

section Observation
variable {Outer Middle A B : Type} [DecidableEq Outer] [DecidableEq Middle]

theorem map_observation (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (client : OracleComp (spec Outer Middle) A) (mapResult : A → B) (cache : Cache Outer Middle) :
    PrefixCounting.observation alpha beta flat (mapResult <$> client) cache =
      let result := PrefixCounting.observation alpha beta flat client cache
      ((mapResult result.1.1, result.1.2), result.2) := by
  rw [map_eq_bind_pure_comp, SourceExecution.observation_bind]
  simp only [Function.comp_def, PrefixCounting.observation_pure, List.append_nil]

theorem bind_observation (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (client : OracleComp (spec Outer Middle) A) (left right : A → OracleComp (spec Outer Middle) B)
    (cache : Cache Outer Middle)
    (same : left (PrefixCounting.observation alpha beta flat client cache).1.1 =
      right (PrefixCounting.observation alpha beta flat client cache).1.1) :
    PrefixCounting.observation alpha beta flat (client >>= left) cache =
      PrefixCounting.observation alpha beta flat (client >>= right) cache := by
  rw [SourceExecution.observation_bind, SourceExecution.observation_bind]
  dsimp only
  rw [same]
end Observation

variable {bound count : Nat} {Before After : Type}
    (large : 4000000 ≤ bound) (level : SourceSimulation.Level) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (fits : ∀ pool, blockBound pool (55 + level.val) pub ≤ bound)
    (contexts : Before → Context)
    (components : ∀ before, FullChallengeProgram.ComponentFits bound (contexts before))
    (publicPre : Bytecode.CommitmentPool → OracleComp (SharedBaseQueries.RawSpec bound) Before)
    (nonces : Fin count → SourceByteBounds.Nonce)
    (publicPost : Bytecode.CommitmentPool → SourceExecution.Prior bound Before →
      SourceExecution.Release count GeneralPayload.Payload → OracleComp (SharedBaseQueries.RawSpec bound) After)
    (coins : UtxoSet) (raw : After → Bytes) (index : After → Nat)

def checkedPost (terminal : Input bound → Terminal) (pool : Bytecode.CommitmentPool)
    (prior : SourceExecution.Prior bound Before) (released : SourceExecution.Release count GeneralPayload.Payload) :=
  SourcePostCompletion.checked large terminal pool (55 + level.val) pub pubFits coins raw index
    (publicPost pool prior released)

def pack (roots : List Middle)
    (result : SourceExecution.Prior bound Before × SourceExecution.Release count GeneralPayload.Payload ×
      SourcePostCompletion.Checked bound After raw index coins) :
    RawAcceptedPrefix.Result bound
      (fun value : List Middle × GeneratedPhysicalAcceptance.Value bound count Before After =>
        ⟨raw value.2.2.2, index value.2.2.2⟩) coins :=
  ⟨(roots, result.1, result.2.1, result.2.2.1), result.2.2.2⟩

def completed (alpha : Outside32 bound → Middle) (terminal : Input bound → Terminal) (setup : GuardedSigning.Setup) :=
  RawAcceptedPrefix.complete large terminal
    (GeneratedSourceExecution.pool (by omega) alpha terminal setup.cells setup.noise)
    (55 + level.val) pub pubFits coins
    (fun value : List Middle × GeneratedPhysicalAcceptance.Value bound count Before After =>
      ⟨raw value.2.2.2, index value.2.2.2⟩)
    (GeneratedPhysicalTables.tree large level pub fits contexts components publicPre nonces publicPost setup terminal)

attribute [local irreducible] RawCheckedMetadata.complete

theorem completed_observation (alpha : Outside32 bound → Middle) (beta : Middle → Middle)
    (flat : Outside32 bound → Middle) (terminal : Input bound → Terminal) (setup : GuardedSigning.Setup)
    (cache : Cache (Outside32 bound) Middle) (consistent : Consistent alpha beta flat cache) :
    PrefixCounting.observation alpha beta flat
      (compile bound (by omega) (completed large level pub pubFits fits contexts components publicPre nonces publicPost
        coins raw index alpha terminal setup)) cache =
      PrefixCounting.observation alpha beta flat
        (SourceExecution.compileTyped (by omega) terminal
          (pack coins raw index (List.ofFn (GeneratedPool.tags (by omega) setup.cells setup.noise alpha)) <$>
            GeneratedPhysicalProgram.program (by omega) level pub fits contexts components publicPre nonces
              (checkedPost large level pub pubFits publicPost coins raw index terminal) terminal setup)) cache := by
  simp only [completed, BytePrivateCompletion.complete_suffix, GeneratedPhysicalTables.tree,
    GeneratedRecovered.client, bind_assoc, bind_map_left, GeneratedPhysicalProgram.program,
    SourceExecution.compileTyped, OracleScript.compile, ByteDoubleHash.compile, simulateQ_map,
    simulateQ_bind, map_bind]
  rw [show simulateQ (OracleScript.route terminal)
    (GeneratedSourcePrephase.load (GeneratedSourcePrephase.rootInputs (by omega) setup.cells setup.noise)) = _
    from GeneratedSourcePrephase.compile_load terminal _]
  apply bind_observation
  have returned := GeneratedPhysicalExecution.loader_values (by omega : 520 ≤ bound) alpha beta flat terminal setup cache consistent
  rw [GeneratedPhysicalExecution.loader_compile] at returned
  have compiled := GeneratedPool.compile_rawScan (by omega : 32 ≤ bound)
    (List.ofFn (GeneratedPool.root (by omega : 60 ≤ bound) setup.cells setup.noise))
  simp only [List.map_ofFn, Function.comp_def] at compiled
  change _ = _ at compiled
  rw [show simulateQ (ByteDoubleHash.route bound (by omega))
    (GeneratedPool.rawScan (List.ofFn fun i => (GeneratedPool.root (by omega) setup.cells setup.noise i).val)) = _ from compiled]
  rw [returned]
  simp only [GeneratedPhysicalProgram.continuation, GeneratedSetup.publicPool_ofFn]
  simp only [SourceExecution.client, checkedPost, SourcePostCompletion.checked,
    simulateQ_bind, simulateQ_pure, bind_assoc, pure_bind, map_bind, map_pure]
  apply bind_congr
  intro prior
  apply bind_congr
  intro released
  apply bind_congr
  intro value
  rw [show simulateQ (OracleScript.route terminal) (SourcePostCompletion.rawLift _) = _
    from SourcePostCompletion.compile_lift terminal _]
  simp only [BytePrivateCompletion.post, pack, map_eq_bind_pure_comp, Function.comp_def,
    simulateQ_bind, simulateQ_pure]
  rfl

theorem typed_map {A B : Type} (enough : 520 ≤ bound) (terminal : Input bound → Terminal)
    (client : OracleComp (SharedBaseQueries.RawSpec bound) A) (mapResult : A → B) :
    SourceExecution.compileTyped enough terminal (mapResult <$> client) =
      mapResult <$> SourceExecution.compileTyped enough terminal client := by
  simp only [SourceExecution.compileTyped, OracleScript.compile, ByteDoubleHash.compile, simulateQ_map]

/-- The same complete observation now has setup absorbed into the source
prephase and verification inside its postphase. The public prior still
excludes exactly the 113 internal setup requests. -/
theorem absorbed_observation (secrets : ProbComp (Fin 113 → Item))
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle)
    (flat : Outside32 bound → Middle) (terminal : Input bound → Terminal) (setup : GuardedSigning.Setup)
    (cache : Cache (Outside32 bound) Middle) (consistent : Consistent alpha beta flat cache) :
    PrefixCounting.observation alpha beta flat
      (compile bound (by omega) (completed large level pub pubFits fits contexts components publicPre nonces publicPost
        coins raw index alpha terminal setup)) cache =
      PrefixCounting.observation alpha beta flat
        (SourceExecution.compileTyped (by omega) terminal
          ((fun result => pack coins raw index
            (List.ofFn (GeneratedPool.tags (by omega) setup.cells setup.noise alpha))
            (GeneratedSourcePrephase.publicPrior 113 result.1, result.2)) <$>
            GeneratedPhysicalExecution.absorbed (by omega) secrets level pub fits contexts components publicPre nonces
              (checkedPost large level pub pubFits publicPost coins raw index terminal) alpha terminal setup)) cache := by
  rw [completed_observation large level pub pubFits fits contexts components publicPre nonces publicPost
    coins raw index alpha beta flat terminal setup cache consistent]
  have same := GeneratedPhysicalExecution.program_observation (by omega : 520 ≤ bound) secrets level pub fits
    contexts components publicPre nonces (checkedPost large level pub pubFits publicPost coins raw index terminal)
    alpha beta flat terminal setup cache consistent
  have mapped := congrArg (fun result => ((pack coins raw index
    (List.ofFn (GeneratedPool.tags (by omega) setup.cells setup.noise alpha)) result.1.1, result.1.2), result.2)) same
  simpa only [typed_map, map_observation] using mapped

theorem checkedPost_bound (terminal : Input bound → Terminal)
    (queries : Nat) (bounded : ∀ pool prior released, IsTotalQueryBound (publicPost pool prior released) queries)
    (pool : Bytecode.CommitmentPool) (prior : SourceExecution.Prior bound Before)
    (released : SourceExecution.Release count GeneralPayload.Payload) :
    IsTotalQueryBound (checkedPost large level pub pubFits publicPost coins raw index terminal pool prior released)
      (queries + 80068) :=
  SourcePostCompletion.checked_bound large terminal pool (55 + level.val) pub pubFits coins raw index _ queries
    (bounded pool prior released)

end PQSBImprove.Security.GeneratedPhysicalCompletion
