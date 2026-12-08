/- Exact stateful execution of the public physical source program and the
absorbed generated prephase. The actual root loader derives its113 replies
from alpha under cache consistency, without a good-cache assumption.
Only then is the source predicate specialized to the honest view. Original
returns, chronological raw receipts and final cache are all preserved. -/
import PQSBImprove.Security.GeneratedPhysicalProgram

namespace PQSBImprove.Security.GeneratedPhysicalExecution
open OracleComp OracleSpec Introspection.Script Selection Segwit Sighash CanonicalFields
open TypedHashChain ByteDoubleHash Generator SigningWordFibers LazyDoubleHash DeferredPrivateTables

variable {bound : Nat} (enough : 520 ≤ bound)

private theorem observed_values
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (inputs : List (Outside32 bound)) (cache : Cache (Outside32 bound) Middle) (consistent : Consistent alpha beta flat cache) :
    (PrefixCounting.observation alpha beta flat (GeneratedPool.scan inputs) cache).1.1 = inputs.map alpha := by
  have forgotten := congrArg Prod.fst (SourceExecution.forget_observation alpha beta flat (GeneratedPool.scan inputs) cache)
  exact forgotten.symm.trans (GeneratedPool.values alpha beta flat inputs cache consistent)

private theorem bind_observation {Outer Middle A B : Type} [DecidableEq Outer] [DecidableEq Middle]
    (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (client : OracleComp (spec Outer Middle) A) (left right : A → OracleComp (spec Outer Middle) B)
    (cache : Cache Outer Middle)
    (same : left (PrefixCounting.observation alpha beta flat client cache).1.1 =
      right (PrefixCounting.observation alpha beta flat client cache).1.1) :
    PrefixCounting.observation alpha beta flat (client >>= left) cache =
      PrefixCounting.observation alpha beta flat (client >>= right) cache := by
  rw [SourceExecution.observation_bind, SourceExecution.observation_bind]
  dsimp only
  rw [same]

theorem loader_compile (terminal : Input bound → Terminal) (setup : GuardedSigning.Setup) :
    SourceExecution.compileTyped enough terminal
      (GeneratedSourcePrephase.load (GeneratedSourcePrephase.rootInputs (by omega : 60 ≤ bound) setup.cells setup.noise)) =
      GeneratedPool.scan (List.ofFn (GeneratedPool.root (by omega : 60 ≤ bound) setup.cells setup.noise)) := by
  unfold SourceExecution.compileTyped
  rw [GeneratedSourcePrephase.compile_load]
  simpa only [GeneratedSourcePrephase.rootInputs, List.map_ofFn, Function.comp_def] using
    GeneratedPool.compile_rawScan (by omega : 32 ≤ bound)
      (List.ofFn (GeneratedPool.root (by omega : 60 ≤ bound) setup.cells setup.noise))

/-- This includes arbitrary consistent initial caches and failed paths;
the loader's value is not conditioned on a successful simulator execution. -/
theorem loader_values (alpha : Outside32 bound → Middle) (beta : Middle → Middle)
    (flat : Outside32 bound → Middle) (terminal : Input bound → Terminal) (setup : GuardedSigning.Setup)
    (cache : Cache (Outside32 bound) Middle) (consistent : Consistent alpha beta flat cache) :
    (PrefixCounting.observation alpha beta flat
      (SourceExecution.compileTyped enough terminal
        (GeneratedSourcePrephase.load (GeneratedSourcePrephase.rootInputs (by omega : 60 ≤ bound) setup.cells setup.noise))) cache).1.1 =
      List.ofFn (GeneratedPool.tags (by omega : 60 ≤ bound) setup.cells setup.noise alpha) := by
  rw [loader_compile]
  rw [observed_values alpha beta flat _ cache consistent, List.map_ofFn]
  rfl

section Program
variable {Before After : Type} {count : Nat}
    (secrets : ProbComp (Fin 113 → Item)) (level : SourceSimulation.Level) (pub : Bytes)
    (fits : ∀ pool, blockBound pool (55 + level.val) pub ≤ bound)
    (contexts : Before → Context)
    (components : ∀ before, FullChallengeProgram.ComponentFits bound (contexts before))
    (publicPre : Bytecode.CommitmentPool → OracleComp (SharedBaseQueries.RawSpec bound) Before)
    (nonces : Fin count → SourceByteBounds.Nonce)
    (publicPost : Bytecode.CommitmentPool → SourceExecution.Prior bound Before →
      SourceExecution.Release count GeneralPayload.Payload → OracleComp (SharedBaseQueries.RawSpec bound) After)

/-- Model-side absorbed prephase. The original executable program remains
GeneratedPhysicalProgram.program and does not take alpha as an input. -/
noncomputable def absorbed (alpha : Outside32 bound → Middle) (terminal : Input bound → Terminal) (setup : GuardedSigning.Setup) :=
  let pool := GeneratedSourceExecution.pool enough alpha terminal setup.cells setup.noise
  SourceExecution.client enough pool (55 + level.val) pub (fits pool) contexts components
    (GeneratedSourcePrephase.generated (by omega : 60 ≤ bound) setup.cells setup.noise terminal publicPre)
    (GeneratedSourceExecution.attempt enough secrets level alpha terminal setup.cells setup.noise) nonces
    (fun prior released => publicPost pool (GeneratedSourcePrephase.publicPrior 113 prior) released)

/-- The literal public program and the model-side absorbed prephase have
the same complete stateful observation. Setup receipts remain internal;
the public prior exposes only its own enriched prephase log. -/
theorem program_observation (alpha : Outside32 bound → Middle) (beta : Middle → Middle)
    (flat : Outside32 bound → Middle) (terminal : Input bound → Terminal) (setup : GuardedSigning.Setup)
    (cache : Cache (Outside32 bound) Middle) (consistent : Consistent alpha beta flat cache) :
    PrefixCounting.observation alpha beta flat
      (SourceExecution.compileTyped enough terminal
        (GeneratedPhysicalProgram.program enough level pub fits contexts components publicPre nonces publicPost terminal setup)) cache =
      PrefixCounting.observation alpha beta flat (SourceExecution.compileTyped enough terminal
        ((fun result => (GeneratedSourcePrephase.publicPrior 113 result.1, result.2)) <$>
          absorbed enough secrets level pub fits contexts components publicPre nonces publicPost alpha terminal setup)) cache := by
  let pool := GeneratedSourceExecution.pool enough alpha terminal setup.cells setup.noise
  have programEq := SourcePrephaseProgram.generated_client_eq enough pool (55 + level.val) pub (fits pool)
    contexts components (GeneratedSourceExecution.attempt enough secrets level alpha terminal setup.cells setup.noise)
    nonces (publicPost pool) setup.cells setup.noise terminal publicPre
  change PrefixCounting.observation alpha beta flat
    (SourceExecution.compileTyped enough terminal (GeneratedPhysicalProgram.program enough level pub fits contexts components publicPre nonces publicPost terminal setup)) cache =
    PrefixCounting.observation alpha beta flat (SourceExecution.compileTyped enough terminal _) cache
  rw [show ((fun result => (GeneratedSourcePrephase.publicPrior 113 result.1, result.2)) <$>
    absorbed enough secrets level pub fits contexts components publicPre nonces publicPost alpha terminal setup) = _ from programEq]
  simp only [GeneratedPhysicalProgram.program, SourceExecution.compileTyped_bind]
  apply bind_observation
  rw [loader_values enough alpha beta flat terminal setup cache consistent]
  rw [GeneratedPhysicalProgram.continuation_actual enough secrets level pub fits contexts components publicPre nonces publicPost alpha terminal setup]
  rw [GeneratedSetup.publicPool_ofFn]
  rfl

end Program
end PQSBImprove.Security.GeneratedPhysicalExecution
