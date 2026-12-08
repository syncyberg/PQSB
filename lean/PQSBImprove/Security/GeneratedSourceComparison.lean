/- Exact canonical-table decomposition of the original generated physical
continuation. Setup/alpha/terminal remain joint, and complete raw observations
are retained before comparing any event with the source simulator. -/
import PQSBImprove.Security.GeneratedCompletedSource

namespace PQSBImprove.Security.GeneratedSourceComparison
open OracleComp OracleSpec Selection Segwit Transaction Sighash CanonicalFields
open TypedHashChain ByteDoubleHash ByteOracleDomains LazyDoubleHash Generator GeneratedSourceExecution
open scoped ENNReal

noncomputable local instance : DecidableEq Fields := Classical.decEq Fields
noncomputable local instance {bound : Nat} : SampleableType (Outside32 bound → Middle) := instSampleableTypePiFintype
noncomputable local instance : SampleableType (Middle → Middle) := instSampleableTypePiFintype

theorem flat_law (bound : Nat) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound) :
    ($ᵗ (Outside32 bound → Middle)) =ᵈ
      (do let outside ← $ᵗ (CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
          let answers ← $ᵗ (AdaptiveBlocks.Answers Fields)
          pure (PrefixCounting.flat bound pool first pub fits outside answers)) := by
  have words := (CanonicalBlocks.word_table_law bound).map (CanonicalBlocks.wordTable bound).symm
  have firstLaw : ($ᵗ (Outside32 bound → Middle)) =ᵈ
      (CanonicalBlocks.wordTable bound).symm <$> ($ᵗ (Outside32 bound → Curve.DigestSampling.Word)) := by
    simpa only [Functor.map_map, Function.comp_def, Equiv.symm_apply_apply,
      show (fun value : Outside32 bound → Middle => value) = id from rfl, id_map] using words
  have divided := (CanonicalBlocks.full_table_law (Value := Curve.DigestSampling.Word) bound pool first pub fits).map
    (fun pair => PrefixCounting.flat bound pool first pub fits pair.1 pair.2)
  refine firstLaw.trans ?_
  simpa only [PrefixCounting.flat, Functor.map_map, Function.comp_def, Prod.mk.eta,
    Equiv.symm_apply_apply, map_bind, map_pure] using divided

def rawObservation {bound : Nat} {Result : Type} (enough : 32 ≤ bound)
    (result : (Result × QueryLog (splitSpec bound)) × Cache (Outside32 bound) Middle) :=
  ((result.1.1, CausalByteHistory.unlabel enough result.1.2), result.2)

theorem byte_observation {bound : Nat} {Result : Type} (enough : 32 ≤ bound)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (client : OracleComp (byteSpec bound) Result) (cache : Cache (Outside32 bound) Middle) :
    BytePrivateCompletion.observe (BytePrivateCompletion.byteStep enough alpha beta flat) client cache =
      rawObservation enough (PrefixCounting.observation alpha beta flat (compile bound enough client) cache) := by
  have same := congrArg (rawObservation enough) (BytePrivateCompletion.split_observe enough alpha beta flat client cache)
  simpa only [rawObservation, CausalByteHistory.unlabel, CausalByteHistory.relabel,
    CausalByteHistory.rename_inverse] using same

variable {bound count : Nat} {Before After : Type}
    (large : 4000000 ≤ bound) (level : SourceSimulation.Level) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (fits : ∀ pool, blockBound pool (55 + level.val) pub ≤ bound)
    (contexts : Before → Context) (builders : ∀ before, Builder (contexts before))
    (publicPre : Bytecode.CommitmentPool → OracleComp (SharedBaseQueries.RawSpec bound) Before)
    (scheduleBound : count ≤ NonceSchedule.count)
    (publicPost : Bytecode.CommitmentPool → SourceExecution.Prior bound Before →
      SourceExecution.Release count GeneralPayload.Payload → OracleComp (SharedBaseQueries.RawSpec bound) After)
    (coins : UtxoSet) (raw : After → Bytes) (index : After → Nat)

/-- The whole after-setup result is preserved, including actual roots,
dependent verifier report, chronological raw receipts and final cache. -/
theorem afterSetup_law (state : GeneratedSetupCharge.State bound) :
    GeneratedSecurityPrefix.afterSetup large (55 + level.val) pub pubFits coins
      (fun value : GeneratedPhysicalAcceptance.Value bound count Before After => raw value.2.2)
      (fun value => index value.2.2)
      (GeneratedPhysicalAcceptance.continuation large level pub fits contexts
        (components (by omega) contexts builders) publicPre (DeterministicSchedule.productionSchedule scheduleBound) publicPost) state =ᵈ
      (do let beta ← $ᵗ (Middle → Middle)
          let outside ← $ᵗ (CanonicalBlocks.Other bound
            (pool (by omega) state.2.1 state.2.2 state.1.cells state.1.noise) (55 + level.val) pub (fits _) → Curve.DigestSampling.Word)
          let answers ← $ᵗ (AdaptiveBlocks.Answers Fields)
          pure (rawObservation (by omega) (GeneratedCompletedSource.observed large level pub pubFits fits contexts builders publicPre
            scheduleBound publicPost coins raw index state.2.1 state.2.2 state.1 beta outside answers))) := by
  rw [GeneratedPhysicalTables.afterSetup_eq]
  apply EvalDistEq.bind_right
  intro beta
  have law := (flat_law bound (pool (by omega) state.2.1 state.2.2 state.1.cells state.1.noise)
    (55 + level.val) pub (fits _)).map (fun flat => BytePrivateCompletion.observe
      (BytePrivateCompletion.byteStep (by omega) state.2.1 beta flat)
      (GeneratedPhysicalCompletion.completed large level pub pubFits fits contexts (components (by omega) contexts builders)
        publicPre (DeterministicSchedule.productionSchedule scheduleBound) publicPost coins raw index state.2.1 state.2.2 state.1)
      (empty _ _))
  simpa only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind,
    byte_observation, GeneratedCompletedSource.observed, GeneratedPhysicalCompletion.completed,
    GeneratedSourceExecution.pool] using law

/-- Setup, alpha and terminal are retained jointly; the generated pool
determines only the subsequent independent flat-table partition. -/
theorem joint_law (setups : ProbComp GuardedSigning.Setup) :
    (do let state ← GeneratedSetupCharge.experiment (bound := bound) setups
        let result ← GeneratedSecurityPrefix.afterSetup large (55 + level.val) pub pubFits coins
          (fun value : GeneratedPhysicalAcceptance.Value bound count Before After => raw value.2.2)
          (fun value => index value.2.2)
          (GeneratedPhysicalAcceptance.continuation large level pub fits contexts
            (components (by omega) contexts builders) publicPre (DeterministicSchedule.productionSchedule scheduleBound) publicPost) state
        pure (state, result)) =ᵈ
      (do let state ← GeneratedSetupCharge.experiment (bound := bound) setups
          let beta ← $ᵗ (Middle → Middle)
          let outside ← $ᵗ (CanonicalBlocks.Other bound
            (pool (by omega) state.2.1 state.2.2 state.1.cells state.1.noise) (55 + level.val) pub (fits _) → Curve.DigestSampling.Word)
          let answers ← $ᵗ (AdaptiveBlocks.Answers Fields)
          pure (state, rawObservation (by omega) (GeneratedCompletedSource.observed large level pub pubFits fits contexts builders publicPre
            scheduleBound publicPost coins raw index state.2.1 state.2.2 state.1 beta outside answers))) := by
  apply EvalDistEq.bind_right
  intro state
  simpa only [bind_assoc, pure_bind] using
    (afterSetup_law large level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index state).bind_left
      (fun result => pure (state, result))

end PQSBImprove.Security.GeneratedSourceComparison
