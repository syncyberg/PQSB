/- The private-tree sampler disappears for the literal physical signing
client, which makes no private draws. Actual setup replies stay in its
return, and the same raw verifier/completion is appended once before
sampling is compared with the absorbed physical source execution. -/
import PQSBImprove.Security.DeterministicPrivateTrees
import PQSBImprove.Security.GeneratedPhysicalAcceptance
import PQSBImprove.Security.GeneratedPhysicalExecution

namespace PQSBImprove.Security.GeneratedPhysicalTables
open OracleComp OracleSpec Selection Segwit Sighash CanonicalFields Transaction
open TypedHashChain ByteDoubleHash LazyDoubleHash

variable {bound count : Nat} {Before After : Type}
    (large : 4000000 ≤ bound) (level : SourceSimulation.Level) (pub : Bytes)
    (fits : ∀ pool, blockBound pool (55 + level.val) pub ≤ bound)
    (contexts : Before → Context)
    (components : ∀ before, FullChallengeProgram.ComponentFits bound (contexts before))
    (publicPre : Bytecode.CommitmentPool → OracleComp (SharedBaseQueries.RawSpec bound) Before)
    (nonces : Fin count → SourceByteBounds.Nonce)
    (publicPost : Bytecode.CommitmentPool → SourceExecution.Prior bound Before →
      SourceExecution.Release count GeneralPayload.Payload → OracleComp (SharedBaseQueries.RawSpec bound) After)

/-- Keep the root replies returned by the literal original loader. -/
def tree (setup : GuardedSigning.Setup) (terminal : Input bound → Terminal) :=
  GeneratedRecovered.client (by omega : 60 ≤ bound) setup.cells setup.noise
    (fun values => (fun value => (values, value)) <$>
      OracleScript.compile terminal (GeneratedPhysicalProgram.continuation (by omega : 520 ≤ bound)
        level pub fits contexts components publicPre nonces publicPost terminal setup values))

theorem trees_eq (setup : GuardedSigning.Setup) (terminal : Input bound → Terminal) :
    PrivateQueryBound.trees
      (GeneratedRawReduction.client (by omega : 60 ≤ bound) setup.cells setup.noise
        (GeneratedPhysicalAcceptance.continuation large level pub fits contexts components publicPre nonces publicPost setup terminal)) =
      pure (tree large level pub fits contexts components publicPre nonces publicPost setup terminal) := by
  unfold GeneratedRawReduction.client GeneratedPhysicalAcceptance.continuation tree GeneratedRecovered.client
  exact DeterministicPrivateTrees.trees_tagged _ _

noncomputable local instance : SampleableType (Middle → Middle) := instSampleableTypePiFintype

/-- Exact fixed-setup distribution. Only beta and the flat table remain
random; there is no independent replacement of the original program. -/
theorem afterSetup_eq (pubFits : pub.length ≤ 75) (coins : UtxoSet)
    (raw : After → Bytes) (index : After → Nat) (state : GeneratedSetupCharge.State bound) :
    GeneratedSecurityPrefix.afterSetup large (55 + level.val) pub pubFits coins
      (fun value : GeneratedPhysicalAcceptance.Value bound count Before After => raw value.2.2)
      (fun value => index value.2.2)
      (GeneratedPhysicalAcceptance.continuation large level pub fits contexts components publicPre nonces publicPost) state =
      (do let beta ← $ᵗ (Middle → Middle)
          let flat ← $ᵗ (Outside32 bound → Middle)
          pure (BytePrivateCompletion.observe (BytePrivateCompletion.byteStep (by omega) state.2.1 beta flat)
            (RawAcceptedPrefix.complete large state.2.2
              (GeneratedPool.pool (by omega) state.1.cells state.1.noise state.2.1 (GeneratedRecovered.terminalBytes state.2.2))
              (55 + level.val) pub pubFits coins
              (fun value : List Middle × GeneratedPhysicalAcceptance.Value bound count Before After =>
                ⟨raw value.2.2.2, index value.2.2.2⟩)
              (tree large level pub fits contexts components publicPre nonces publicPost state.1 state.2.2))
            (empty _ _))) := by
  unfold GeneratedSecurityPrefix.afterSetup
  rw [trees_eq]
  simp only [pure_bind]

end PQSBImprove.Security.GeneratedPhysicalTables
