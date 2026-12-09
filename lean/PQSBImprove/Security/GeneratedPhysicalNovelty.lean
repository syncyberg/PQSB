/- The original physical experiment retains its actual pre return,
released nonce/payload and spending bytes beside the verifier Boolean.
Freshness is checked from those bytes and that literal released BIP143
context, and survives setup/raw-oracle accounting without extra queries. -/
import PQSBImprove.Security.GeneratedQualifiedAcceptance
import PQSBImprove.Security.GeneratedPhysicalAcceptance
import PQSBImprove.Security.SpendingNovelty

namespace PQSBImprove.Security.GeneratedPhysicalNovelty
open OracleComp OracleSpec Selection Segwit Transaction Sighash CanonicalFields
open TypedHashChain ByteDoubleHash ByteOracleDomains
open scoped ENNReal

variable {bound count : Nat} {Before After : Type}
    (large : 4000000 ≤ bound) (level : SourceSimulation.Level) (pub : Bytes)
    (fits : ∀ pool, blockBound pool (55 + level.val) pub ≤ bound)
    (contexts : Before → Context) (components : ∀ before, FullChallengeProgram.ComponentFits bound (contexts before))
    (publicPre : Bytecode.CommitmentPool → OracleComp (SharedBaseQueries.RawSpec bound) Before)
    (nonces : Fin count → SourceByteBounds.Nonce)
    (publicPost : Bytecode.CommitmentPool → SourceExecution.Prior bound Before →
      SourceExecution.Release count GeneralPayload.Payload → OracleComp (SharedBaseQueries.RawSpec bound) After)
    (coins : UtxoSet) (raw : After → Bytes) (index : After → Nat)

abbrev Value := GeneratedPhysicalAcceptance.Value bound count Before After

/-- Only the actual released index determines the authorized context.
The no-release path has no authorized target. -/
def releasedContext (value : Value (bound := bound) (count := count) (Before := Before) (After := After)) : Option Context :=
  value.2.1.map fun released => (contexts value.1.1.1).withNonce (nonces released.1).1 (nonces released.1).2

def Fresh (value : Value (bound := bound) (count := count) (Before := Before) (After := After)) : Prop :=
  SpendingNovelty.Fresh (raw value.2.2) (index value.2.2) coins (releasedContext contexts nonces value)

noncomputable def original (setups : ProbComp GuardedSigning.Setup) :
    ProbComp (Value (bound := bound) (count := count) (Before := Before) (After := After) × Bool) := do
  let setup ← setups
  let terminal ← $ᵗ (Input bound → Terminal)
  let source ← $ᵗ (Input bound → Middle)
  let value := evalWithAnswerFn (QueryImpl.ofFn (liftFull (source, terminal)))
    (GeneratedPhysicalProgram.program (by omega) level pub fits contexts components publicPre nonces publicPost terminal setup)
  pure (value, OracleSoundness.verifyGenerated (OraclePrimitives.algorithms (source, terminal))
    (referencePool (OraclePrimitives.algorithms (source, terminal)).scriptHash
      (Generator.ReferenceKeys.references setup.cells setup.noise)) (55 + level.val) pub
    (raw value.2.2) (index value.2.2) coins)

theorem original_law (setups : ProbComp GuardedSigning.Setup) :
    GeneratedQualifiedAcceptance.original large (first := 55 + level.val) pub coins
      (fun value : Value (bound := bound) (count := count) (Before := Before) (After := After) => raw value.2.2)
      (fun value => index value.2.2)
      (GeneratedPhysicalAcceptance.continuation large level pub fits contexts components publicPre nonces publicPost) setups =
      original large level pub fits contexts components publicPre nonces publicPost coins raw index setups := by
  unfold GeneratedQualifiedAcceptance.original original
  apply bind_congr
  intro setup
  apply bind_congr
  intro terminal
  apply bind_congr
  intro source
  simp only [GeneratedPhysicalAcceptance.continuation, PrivateRawSpend.lift_eval, pure_bind, OracleScript.compile_eval,
    GeneratedPhysicalProgram.program, evalWithAnswerFn_bind, GeneratedSourcePrephase.load_eval,
    GeneratedSourcePrephase.rootInputs]

/-- Forgetting the caller recovers exactly the earlier bare-acceptance
experiment. Freshness is a further event restriction, not a changed signer. -/
theorem acceptance_law (setups : ProbComp GuardedSigning.Setup) :
    Prod.snd <$> original large level pub fits contexts components publicPre nonces publicPost coins raw index setups =
      GeneratedPhysicalAcceptance.original large level pub fits contexts components publicPre nonces publicPost coins raw index setups := by
  simp only [original, GeneratedPhysicalAcceptance.original, map_bind, map_pure]

/-- The qualification is carried through the same actual generated pool,
raw log, completion and final cache. It contributes no hash queries. -/
theorem guarded_bound (pubFits : pub.length ≤ 75) (setups : ProbComp GuardedSigning.Setup)
    (preQueries postQueries : Nat) (preBound : ∀ pool, IsTotalQueryBound (publicPre pool) preQueries)
    (postBound : ∀ pool prior released, IsTotalQueryBound (publicPost pool prior released) postQueries) :
    Pr{let result ← original large level pub fits contexts components publicPre nonces publicPost coins raw index setups}[
      result.2 = true ∧ Fresh contexts nonces coins raw index result.1] ≤
      Pr{let state ← GeneratedSetupCharge.experiment setups
         let result ← GeneratedSecurityPrefix.afterSetup large (55 + level.val) pub pubFits coins
           (fun value : Value (bound := bound) (count := count) (Before := Before) (After := After) => raw value.2.2)
           (fun value => index value.2.2)
           (GeneratedPhysicalAcceptance.continuation large level pub fits contexts components publicPre nonces publicPost) state}[
        GeneratedSetupCharge.Good (by omega) state ∧
          (result.1.1.2.1 = true ∧ Fresh contexts nonces coins raw index result.1.1.1.2) ∧
          ¬ CausalBadBound.Bad result.1.2 ∧ result.2.failed = false] + GeneratedChain.collisionBound +
      RawTableReduction.birthday (113 + (preQueries + 4 + 20 * count + postQueries) + 80068) +
      CausalBadBound.charge bound (113 + (preQueries + 4 + 20 * count + postQueries) + 80068) := by
  rw [← original_law large level pub fits contexts components publicPre nonces publicPost coins raw index setups]
  exact GeneratedQualifiedAcceptance.guarded_bound large (GeneratedPhysicalAcceptance.supported level) pub pubFits coins _ _ _ setups
    (preQueries + 4 + 20 * count + postQueries)
    (fun setup terminal roots => GeneratedPhysicalAcceptance.continuation_bound large level pub fits contexts components publicPre nonces publicPost
      setup terminal roots preQueries postQueries preBound postBound) (Fresh contexts nonces coins raw index)

end PQSBImprove.Security.GeneratedPhysicalNovelty
