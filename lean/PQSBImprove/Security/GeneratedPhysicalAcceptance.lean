/- Instantiate the original generated-byte acceptance reduction with the
actual root-reply-driven physical source client. Public pre/post programs
receive only the public pool and permitted prior/release. The physical scan
budget includes all attempted candidates, separately from the base budget. -/
import PQSBImprove.Security.GeneratedAcceptanceCharge
import PQSBImprove.Security.GeneratedPhysicalProgram

namespace PQSBImprove.Security.GeneratedPhysicalAcceptance
open OracleComp OracleSpec Selection Segwit Transaction Sighash Sighash.CanonicalFields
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

abbrev Value (bound count : Nat) (Before After : Type) :=
  SourceExecution.Prior bound Before × SourceExecution.Release count GeneralPayload.Payload × After

def continuation (setup : GuardedSigning.Setup) (terminal : Input bound → Terminal) (values : List Middle) :
    OracleComp (unifSpec + byteSpec bound) (Value bound count Before After) :=
  PrivateRawSpend.lift (OracleScript.compile terminal
    (GeneratedPhysicalProgram.continuation (by omega) level pub fits contexts components publicPre nonces publicPost terminal setup values))

theorem continuation_bound (setup : GuardedSigning.Setup) (terminal : Input bound → Terminal) (values : List Middle)
    (preQueries postQueries : Nat) (preBound : ∀ pool, IsTotalQueryBound (publicPre pool) preQueries)
    (postBound : ∀ pool prior released, IsTotalQueryBound (publicPost pool prior released) postQueries) :
    IsQueryBoundP (continuation large level pub fits contexts components publicPre nonces publicPost setup terminal values)
      (fun query => query.isRight) (preQueries + 4 + 20 * count + postQueries) :=
  PrivateRawSpend.lift_budget _ _ (OracleScript.compile_budget terminal _ _
    (GeneratedPhysicalProgram.continuation_bound (by omega) level pub fits contexts components publicPre nonces publicPost
      terminal setup values preQueries postQueries preBound postBound))

theorem supported : 55 + level.val ∈ [55, 56, 57, 58] := by fin_cases level <;> decide

variable (coins : UtxoSet) (raw : After → Bytes) (index : After → Nat)

/-- The full original experiment executes the literal loader/pre/scan/post
program on the same oracle used by the generated script verifier. -/
noncomputable def original (setups : ProbComp GuardedSigning.Setup) : ProbComp Bool := do
  let setup ← setups
  let terminal ← $ᵗ (Input bound → Terminal)
  let source ← $ᵗ (Input bound → Middle)
  let value := evalWithAnswerFn (QueryImpl.ofFn (liftFull (source, terminal)))
    (GeneratedPhysicalProgram.program (by omega) level pub fits contexts components publicPre nonces publicPost terminal setup)
  pure (OracleSoundness.verifyGenerated (OraclePrimitives.algorithms (source, terminal))
    (referencePool (OraclePrimitives.algorithms (source, terminal)).scriptHash
      (Generator.ReferenceKeys.references setup.cells setup.noise)) (55 + level.val) pub
    (raw value.2.2) (index value.2.2) coins)

theorem original_law (setups : ProbComp GuardedSigning.Setup) :
    GeneratedAcceptanceCharge.original large (first := 55 + level.val) pub coins
      (fun value : Value bound count Before After => raw value.2.2) (fun value => index value.2.2)
      (continuation large level pub fits contexts components publicPre nonces publicPost) setups =
      original large level pub fits contexts components publicPre nonces publicPost coins raw index setups := by
  unfold GeneratedAcceptanceCharge.original original
  apply bind_congr
  intro setup
  apply bind_congr
  intro terminal
  apply bind_congr
  intro source
  simp only [continuation, PrivateRawSpend.lift_eval, pure_bind, OracleScript.compile_eval,
    GeneratedPhysicalProgram.program, evalWithAnswerFn_bind, GeneratedSourcePrephase.load_eval,
    GeneratedSourcePrephase.rootInputs]

/-- The residual branch contains the actual generated physical program,
not an alpha-dependent replacement supplied by the adversary. -/
theorem guarded_bound (pubFits : pub.length ≤ 75) (setups : ProbComp GuardedSigning.Setup)
    (preQueries postQueries : Nat) (preBound : ∀ pool, IsTotalQueryBound (publicPre pool) preQueries)
    (postBound : ∀ pool prior released, IsTotalQueryBound (publicPost pool prior released) postQueries) :
    Pr{let accepted ← original large level pub fits contexts components publicPre nonces publicPost coins raw index setups}[accepted = true] ≤
      Pr{let state ← GeneratedSetupCharge.experiment setups
         let result ← GeneratedSecurityPrefix.afterSetup large (55 + level.val) pub pubFits coins
           (fun value : Value bound count Before After => raw value.2.2) (fun value => index value.2.2)
           (continuation large level pub fits contexts components publicPre nonces publicPost) state}[
        GeneratedSetupCharge.Good (by omega) state ∧ result.1.1.2.1 = true ∧
          ¬ CausalBadBound.Bad result.1.2 ∧ result.2.failed = false] + GeneratedChain.collisionBound +
      RawTableReduction.birthday (113 + (preQueries + 4 + 20 * count + postQueries) + 80068) +
      CausalBadBound.charge bound (113 + (preQueries + 4 + 20 * count + postQueries) + 80068) := by
  rw [← original_law large level pub fits contexts components publicPre nonces publicPost coins raw index setups]
  exact GeneratedAcceptanceCharge.guarded_bound large (supported level) pub pubFits coins _ _ _ setups
    (preQueries + 4 + 20 * count + postQueries)
    (fun setup terminal values => continuation_bound large level pub fits contexts components publicPre nonces publicPost
      setup terminal values preQueries postQueries preBound postBound)

end PQSBImprove.Security.GeneratedPhysicalAcceptance
