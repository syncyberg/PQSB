/- Close the literal idle residual mass with the original public-client
base bound. The whole no-release experiment is averaged over the original
ideal setup and all private tables; no exhaustion weight or conditioning
on a public pool is introduced. -/
import PQSBImprove.Security.SourceIdleBase

noncomputable section
namespace PQSBImprove.Security.GeneratedIdleBound
open OracleComp OracleSpec Selection Segwit Transaction Sighash CanonicalFields
open TypedHashChain ByteDoubleHash Generator
open scoped ENNReal

private theorem pure_family {Index Value : Type} [Fintype Index]
    (values : Index → Value) (family : Index → Value)
    (present : family ∈ support (Fintype.mPi (fun index => (pure (values index) : ProbComp Value)))) :
    family = values := by
  funext index
  simpa only [support_pure, Set.mem_singleton_iff] using
    mem_support_mPi (fun index => (pure (values index) : ProbComp Value)) family present index

variable {bound count : Nat} {Before Value : Type}
    (large : 4000000 ≤ bound) (level : SourceSimulation.Level) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (fits : ∀ pool, blockBound pool (55 + level.val) pub ≤ bound)
    (contexts : Before → Context) (builders : ∀ before, GeneratedSourceExecution.Builder (contexts before))
    (publicPre : Bytecode.CommitmentPool → OracleComp (SharedBaseQueries.RawSpec bound) Before)
    (scheduleBound : count ≤ NonceSchedule.count)
    (publicPost : Bytecode.CommitmentPool → SourceExecution.Prior bound Before →
      SourceExecution.Release count GeneralPayload.Payload → OracleComp (SharedBaseQueries.RawSpec bound) Value)
    (coins : UtxoSet) (raw : Value → Bytes) (index : Value → Nat)

local notation "enough" => (Nat.le_trans (by decide : 520 ≤ 4000000) large)
local notation "nonces" => DeterministicSchedule.productionSchedule scheduleBound
local notation "clients" => GeneratedClientFamilies.clients large contexts builders publicPre publicPost
local notation "fixedFamily" => GeneratedClientFamilies.client large contexts builders publicPre publicPost

/-- Exact original idle mass is bounded by the public base security term.
The pointwise event implication is proved from actual execution, not a
premise of this theorem. Only the original public query budgets remain. -/
theorem idle_bound (permutations : ProbComp (Equiv.Perm KeyMaterial.Cell))
    (preQueries postQueries : Nat)
    (preBound : ∀ pool, IsTotalQueryBound (publicPre pool) preQueries)
    (postBound : ∀ pool prior released, IsTotalQueryBound (publicPost pool prior released) postQueries) :
    GeneratedFreshReduction.idleMass large level pub pubFits fits contexts builders publicPre scheduleBound publicPost
      coins raw index (GeneratedIdealSetup.sample permutations) ≤
      ByteChainSecurity.securityBound (preQueries + postQueries + 23) := by
  let source : ProbComp Prop := do
    let background ← GeneratedSourceAverage.backgrounds (count := count) large level pub fits (GeneratedIdealSetup.sample permutations)
    let answers ← $ᵗ (AdaptiveBlocks.Answers Fields)
    pure (GeneratedSourceEvents.idleCell large level pub pubFits fits contexts builders publicPre scheduleBound publicPost
      coins raw index background answers)
  let target := fun family : HonestRequestGame.PublicKey → CheckedOfferedTrees.Client bound count Before Value => do
    let background ← GeneratedSourceAverage.backgrounds (count := count) large level pub fits (GeneratedIdealSetup.sample permutations)
    let answers ← $ᵗ (AdaptiveBlocks.Answers Fields)
    pure (BaseClassifierOffered.Accepted enough (KeySampling.idealSecrets permutations) background.1.2.2
      (GeneratedBaseSampling.observed large level pub fits
        (fun setup terminal => GeneratedBaseBounds.idleProgram large level pub fits pubFits nonces coins raw index
          family (GeneratedIdealSetup.roots setup) terminal) background answers))
  have pointwise : ∀ family ∈ support (Fintype.mPi clients), prEvent source ≤ prEvent (target family) := by
    intro family present
    have same := pure_family fixedFamily family present
    rw [same]
    unfold source target
    apply prEvent_bind_mono_of_support
    intro background _
    simpa only [prEvent_norm] using prEvent_mono ($ᵗ (AdaptiveBlocks.Answers Fields)) _ _ (fun answers occurs =>
      SourceIdleBase.cell large level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index
        background answers (KeySampling.idealSecrets permutations) occurs)
  have compared := prEvent_bind_mono_of_support (Fintype.mPi clients) (fun _ => source) target pointwise
  rw [OracleComp.prEvent_bind_const] at compared
  have bounded := GeneratedClientFamilies.idle_bound large contexts builders publicPre publicPost level pub pubFits fits nonces
    coins raw index permutations preQueries postQueries preBound postBound
  have mass := GeneratedSourceEvents.idle_mass large level pub pubFits fits contexts builders publicPre scheduleBound publicPost
    coins raw index (GeneratedIdealSetup.sample permutations)
  have sourceEq : GeneratedFreshReduction.idleMass large level pub pubFits fits contexts builders publicPre scheduleBound publicPost
      coins raw index (GeneratedIdealSetup.sample permutations) = prEvent source := by
    simpa only [source, prEvent_norm] using mass
  rw [sourceEq]
  refine compared.trans ?_
  simpa only [target, GeneratedBaseBounds.experiment, GeneratedSourceAverage.backgrounds, prEvent_norm] using bounded

end PQSBImprove.Security.GeneratedIdleBound
