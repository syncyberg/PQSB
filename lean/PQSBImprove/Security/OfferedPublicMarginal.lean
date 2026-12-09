/- Exact public-family marginalization for the whole interpreted offered
program. The actual 113-root loader determines the public key before the
family coordinate is read. The equality preserves every original raw
receipt and cache field, including failed paths. It introduces neither an
inverse of lifted request trees nor a source-to-security event premise. -/
import PQSBImprove.Security.GeneratedClientFamilies
import PQSBImprove.Security.GeneratedPhysicalExecution

noncomputable section
namespace PQSBImprove.Security.OfferedPublicMarginal
open OracleComp OracleSpec Selection Segwit Sighash CanonicalFields Transaction
open TypedHashChain ByteDoubleHash ByteOracleDomains Generator SigningWordFibers
open LazyDoubleHash DeferredPrivateTables Introspection.Malleable WitnessBaseReduction
open scoped ENNReal

private theorem law_of_eq {A : Type} {left right : ProbComp A} (same : left = right) :
    left =ᵈ right := by
  cases same
  exact EvalDistEq.refl _

private theorem bind_observation {Outer Middle A B : Type} [DecidableEq Outer] [DecidableEq Middle]
    (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (client : OracleComp (spec Outer Middle) A) (left right : A → OracleComp (spec Outer Middle) B)
    (same : left (PrefixCounting.observation alpha beta flat client (empty _ _)).1.1 =
      right (PrefixCounting.observation alpha beta flat client (empty _ _)).1.1) :
    PrefixCounting.observation alpha beta flat (client >>= left) (empty _ _) =
      PrefixCounting.observation alpha beta flat (client >>= right) (empty _ _) := by
  rw [SourceExecution.observation_bind, SourceExecution.observation_bind]
  dsimp only
  rw [same]

/-- Only the family coordinate at the actual loader-derived public key can
influence this execution. No good-cache or public-client support premise is
needed, and the complete raw log and final cache remain equal. -/
theorem program_coordinate {bound : Nat} (enough : 520 ≤ bound)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (terminal : Input bound → Terminal) (setup : GuardedSigning.Setup)
    (left right : HonestRequestGame.PublicKey → BaseTree bound) (prior : Transcript)
    (same : left (GeneratedSourceExecution.key enough alpha terminal setup.cells setup.noise).2 =
      right (GeneratedSourceExecution.key enough alpha terminal setup.cells setup.noise).2) :
    PrefixCounting.observation alpha beta flat (SourceExecution.compileTyped enough terminal
      (HonestRequestGame.program enough terminal (GeneratedIdealSetup.roots setup) left prior)) (empty _ _) =
    PrefixCounting.observation alpha beta flat (SourceExecution.compileTyped enough terminal
      (HonestRequestGame.program enough terminal (GeneratedIdealSetup.roots setup) right prior)) (empty _ _) := by
  unfold HonestRequestGame.program
  have inputs : (List.ofFn fun index => widen enough (GeneratedIdealSetup.roots setup index)) =
      GeneratedSourcePrephase.rootInputs (by omega : 60 ≤ bound) setup.cells setup.noise := rfl
  rw [inputs]
  simp only [SourceExecution.compileTyped_bind]
  apply bind_observation
  rw [GeneratedPhysicalExecution.loader_values enough alpha beta flat terminal setup (empty _ _) (consistent_empty _ _ _)]
  simp only [HonestRequestGame.tags_ofFn]
  have keyEq : HonestRequestGame.publicKey enough terminal
      (GeneratedPool.tags (by omega : 60 ≤ bound) setup.cells setup.noise alpha) =
      (GeneratedSourceExecution.key enough alpha terminal setup.cells setup.noise).2 := by
    funext index
    apply congrArg embedTerminal
    exact (GeneratedSourceExecution.terminalBytes_input terminal
      (widen enough (embedMiddle (GeneratedPool.tags (by omega : 60 ≤ bound) setup.cells setup.noise alpha index)))).symm
  rw [keyEq, same]

variable {bound count : Nat} {Before After : Type}
    (large : 4000000 ≤ bound) (level : SourceSimulation.Level) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (fits : ∀ pool, blockBound pool (55 + level.val) pub ≤ bound)
    (nonces : Fin count → SourceByteBounds.Nonce) (coins : UtxoSet) (raw : After → Bytes) (index : After → Nat)

local notation "enough" => (Nat.le_trans (by decide : 520 ≤ 4000000) large)

/-- A concrete descriptor is used only at the actual public key. The
interpreter itself still loads all generated roots and computes that key. -/
def observed (background : GeneratedSourceAverage.Background large level pub fits)
    (answers : AdaptiveBlocks.Answers Fields) (description : CheckedOfferedTrees.Descriptor bound count Before After) :=
  GeneratedBaseSampling.observed large level pub fits
    (fun setup => GeneratedBaseBounds.offeredProgram large level pub fits pubFits nonces coins raw index
      (fun _ => description) (GeneratedIdealSetup.roots setup)) background answers

theorem observed_coordinate
    (family : HonestRequestGame.PublicKey → CheckedOfferedTrees.Descriptor bound count Before After)
    (background : GeneratedSourceAverage.Background large level pub fits) (answers : AdaptiveBlocks.Answers Fields) :
    GeneratedBaseSampling.observed large level pub fits
      (fun setup => GeneratedBaseBounds.offeredProgram large level pub fits pubFits nonces coins raw index family
        (GeneratedIdealSetup.roots setup)) background answers =
    observed large level pub pubFits fits nonces coins raw index background answers
      (family (GeneratedSourceExecution.key enough background.1.2.1 background.1.2.2 background.1.1.cells background.1.1.noise).2) := by
  unfold observed GeneratedBaseSampling.observed GeneratedBaseBounds.offeredProgram
  apply congrArg (GeneratedSourceComparison.rawObservation (by omega : 32 ≤ bound))
  apply program_coordinate
  rfl

variable (contexts : Before → Context) (builders : ∀ before, GeneratedSourceExecution.Builder (contexts before))
    (publicPre : Bytecode.CommitmentPool → OracleComp (SharedBaseQueries.RawSpec bound) Before)
    (publicPost : Bytecode.CommitmentPool → SourceExecution.Prior bound Before →
      SourceExecution.Release count GeneralPayload.Payload → OracleComp (SharedBaseQueries.RawSpec bound) After)

/-- The original request-tree draw is retained before lifting. No inverse
of a lifted tree is selected or assumed. -/
def descriptor (publicKey : HonestRequestGame.PublicKey)
    (choice : Option (Fin count × FixedScheduleSimulation.RequestTree)) : CheckedOfferedTrees.Descriptor bound count Before After :=
  (GeneratedClientFamilies.client large contexts builders publicPre publicPost publicKey,
    choice.map (fun pair => (pair.1, FullSourceSimulation.liftTree enough pair.2)))

/-- This exact whole-program experiment is indexed by the original source
offer. Its final result includes the full honest transcript and raw cache. -/
def experiment (permutations : ProbComp (Equiv.Perm KeyMaterial.Cell)) := do
  let background ← GeneratedSourceAverage.backgrounds (count := count) large level pub fits (GeneratedIdealSetup.sample permutations)
  let publicKey := (GeneratedSourceExecution.key enough background.1.2.1 background.1.2.2 background.1.1.cells background.1.1.noise).2
  let choice ← FixedScheduleSimulation.simulator level (List.ofFn (id : Fin count → Fin count)) publicKey
  let answers ← $ᵗ (AdaptiveBlocks.Answers Fields)
  pure (background.1.2.2, observed large level pub pubFits fits nonces coins raw index background answers
    (descriptor large contexts builders publicPre publicPost publicKey choice))

/-- The family-first bounded base experiment and the background-first
original-source-offer experiment have the same complete observation law. -/
theorem experiment_law (permutations : ProbComp (Equiv.Perm KeyMaterial.Cell)) :
    GeneratedBaseBounds.experiment large level pub fits permutations
      (Fintype.mPi (CheckedOfferedTrees.descriptions large level
        (GeneratedClientFamilies.clients large contexts builders publicPre publicPost)))
      (GeneratedBaseBounds.offeredProgram large level pub fits pubFits nonces coins raw index) =ᵈ
    experiment large level pub pubFits fits nonces coins raw index contexts builders publicPre publicPost permutations := by
  have marginal := GeneratedClientFamilies.offered_marginal large contexts builders publicPre publicPost level
    (GeneratedSourceAverage.backgrounds (count := count) large level pub fits (GeneratedIdealSetup.sample permutations))
    (fun background => (GeneratedSourceExecution.key enough background.1.2.1 background.1.2.2
      background.1.1.cells background.1.1.noise).2)
    (fun background description => do
      let answers ← $ᵗ (AdaptiveBlocks.Answers Fields)
      pure (background.1.2.2, observed large level pub pubFits fits nonces coins raw index background answers description))
  refine (law_of_eq ?_).trans marginal
  unfold GeneratedBaseBounds.experiment
  apply bind_congr
  intro family
  apply bind_congr
  intro background
  apply bind_congr
  intro answers
  rw [observed_coordinate]

/-- The numerical base bound now applies directly to that original-offer
experiment, without a conditioned alpha table or a source-win premise. -/
theorem probability_bound (permutations : ProbComp (Equiv.Perm KeyMaterial.Cell))
    (preQueries postQueries : Nat)
    (preBound : ∀ pool, IsTotalQueryBound (publicPre pool) preQueries)
    (postBound : ∀ pool prior released, IsTotalQueryBound (publicPost pool prior released) postQueries) :
    Pr{let result ← experiment large level pub pubFits fits nonces coins raw index contexts builders publicPre publicPost permutations}[
      BaseClassifierOffered.Accepted (by omega) (KeySampling.idealSecrets permutations) result.1 result.2] ≤
    ByteChainSecurity.securityBound (preQueries + postQueries + 34) := by
  rw [← (experiment_law large level pub pubFits fits nonces coins raw index contexts builders publicPre publicPost permutations).prEvent_eq]
  exact GeneratedClientFamilies.offered_bound large contexts builders publicPre publicPost level pub pubFits fits nonces coins raw index
    permutations preQueries postQueries preBound postBound

end PQSBImprove.Security.OfferedPublicMarginal
