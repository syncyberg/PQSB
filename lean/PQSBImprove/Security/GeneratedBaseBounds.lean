/- Numeric instrumented base bounds in the original canonical background.
The descriptor family is sampled independently before setup and tables.
Actual generated roots, alpha-dependent public pools and complete stateful
observations are retained by the exact sampling law. -/
import PQSBImprove.Security.GeneratedBaseSampling
import PQSBImprove.Security.CheckedIdleTrees

noncomputable section
namespace PQSBImprove.Security.GeneratedBaseBounds
open OracleComp OracleSpec Selection Segwit Transaction Sighash CanonicalFields
open TypedHashChain ByteDoubleHash ByteOracleDomains Generator
open Introspection.Malleable
open scoped ENNReal

variable {bound count : Nat} {Before After Result Family : Type}
    (large : 4000000 ≤ bound) (level : SourceSimulation.Level) (pub : Bytes)
    (fits : ∀ pool, blockBound pool (55 + level.val) pub ≤ bound)

def experiment (permutations : ProbComp (Equiv.Perm KeyMaterial.Cell))
    (families : ProbComp Family)
    (program : Family → (Fin 113 → Item) → (Input bound → Terminal) → OracleComp (byteSpec bound) Result) := do
  let family ← families
  let background ← GeneratedSourceAverage.backgrounds (count := 0) large level pub fits
    (GeneratedIdealSetup.sample permutations)
  let answers ← $ᵗ (AdaptiveBlocks.Answers Fields)
  pure (background.1.2.2, GeneratedBaseSampling.observed large level pub fits
    (fun setup => program family (GeneratedIdealSetup.roots setup)) background answers)

theorem experiment_law (permutations : ProbComp (Equiv.Perm KeyMaterial.Cell))
    (families : ProbComp Family)
    (program : Family → (Fin 113 → Item) → (Input bound → Terminal) → OracleComp (byteSpec bound) Result) :
    experiment large level pub fits permutations families program =ᵈ
      (do let terminal ← $ᵗ (Input bound → Terminal)
          let roots ← KeySampling.idealSecrets permutations
          let family ← families
          let result ← RawTableReduction.independent (by omega) (program family roots terminal)
          pure (terminal, result)) :=
  GeneratedBaseSampling.family_law large level pub fits permutations families program

variable (pubFits : pub.length ≤ 75) (nonces : Fin count → SourceByteBounds.Nonce)
    (coins : UtxoSet) (raw : After → Bytes) (index : After → Nat)

def offeredProgram
    (family : HonestRequestGame.PublicKey → CheckedOfferedTrees.Descriptor bound count Before After)
    (roots : Fin 113 → Item) (terminal : Input bound → Terminal) :=
  OracleScript.compile terminal (HonestRequestGame.program (Nat.le_trans (by decide : 520 ≤ 4000000) large)
    terminal roots (fun publicKey => CheckedOfferedTrees.instrumented large level pub pubFits
      (fun publicKey => fits (FullChallengeProgram.publicPool publicKey)) nonces coins raw index
      terminal publicKey (family publicKey)) Requests.empty)

def idleProgram
    (family : HonestRequestGame.PublicKey → CheckedOfferedTrees.Client bound count Before After)
    (roots : Fin 113 → Item) (terminal : Input bound → Terminal) :=
  OracleScript.compile terminal (HonestRequestGame.program (Nat.le_trans (by decide : 520 ≤ 4000000) large)
    terminal roots (fun publicKey => CheckedIdleTrees.instrumented large (55 + level.val) pub pubFits
      fits nonces coins raw index terminal publicKey (family publicKey)) Requests.empty)

/-- The public descriptor sampler, source parameters and full canonical
background are exactly those of the later source-event comparison. -/
theorem offered_bound (permutations : ProbComp (Equiv.Perm KeyMaterial.Cell))
    (clients : HonestRequestGame.PublicKey → ProbComp (CheckedOfferedTrees.Client bound count Before After))
    (preQueries postQueries : Nat)
    (preBound : ∀ publicKey client, client ∈ support (clients publicKey) → IsTotalQueryBound client.pre preQueries)
    (postBound : ∀ publicKey client, client ∈ support (clients publicKey) →
      ∀ prior released, IsTotalQueryBound (client.post prior released) postQueries) :
    Pr{let result ← experiment large level pub fits permutations
        (Fintype.mPi (CheckedOfferedTrees.descriptions large level clients))
        (offeredProgram large level pub fits pubFits nonces coins raw index)}[
      BaseClassifierOffered.Accepted (by omega) (KeySampling.idealSecrets permutations) result.1 result.2] ≤
      ByteChainSecurity.securityBound (preQueries + postQueries + 34) := by
  rw [(experiment_law large level pub fits permutations
    (Fintype.mPi (CheckedOfferedTrees.descriptions large level clients))
    (offeredProgram large level pub fits pubFits nonces coins raw index)).prEvent_eq]
  simpa only [offeredProgram, prEvent_norm] using
    CheckedOfferedTrees.advantage_le large level pub pubFits
      (fun publicKey => fits (FullChallengeProgram.publicPool publicKey)) nonces coins raw index
      permutations clients preQueries postQueries preBound postBound

/-- The no-release game is bounded without an exhaustion multiplier or a
conditioning factor for its generated public pool. -/
theorem idle_bound (permutations : ProbComp (Equiv.Perm KeyMaterial.Cell))
    (clients : HonestRequestGame.PublicKey → ProbComp (CheckedOfferedTrees.Client bound count Before After))
    (preQueries postQueries : Nat)
    (preBound : ∀ publicKey client, client ∈ support (clients publicKey) → IsTotalQueryBound client.pre preQueries)
    (postBound : ∀ publicKey client, client ∈ support (clients publicKey) →
      ∀ prior, IsTotalQueryBound (client.post prior none) postQueries) :
    Pr{let result ← experiment large level pub fits permutations (Fintype.mPi clients)
        (idleProgram large level pub fits pubFits nonces coins raw index)}[
      BaseClassifierOffered.Accepted (by omega) (KeySampling.idealSecrets permutations) result.1 result.2] ≤
      ByteChainSecurity.securityBound (preQueries + postQueries + 23) := by
  rw [(experiment_law large level pub fits permutations (Fintype.mPi clients)
    (idleProgram large level pub fits pubFits nonces coins raw index)).prEvent_eq]
  simpa only [idleProgram, prEvent_norm] using
    CheckedIdleTrees.advantage_le large (55 + level.val) pub pubFits fits nonces coins raw index
      permutations clients preQueries postQueries preBound postBound

end PQSBImprove.Security.GeneratedBaseBounds
