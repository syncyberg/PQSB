/- Average the fixed-oracle construction reduction over the faithful
heterogeneous tables and the actual generated key sampler. Both base-game
reductions retain their literal adversary trees and query budgets. No
homogeneous uniform oracle theorem is applied to the embedded tables.

This is the independent full-challenge game with uniform signing nonces.
Actual shared SHA/component-hash challenges, deterministic nonce scans, and
production prequeries are not identified with this experiment. The guarded
source game is unconditioned; a separate event-transfer theorem explicitly
charges bad setup when only a good-setup connection is available. -/
import PQSBImprove.Security.ConcreteSimulation
import PQSBImprove.Security.GuardedSetup
import Introspection.Script.Queries

namespace PQSBImprove.Security.HeterogeneousConstruction
open OracleComp OracleSpec Introspection.Script TypedHashChain Generator
open SourceSimulation FixedQueries HeterogeneousForgery
open scoped ENNReal

abbrev Adversary (Message Nonce : Type) :=
  Introspection.Script.Adversary UpstreamInput Item (Fin 113 → Item)
    Message Nonce Table GeneralPayload.Payload

abbrev Play (Message Nonce : Type) (rounds : Nat) :=
  Tree UpstreamInput Item Message Nonce Table GeneralPayload.Payload ×
    (Message × Nonce → Table) × (Fin rounds → Nonce)

abbrev Result (Message Nonce : Type) (rounds : Nat) :=
  (Tables × ConstructionRequests.Key) × Play Message Nonce rounds

variable {Message Nonce : Type} [Fintype Message] [Fintype Nonce]
  [DecidableEq Message] [DecidableEq Nonce] [SampleableType Nonce]

/-- The same public key controls the randomized adversary. The full table
and nonce draws are retained in the result, including repeated nonces. -/
noncomputable def drawPlay (rounds : Nat) (adversary : Adversary Message Nonce)
    (publicKey : Fin 113 → Item) : ProbComp (Play Message Nonce rounds) := do
  let tree ← adversary publicKey
  let challenge ← $ᵗ (Message × Nonce → Table)
  let nonces ← $ᵗ (Fin rounds → Nonce)
  pure (tree, challenge, nonces)

noncomputable def experiment (permutations : ProbComp (Equiv.Perm KeyMaterial.Cell))
    (rounds : Nat) (adversary : Adversary Message Nonce) : ProbComp (Result Message Nonce rounds) := do
  let setup ← GuardedSetup.keygenExperiment permutations
  let play ← drawPlay rounds adversary setup.2.2
  pure (setup, play)

def Won (permutations : ProbComp (Equiv.Perm KeyMaterial.Cell)) (level : Level)
    {rounds : Nat} (result : Result Message Nonce rounds) : Prop :=
  (CurveForgerBound.construction (KeySampling.idealSecrets permutations) level).wins
    (liftTable result.1.1) result.2.2.1 result.1.2 result.2.2.2 result.2.1

noncomputable def advantage (permutations : ProbComp (Equiv.Perm KeyMaterial.Cell)) (level : Level)
    (rounds : Nat) (adversary : Adversary Message Nonce) : ℝ≥0∞ :=
  Pr{let result ← experiment permutations rounds adversary}[Won permutations level result]

/-- Base adversaries use the identical heterogeneous setup and keygen law.
The sampler is not uniform on the upstream homogeneous oracle space. -/
noncomputable def baseAdvantage (permutations : ProbComp (Equiv.Perm KeyMaterial.Cell))
    (adversary : ChainAdversary 113 11) : ℝ≥0∞ :=
  Pr{let setup ← GuardedSetup.keygenExperiment permutations; let tree ← adversary setup.2.2}[
    Introspection.Malleable.wins (ConstructionRequests.base (KeySampling.idealSecrets permutations))
      (liftTable setup.1) setup.2 tree]

noncomputable def challengeCharge (level : Level) (rounds queries : Nat) : ℝ≥0∞ :=
  (((queries * rounds + rounds * (rounds - 1) / 2 : Nat) : ℝ≥0∞) / Fintype.card Nonce +
    (queries + 1) * ConcreteSimulation.numericAlpha level)

/-- Pointwise fixed-H/key reduction is averaged directly over the actual
setup distribution and randomized adversary. No oracle-distribution or
guard premise is inserted into this theorem. -/
theorem reduction_bound (permutations : ProbComp (Equiv.Perm KeyMaterial.Cell)) (level : Level)
    (rounds queries : Nat) (adversary : Adversary Message Nonce)
    (bounded : ∀ publicKey, ∀ tree ∈ support (adversary publicKey), tree.Within queries) :
    advantage permutations level rounds adversary ≤
      SigningSimulation.factor * baseAdvantage permutations
        ((CurveForgerBound.construction (KeySampling.idealSecrets permutations) level).simReduction
          (CurveForgerBound.simulator level) adversary) +
      baseAdvantage permutations
        ((CurveForgerBound.construction (KeySampling.idealSecrets permutations) level).botReduction adversary) +
      challengeCharge (Nonce := Nonce) level rounds queries := by
  simp only [advantage, experiment, Won, drawPlay, baseAdvantage,
    Construction.simReduction, Construction.botReduction, prEvent_norm]
  refine prEvent_bind_le_combo _ _ _ _ _ _ fun setup _ => ?_
  refine prEvent_bind_le_combo _ _ _ _ _ _ fun tree present => ?_
  exact ConcreteSimulation.fixed_bound (KeySampling.idealSecrets permutations) level rounds queries
    (liftTable setup.1) setup.2 tree (bounded _ tree present)

/-- Literal heterogeneous hash-chain security discharges each base term.
The generated-secret collision term is already zero; the honest-chain
collision terms remain inside securityBound. -/
theorem base_advantage_le (permutations : ProbComp (Equiv.Perm KeyMaterial.Cell))
    (adversary : ChainAdversary 113 11) (queries : Nat)
    (bounded : ∀ publicKey, ∀ tree ∈ support (adversary publicKey), tree.Within queries) :
    baseAdvantage permutations adversary ≤ ByteChainSecurity.securityBound queries := by
  have bound := HeterogeneousSecurity.generated_advantage_le ChainAdapter.allowed permutations
    ChainAdapter.admissible (by decide : 0 < 11) adversary queries bounded
  simpa only [baseAdvantage, GuardedSetup.keygenExperiment, ConstructionRequests.base,
    Introspection.Malleable.HashChain.keygen_eq, HeterogeneousSecurity.game, prEvent_norm,
    ByteChainSecurity.securityBound] using bound

/-- The public simulator makes no direct base-hash queries. Its eleven
legal component requests are retained by the literal reduction. -/
theorem simReduction_within (permutations : ProbComp (Equiv.Perm KeyMaterial.Cell)) (level : Level)
    (adversary : Adversary Message Nonce) (hashQueries : Nat)
    (bounded : ∀ publicKey, ∀ tree ∈ support (adversary publicKey), tree.HashWithin hashQueries) :
    ∀ publicKey, ∀ tree ∈ support
      ((CurveForgerBound.construction (KeySampling.idealSecrets permutations) level).simReduction
        (CurveForgerBound.simulator level) adversary publicKey), tree.Within hashQueries := by
  simpa only [Nat.add_zero] using
    (CurveForgerBound.construction (KeySampling.idealSecrets permutations) level).simReduction_within
      (CurveForgerBound.simulator level) adversary hashQueries 0 bounded (CurveForgerBound.simulator_within level)

omit [SampleableType Nonce] in
theorem botReduction_within (permutations : ProbComp (Equiv.Perm KeyMaterial.Cell)) (level : Level)
    (adversary : Adversary Message Nonce) (hashQueries : Nat)
    (bounded : ∀ publicKey, ∀ tree ∈ support (adversary publicKey), tree.HashWithin hashQueries) :
    ∀ publicKey, ∀ tree ∈ support
      ((CurveForgerBound.construction (KeySampling.idealSecrets permutations) level).botReduction adversary publicKey),
      tree.Within hashQueries :=
  (CurveForgerBound.construction (KeySampling.idealSecrets permutations) level).botReduction_within
    adversary hashQueries bounded

noncomputable def securityBound (level : Level) (rounds queries hashQueries : Nat) : ℝ≥0∞ :=
  SigningSimulation.factor * ByteChainSecurity.securityBound hashQueries +
    ByteChainSecurity.securityBound hashQueries + challengeCharge (Nonce := Nonce) level rounds queries

/-- Unconditional classical security for the intermediate generated-key
game. Challenge queries and base-hash queries have separate, proved costs;
both reductions use at most the adversary's original base-hash budget. -/
theorem advantage_le (permutations : ProbComp (Equiv.Perm KeyMaterial.Cell)) (level : Level)
    (rounds queries hashQueries : Nat) (adversary : Adversary Message Nonce)
    (challengeBound : ∀ publicKey, ∀ tree ∈ support (adversary publicKey), tree.Within queries)
    (hashBound : ∀ publicKey, ∀ tree ∈ support (adversary publicKey), tree.HashWithin hashQueries) :
    advantage permutations level rounds adversary ≤ securityBound (Nonce := Nonce) level rounds queries hashQueries := by
  refine (reduction_bound permutations level rounds queries adversary challengeBound).trans ?_
  unfold securityBound
  gcongr
  · exact base_advantage_le permutations _ hashQueries
      (simReduction_within permutations level adversary hashQueries hashBound)
  · exact base_advantage_le permutations _ hashQueries
      (botReduction_within permutations level adversary hashQueries hashBound)

/-- If a separately supplied event is connected to this same game only on
good setup, charge the unconditional bad-setup mass once. This theorem does
not assert that a raw production event already has the required connection. -/
theorem event_on_guard_le (permutations : ProbComp (Equiv.Perm KeyMaterial.Cell)) (level : Level)
    (rounds queries hashQueries : Nat) (adversary : Adversary Message Nonce)
    (challengeBound : ∀ publicKey, ∀ tree ∈ support (adversary publicKey), tree.Within queries)
    (hashBound : ∀ publicKey, ∀ tree ∈ support (adversary publicKey), tree.HashWithin hashQueries)
    (event : Result Message Nonce rounds → Prop)
    (connected : ∀ result, GuardedSigning.Guard (liftTable result.1.1) result.1.2 →
      event result → Won permutations level result) :
    Pr{let result ← experiment permutations rounds adversary}[event result] ≤
      securityBound (Nonce := Nonce) level rounds queries hashQueries + GeneratedChain.collisionBound := by
  have charge := GuardedSetup.keygen_continuation_charge permutations
    (fun setup => drawPlay rounds adversary setup.2.2) (fun setup play => event (setup, play))
  have charged : Pr{let result ← experiment permutations rounds adversary}[event result] ≤
    Pr{let result ← experiment permutations rounds adversary}[
      GuardedSigning.Guard (liftTable result.1.1) result.1.2 ∧ event result] +
      GeneratedChain.collisionBound := by
    simpa only [experiment, prEvent_norm] using charge
  refine charged.trans (add_le_add ?_ le_rfl)
  exact (prEvent_mono _ _ _ (fun result good => connected result good.1 good.2)).trans
    (advantage_le permutations level rounds queries hashQueries adversary challengeBound hashBound)

end PQSBImprove.Security.HeterogeneousConstruction
