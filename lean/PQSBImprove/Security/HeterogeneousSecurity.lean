/- Classical malleability-game security under faithful independent random
SHA256 and RIPEMD160 tables. This uses the pinned scheme and adversary tree
literally; it does not identify concrete hashes with random oracles. -/
import PQSBImprove.Security.HeterogeneousConditioning
import PQSBImprove.Security.GeneratedChain

namespace PQSBImprove.Security.HeterogeneousSecurity
open OracleComp OracleSpec TypedHashChain TypedOracleProgram HeterogeneousForgery
open HeterogeneousLink HeterogeneousPreimage HeterogeneousConditioning
open Introspection.Malleable Introspection.Malleable.CommitReveal
open scoped ENNReal

abbrev GameResult (N t : Nat) :=
  Tables × (Fin N → Item) × Tree UpstreamInput Item (HashChain.Sel N 1) (HashChain.Val Item Item) t

/-- One actual public key controls both the adversary distribution and all
subsequent literal scheme interactions. -/
noncomputable def game {N t : Nat} (secretSampler : ProbComp (Fin N → Item))
    (adversary : ChainAdversary N t) : ProbComp (GameResult N t) := do
  let tables ← idealTables
  let secrets ← secretSampler
  let tree ← adversary (HashChain.commit (liftTable tables) secrets)
  pure (tables, secrets, tree)

theorem prEvent_game {N t : Nat} (secretSampler : ProbComp (Fin N → Item))
    (adversary : ChainAdversary N t)
    (event : UpstreamTable → (Fin N → Item) →
      Tree UpstreamInput Item (HashChain.Sel N 1) (HashChain.Val Item Item) t → Prop) :
    Pr{let result ← game secretSampler adversary}[event (liftTable result.1) result.2.1 result.2.2] =
      Pr{let tables ← idealTables; let secrets ← secretSampler; let tree ← adversary (HashChain.commit (liftTable tables) secrets)}[
        event (liftTable tables) secrets tree] := by
  simp only [game, prEvent_norm]

noncomputable def attackBound (count queries : Nat) (epsilon : ℝ≥0∞) : ℝ≥0∞ :=
  ((queries + 1 : Nat) : ℝ≥0∞) * count *
    (epsilon + 2 * (2 ^ 256 : ℝ≥0∞)⁻¹ + (2 ^ 160 : ℝ≥0∞)⁻¹)

/-- Literal upstream winning runs with distinct secrets and honest chains
are covered by the three proven heterogeneous reductions. -/
theorem advantage_distinct_le {N t : Nat}
    (allowed : (Fin t → Option (HashChain.Sel N 1)) → Fin t → HashChain.Sel N 1 → Bool)
    (secretSampler : ProbComp (Fin N → Item))
    (admissible : (Fin t → HashChain.Sel N 1) → Bool) (positive : 0 < t)
    (epsilon : ℝ≥0∞) (guessing : GuessBound secretSampler epsilon)
    (adversary : ChainAdversary N t) (queries : Nat)
    (bounded : ∀ publicKey, ∀ tree ∈ support (adversary publicKey), tree.Within queries) :
    Pr{let result ← game secretSampler adversary}[
      wins (HashChain.scheme secretSampler allowed admissible positive)
        (liftTable result.1) (result.2.1, HashChain.commit (liftTable result.1) result.2.1) result.2.2 ∧
      Function.Injective result.2.1 ∧ HashChain.ChainDistinct (liftTable result.1) result.2.1] ≤
      attackBound N queries epsilon := by
  classical
  let root : Fin N → UpstreamTable → (Fin N → Item) →
      Tree UpstreamInput Item (HashChain.Sel N 1) (HashChain.Val Item Item) t → Prop :=
    fun index oracle secrets tree => Function.Injective secrets ∧
      HashChain.NotReqLe allowed oracle secrets index 0 tree Requests.empty ∧
      HashChain.honestIn oracle secrets index 0 ∈ HashChain.trace allowed oracle secrets tree Requests.empty
  let link : Fin N → UpstreamTable → (Fin N → Item) →
      Tree UpstreamInput Item (HashChain.Sel N 1) (HashChain.Val Item Item) t → Prop :=
    fun index oracle secrets tree => Function.Injective secrets ∧ LinkHit allowed secrets index oracle tree
  let preimage : Fin 2 → UpstreamTable → (Fin N → Item) →
      Tree UpstreamInput Item (HashChain.Sel N 1) (HashChain.Val Item Item) t → Prop :=
    fun level oracle secrets tree => SecondPreimage allowed secrets level oracle tree
  have rootBound : ∀ index, Pr{let result ← game secretSampler adversary}[
      root index (liftTable result.1) result.2.1 result.2.2] ≤
      ((queries + 1 : Nat) : ℝ≥0∞) * epsilon := by
    intro index
    rw [prEvent_game]
    exact hitRoot_le allowed secretSampler epsilon guessing adversary queries bounded index
  have linkBound : ∀ index, Pr{let result ← game secretSampler adversary}[
      link index (liftTable result.1) result.2.1 result.2.2] ≤
      ((queries + 1 : Nat) : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ := by
    intro index
    rw [prEvent_game, prEvent_bind_bind_swap]
    refine prEvent_bind_le secretSampler _ fun secrets _ => ?_
    by_cases distinct : Function.Injective secrets
    · refine (prEvent_bind_mono idealTables _ _ fun tables _ =>
        prEvent_mono _ _ _ fun tree event => event.2).trans
        (hitLink_le allowed secrets distinct adversary queries bounded index)
    · refine prEvent_bind_le idealTables _ fun tables _ => ?_
      exact (le_of_eq (prEvent_eq_zero_of_forall_not _ _ fun tree event => distinct event.1)).trans zero_le
  have preimageBound : ∀ level, Pr{let result ← game secretSampler adversary}[
      preimage level (liftTable result.1) result.2.1 result.2.2] ≤
      ((queries + 1 : Nat) : ℝ≥0∞) * levelCharge N level := by
    intro level
    rw [prEvent_game, prEvent_bind_bind_swap]
    exact prEvent_bind_le secretSampler _ fun secrets _ =>
      secondPreimage_level_le allowed secrets level adversary queries bounded
  calc _ ≤ Pr{let result ← game secretSampler adversary}[
      (∃ level, preimage level (liftTable result.1) result.2.1 result.2.2) ∨
      (∃ index, root index (liftTable result.1) result.2.1 result.2.2) ∨
      (∃ index, link index (liftTable result.1) result.2.1 result.2.2)] := by
        refine prEvent_mono _ _ _ fun result ⟨won, distinct, chains⟩ => ?_
        rcases HashChain.win_cases allowed secretSampler admissible positive
          (liftTable result.1) result.2.1 result.2.2 chains won with
          ⟨level, rest⟩ | ⟨index, hidden, hit⟩ | ⟨index, level, hidden, missing, hit⟩
        · exact Or.inl ⟨level, rest⟩
        · exact Or.inr (Or.inl ⟨index, distinct, hidden, hit⟩)
        · have only : level = 0 := Subsingleton.elim _ _
          subst level
          exact Or.inr (Or.inr ⟨index, distinct, chains, hidden, missing, hit⟩)
    _ ≤ (∑ level : Fin 2, Pr{let result ← game secretSampler adversary}[
        preimage level (liftTable result.1) result.2.1 result.2.2]) +
      ((∑ index : Fin N, Pr{let result ← game secretSampler adversary}[
        root index (liftTable result.1) result.2.1 result.2.2]) +
       (∑ index : Fin N, Pr{let result ← game secretSampler adversary}[
        link index (liftTable result.1) result.2.1 result.2.2])) :=
      (prEvent_or_le _ _ _).trans
        (add_le_add (prEvent_exists_le _ _)
          ((prEvent_or_le _ _ _).trans (add_le_add (prEvent_exists_le _ _) (prEvent_exists_le _ _))))
    _ ≤ (∑ level : Fin 2, ((queries + 1 : Nat) : ℝ≥0∞) * levelCharge N level) +
      ((∑ _index : Fin N, ((queries + 1 : Nat) : ℝ≥0∞) * epsilon) +
       (∑ _index : Fin N, ((queries + 1 : Nat) : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹)) :=
      add_le_add (Finset.sum_le_sum fun level _ => preimageBound level)
        (add_le_add (Finset.sum_le_sum fun index _ => rootBound index)
          (Finset.sum_le_sum fun index _ => linkBound index))
    _ = attackBound N queries epsilon := by
      have distinctLevels : (1 : Fin 2) ≠ 0 := by decide
      simp only [Fin.sum_univ_two, levelCharge, ite_true,
        distinctLevels, ite_false, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, div_eq_mul_inv, attackBound]
      ring

/-- Every possible experiment result retains a supported secret vector. -/
theorem game_secret_support {N t : Nat} (secretSampler : ProbComp (Fin N → Item))
    (adversary : ChainAdversary N t) (result : GameResult N t)
    (present : result ∈ support (game secretSampler adversary)) :
    result.2.1 ∈ support secretSampler := by
  obtain ⟨tables, _, afterTables⟩ := mem_support_bind_peel idealTables _ present
  obtain ⟨secrets, supported, afterSecrets⟩ := mem_support_bind_peel secretSampler _ afterTables
  obtain ⟨tree, _, afterTree⟩ := mem_support_bind_peel
    (adversary (HashChain.commit (liftTable tables) secrets)) _ afterSecrets
  have same := eq_of_mem_support_pure (tables, secrets, tree) afterTree
  simpa only [same] using supported

/-- Unconditional generated-key classical game bound. Duplicate secrets have
probability zero by construction; honest-chain collisions remain explicitly
charged. The independent ideal hash tables are a cryptographic idealization. -/
theorem generated_advantage_le {t : Nat}
    (allowed : (Fin t → Option (HashChain.Sel 113 1)) → Fin t → HashChain.Sel 113 1 → Bool)
    (permutations : ProbComp (Equiv.Perm Generator.KeyMaterial.Cell))
    (admissible : (Fin t → HashChain.Sel 113 1) → Bool) (positive : 0 < t)
    (adversary : ChainAdversary 113 t) (queries : Nat)
    (bounded : ∀ publicKey, ∀ tree ∈ support (adversary publicKey), tree.Within queries) :
    Pr{let result ← game (KeySampling.idealSecrets permutations) adversary}[
      wins (HashChain.scheme (KeySampling.idealSecrets permutations) allowed admissible positive)
        (liftTable result.1) (result.2.1, HashChain.commit (liftTable result.1) result.2.1) result.2.2] ≤
      attackBound 113 queries (Generator.KeyMaterial.spread : ℝ≥0∞)⁻¹ + GeneratedChain.collisionBound := by
  classical
  let secretSampler := KeySampling.idealSecrets permutations
  let won : GameResult 113 t → Prop := fun result =>
    wins (HashChain.scheme secretSampler allowed admissible positive)
      (liftTable result.1) (result.2.1, HashChain.commit (liftTable result.1) result.2.1) result.2.2
  let good : GameResult 113 t → Prop := fun result =>
    won result ∧ Function.Injective result.2.1 ∧ HashChain.ChainDistinct (liftTable result.1) result.2.1
  let bad : GameResult 113 t → Prop := fun result =>
    ¬ HashChain.ChainDistinct (liftTable result.1) result.2.1
  have included : Pr{let result ← game secretSampler adversary}[won result] ≤
      Pr{let result ← game secretSampler adversary}[good result ∨ bad result] := by
    refine prEvent_mono_of_support _ _ _ fun result present accepted => ?_
    by_cases chains : HashChain.ChainDistinct (liftTable result.1) result.2.1
    · exact Or.inl ⟨accepted, KeySampling.idealSecrets_injective permutations result.2.1
        (game_secret_support secretSampler adversary result present), chains⟩
    · exact Or.inr chains
  have honestBad : Pr{let result ← game secretSampler adversary}[bad result] ≤ GeneratedChain.collisionBound := by
    change Pr{let result ← game secretSampler adversary}[
      ¬ HashChain.ChainDistinct (liftTable result.1) result.2.1] ≤ _
    rw [prEvent_game secretSampler adversary (fun oracle secrets _ => ¬ HashChain.ChainDistinct oracle secrets)]
    have forget : Pr{let tables ← idealTables; let secrets ← secretSampler; let _tree ← adversary (HashChain.commit (liftTable tables) secrets)}[
        ¬ HashChain.ChainDistinct (liftTable tables) secrets] =
        Pr{let tables ← idealTables; let secrets ← secretSampler}[
          ¬ HashChain.ChainDistinct (liftTable tables) secrets] := by
      apply prEvent_bind_congr' idealTables
      intro tables
      simp only [← bind_pure_comp]
      apply prEvent_bind_congr' secretSampler
      intro secrets
      simpa only [← bind_pure_comp] using
        (OracleComp.prEvent_bind_const
          (adversary (HashChain.commit (liftTable tables) secrets))
          (pure (¬ HashChain.ChainDistinct (liftTable tables) secrets)))
    rw [forget, prEvent_bind_map_swap]
    exact GeneratedChain.generated_chain_collision permutations
  exact included.trans ((prEvent_or_le _ _ _).trans
    (add_le_add
      (advantage_distinct_le allowed secretSampler admissible positive _
        (KeySampling.idealSecrets_guessBound permutations) adversary queries bounded)
      honestBad))

end PQSBImprove.Security.HeterogeneousSecurity
