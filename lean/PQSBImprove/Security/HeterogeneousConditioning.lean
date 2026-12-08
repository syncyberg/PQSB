/- Two-stage conditioning of the faithful heterogeneous table sampler.
The first split fixes lower levels; only then are the actual honest inputs
selected for the protected cache. This retains secret-dependent targets. -/
import PQSBImprove.Security.HeterogeneousPreimage
import PQSBImprove.Security.DependentMix

namespace PQSBImprove.Security.HeterogeneousConditioning
open OracleComp OracleSpec TypedHashChain TypedOracleProgram HeterogeneousPreimage
open Introspection.Malleable Introspection.Malleable.CommitReveal
open scoped ENNReal

set_option maxRecDepth 4096

/-- The pair representation of a dependent table, without changing answers. -/
def asTables (answers : Answers) : Tables := tablesEquivAnswers.symm answers

@[simp] theorem answer_asTables (answers : Answers) : answer (asTables answers) = answers :=
  tablesEquivAnswers.apply_symm_apply answers

@[simp] theorem lift_asTables (answers : Answers) : liftTable (asTables answers) = liftAnswers answers := by
  rw [← liftAnswers_answer, answer_asTables]

noncomputable def lowerInputs (level : Fin 2) : List Input := by
  classical
  exact (Finset.univ.filter fun query : Input => (sourceOfTyped query).level.val < level.val).toList

@[simp] theorem mem_lowerInputs (level : Fin 2) (query : Input) :
    query ∈ lowerInputs level ↔ (sourceOfTyped query).level.val < level.val := by
  classical
  simp [lowerInputs]

noncomputable def protectedInputs {N : Nat} (pre : Answers) (secrets : Fin N → Item)
    (level : Fin 2) : List Input := by
  classical
  exact (Finset.univ.filter fun query => FixedQuery (asTables pre) secrets level query).toList

@[simp] theorem mem_protectedInputs {N : Nat} (pre : Answers) (secrets : Fin N → Item)
    (level : Fin 2) (query : Input) :
    query ∈ protectedInputs pre secrets level ↔ FixedQuery (asTables pre) secrets level query := by
  classical
  simp [protectedInputs]

/-- The lower-level split fixes the honest input at the tested level. -/
theorem lower_honest {N : Nat} (pre fixed : Answers) (secrets : Fin N → Item)
    (level : Fin 2) (index : Fin N) :
    HashChain.honestIn (liftAnswers (DependentMix.mix (lowerInputs level) pre fixed)) secrets index level =
      HashChain.honestIn (liftAnswers pre) secrets index level := by
  classical
  apply HashChain.honestIn_congr secrets index level
  intro query below
  have selected : typedOfSource query ∈ lowerInputs level := by
    change query.level.val < level.val at below
    simpa only [mem_lowerInputs, sourceOfTyped_typedOfSource] using below
  simp only [liftAnswers, DependentMix.mix, selected, ite_true]

/-- Mixing the independently fixed pieces and the fresh table is exactly
completion of the cache used by the proven second-preimage reduction. -/
theorem mix_eq_complete {N : Nat} (pre fixed fresh : Answers) (secrets : Fin N → Item)
    (level : Fin 2) :
    DependentMix.mix (lowerInputs level) pre
      (DependentMix.mix (protectedInputs pre secrets level) fixed fresh) =
      completeTable
        (frozenCache (asTables (DependentMix.mix (lowerInputs level) pre fixed)) secrets level) fresh := by
  classical
  let combined := DependentMix.mix (lowerInputs level) pre fixed
  have honest : (fun index => HashChain.honestIn (liftTable (asTables combined)) secrets index level) =
      (fun index => HashChain.honestIn (liftTable (asTables pre)) secrets index level) := by
    funext index
    simp only [lift_asTables]
    exact lower_honest pre fixed secrets level index
  have protectedIff : ∀ query, FixedQuery (asTables combined) secrets level query ↔
      FixedQuery (asTables pre) secrets level query := by
    intro query
    simp only [FixedQuery, honest]
  funext query
  by_cases below : (sourceOfTyped query).level.val < level.val
  · have different : (sourceOfTyped query).level ≠ level := by
      intro same
      rw [same] at below
      exact Nat.lt_irrefl _ below
    have known : FixedQuery (asTables pre) secrets level query := Or.inl different
    have knownCombined := (protectedIff query).mpr known
    dsimp only [combined] at knownCombined
    simp only [DependentMix.mix, mem_lowerInputs, below, ite_true,
      completeTable, frozenCache, QueryCache.ofFn, knownCombined, Option.getD_some,
      answer_asTables]
  · by_cases known : FixedQuery (asTables pre) secrets level query
    · have knownCombined := (protectedIff query).mpr known
      dsimp only [combined] at knownCombined
      simp only [DependentMix.mix, mem_lowerInputs, below, ite_false, mem_protectedInputs, known,
        ite_true, completeTable, frozenCache, QueryCache.ofFn, knownCombined,
        Option.getD_some, answer_asTables]
    · have unknownCombined : ¬ FixedQuery (asTables combined) secrets level query :=
        fun member => known ((protectedIff query).mp member)
      dsimp only [combined] at unknownCombined
      simp only [DependentMix.mix, mem_lowerInputs, below, ite_false, mem_protectedInputs, known,
        completeTable, frozenCache, QueryCache.ofFn, unknownCombined, Option.getD_none]

/-- The actual uniform dependent-table experiment obeys the frozen-cache
bound after averaging both conditioning draws. -/
theorem secondPreimage_answers_le {N t : Nat}
    (allowed : (Fin t → Option (HashChain.Sel N 1)) → Fin t → HashChain.Sel N 1 → Bool)
    (secrets : Fin N → Item) (level : Fin 2)
    (adversary : HeterogeneousForgery.ChainAdversary N t) (queries : Nat)
    (bounded : ∀ publicKey, ∀ tree ∈ support (adversary publicKey), tree.Within queries) :
    Pr{let answers ← $ᵗ Answers; let tree ← adversary (HashChain.commit (liftAnswers answers) secrets)}[
      SecondPreimage allowed secrets level (liftAnswers answers) tree] ≤
      ((queries + 1 : Nat) : ℝ≥0∞) * levelCharge N level := by
  classical
  rw [DependentMix.uniform_mix (lowerInputs level)]
  refine prEvent_bind_le _ _ fun pre _ => ?_
  rw [DependentMix.uniform_mix (protectedInputs pre secrets level)]
  refine prEvent_bind_le _ _ fun fixed _ => ?_
  simp only [mix_eq_complete]
  change Pr{let background ← $ᵗ Answers; let tree ← adversary (HashChain.commit
        (completedOracle (asTables (DependentMix.mix (lowerInputs level) pre fixed)) secrets level background) secrets)}[
      SecondPreimage allowed secrets level
        (completedOracle (asTables (DependentMix.mix (lowerInputs level) pre fixed)) secrets level background) tree] ≤ _
  simp only [completed_commit]
  exact secondPreimage_frozen_le allowed _ secrets level adversary queries bounded

private theorem bind_equiv {A B : Type} (left : SampleableType A) (right : SampleableType B)
    (equiv : A ≃ B) (before : A → ProbComp Prop) (after : B → ProbComp Prop)
    (agree : ∀ value, before value = after (equiv value)) :
    prEvent (left.selectElem >>= before) = prEvent (@uniformSample B right >>= after) := by
  have law : equiv <$> left.selectElem =ᵈ @uniformSample B right := mapped_selected left right equiv
  have transferred := (law.bind_left after).prEvent_eq id
  have same : before = fun value => after (equiv value) := funext agree
  rw [same]
  simpa only [bind_map_left, Function.comp_def, id_map] using transferred

/-- The faithful pair of independent SHA256/RIPEMD160 random tables has the
same bound. Neither output width is replaced by the other. -/
theorem secondPreimage_level_le {N t : Nat}
    (allowed : (Fin t → Option (HashChain.Sel N 1)) → Fin t → HashChain.Sel N 1 → Bool)
    (secrets : Fin N → Item) (level : Fin 2)
    (adversary : HeterogeneousForgery.ChainAdversary N t) (queries : Nat)
    (bounded : ∀ publicKey, ∀ tree ∈ support (adversary publicKey), tree.Within queries) :
    Pr{let tables ← idealTables; let tree ← adversary (HashChain.commit (liftTable tables) secrets)}[
      SecondPreimage allowed secrets level (liftTable tables) tree] ≤
      ((queries + 1 : Nat) : ℝ≥0∞) * levelCharge N level := by
  have equal : Pr{let tables ← idealTables; let tree ← adversary (HashChain.commit (liftTable tables) secrets)}[
      SecondPreimage allowed secrets level (liftTable tables) tree] =
      Pr{let answers ← $ᵗ Answers; let tree ← adversary (HashChain.commit (liftAnswers answers) secrets)}[
        SecondPreimage allowed secrets level (liftAnswers answers) tree] := by
    apply bind_equiv tableSampler _ tablesEquivAnswers
    intro tables
    change (fun tree => SecondPreimage allowed secrets level (liftTable tables) tree) <$>
        adversary (HashChain.commit (liftTable tables) secrets) =
      (fun tree => SecondPreimage allowed secrets level (liftAnswers (answer tables)) tree) <$>
        adversary (HashChain.commit (liftAnswers (answer tables)) secrets)
    rw [liftAnswers_answer]
  rw [equal]
  exact secondPreimage_answers_le allowed secrets level adversary queries bounded

end PQSBImprove.Security.HeterogeneousConditioning
