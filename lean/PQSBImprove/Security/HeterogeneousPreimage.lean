/- Per-level second-preimage reduction for the faithful heterogeneous chain.
Honest inputs and every off-level cell are frozen explicitly. The proof uses
the actual typed program log, with the full bounded-byte input domain. -/
import PQSBImprove.Security.TypedOracleProgram
import PQSBImprove.Security.HeterogeneousLink

namespace PQSBImprove.Security.HeterogeneousPreimage
open OracleComp OracleSpec TypedHashChain TypedOracleProgram
open Introspection.Malleable Introspection.Malleable.CommitReveal
open scoped ENNReal

def FixedQuery {N : Nat} (fixed : Tables) (secrets : Fin N → Item) (level : Fin 2)
    (query : Input) : Prop :=
  (sourceOfTyped query).level ≠ level ∨
    sourceOfTyped query ∈ Set.range (fun index => HashChain.honestIn (liftTable fixed) secrets index level)

/-- Both algorithms share the query cache, but every off-level response is
fixed. At the tested level, exactly the honest chain inputs are fixed. -/
noncomputable def frozenCache {N : Nat} (fixed : Tables) (secrets : Fin N → Item)
    (level : Fin 2) : spec.QueryCache := by
  classical
  exact QueryCache.ofFn fun query =>
    if FixedQuery fixed secrets level query then some (answer fixed query) else none

theorem frozenCache_none {N : Nat} (fixed : Tables) (secrets : Fin N → Item)
    (level : Fin 2) (query : Input) :
    frozenCache fixed secrets level query = none ↔ ¬ FixedQuery fixed secrets level query := by
  classical
  simp [frozenCache, QueryCache.ofFn]

theorem complete_fixed {N : Nat} (fixed : Tables) (secrets : Fin N → Item)
    (level : Fin 2) (background : Answers) (query : Input)
    (known : FixedQuery fixed secrets level query) :
    completeTable (frozenCache fixed secrets level) background query = answer fixed query := by
  classical
  simp [completeTable, frozenCache, QueryCache.ofFn, known]

noncomputable def completedOracle {N : Nat} (fixed : Tables) (secrets : Fin N → Item)
    (level : Fin 2) (background : Answers) : UpstreamTable :=
  liftAnswers (completeTable (frozenCache fixed secrets level) background)

theorem completed_off_level {N : Nat} (fixed : Tables) (secrets : Fin N → Item)
    (level : Fin 2) (background : Answers) (query : UpstreamInput)
    (different : query.level ≠ level) :
    completedOracle fixed secrets level background query = liftTable fixed query := by
  change embedAnswer (typedOfSource query)
    (completeTable (frozenCache fixed secrets level) background (typedOfSource query)) = _
  have known : FixedQuery fixed secrets level (typedOfSource query) := by
    left
    simpa only [sourceOfTyped_typedOfSource] using different
  rw [complete_fixed fixed secrets level background (typedOfSource query) known]
  exact congrFun (liftAnswers_answer fixed) query

theorem completed_honest {N : Nat} (fixed : Tables) (secrets : Fin N → Item)
    (level : Fin 2) (background : Answers) (index : Fin N) :
    completedOracle fixed secrets level background
      (HashChain.honestIn (liftTable fixed) secrets index level) =
      liftTable fixed (HashChain.honestIn (liftTable fixed) secrets index level) := by
  let query := HashChain.honestIn (liftTable fixed) secrets index level
  change embedAnswer (typedOfSource query)
    (completeTable (frozenCache fixed secrets level) background (typedOfSource query)) = _
  have known : FixedQuery fixed secrets level (typedOfSource query) := by
    right
    rw [sourceOfTyped_typedOfSource]
    exact ⟨index, rfl⟩
  rw [complete_fixed fixed secrets level background (typedOfSource query) known]
  exact congrFun (liftAnswers_answer fixed) query

/-- The complete public key is unchanged by every fresh completion, so the
adversary can be drawn from the same distribution after fixing this cache. -/
theorem completed_commit {N : Nat} (fixed : Tables) (secrets : Fin N → Item)
    (level : Fin 2) (background : Answers) :
    HashChain.commit (completedOracle fixed secrets level background) secrets =
      HashChain.commit (liftTable fixed) secrets := by
  funext index
  exact HashChain.chainOut_eq_of_agree_fixed
    (completed_off_level fixed secrets level background)
    (completed_honest fixed secrets level background) index 1

/-- Actual fixed honest outputs, with a separate codomain for each level. -/
def honestTargets {N : Nat} (fixed : Tables) (secrets : Fin N → Item) :
    HeterogeneousBounds.Targets N
  | .inl _, index => fixed.1 (secrets index)
  | .inr _, index => fixed.2 (embedMiddle (fixed.1 (secrets index)))

theorem honestTargets_chainOut {N : Nat} (fixed : Tables) (secrets : Fin N → Item)
    (query : Input) (index : Fin N) :
    embedAnswer query (honestTargets fixed secrets query index) =
      HashChain.chainOut (liftTable fixed) secrets index (sourceOfTyped query).level := by
  cases query <;> rfl

def CollisionAt {N : Nat} (fixed : Tables) (secrets : Fin N → Item) (level : Fin 2)
    (query : Input) (background : Answers) : Prop :=
  (sourceOfTyped query).level = level ∧
    HeterogeneousBounds.TargetHit (honestTargets fixed secrets) query background

noncomputable def levelCharge (count : Nat) (level : Fin 2) : ℝ≥0∞ :=
  if level = 0 then count / (2 ^ 256 : ℝ≥0∞) else count / (2 ^ 160 : ℝ≥0∞)

theorem charge_at_query (count : Nat) (query : Input) :
    HeterogeneousBounds.targetCharge count query = levelCharge count (sourceOfTyped query).level := by
  cases query <;> simp [HeterogeneousBounds.targetCharge, levelCharge,
    sourceOfTyped, queryEquiv, HashChain.In.level]

/-- The per-cell bound concerns the true fixed honest targets, not arbitrary
independent substitutes for outputs of the protected chain. -/
theorem collision_resample {N : Nat} (fixed : Tables) (secrets : Fin N → Item)
    (level : Fin 2) (query : Input) (background : Answers) :
    Pr{let value ← $ᵗ (spec query)}[
      CollisionAt fixed secrets level query (Function.update background query value)] ≤
      levelCharge N level := by
  by_cases same : (sourceOfTyped query).level = level
  · have subset := prEvent_mono ($ᵗ (spec query))
      (fun value => CollisionAt fixed secrets level query (Function.update background query value))
      (fun value => HeterogeneousBounds.TargetHit (honestTargets fixed secrets) query
        (Function.update background query value)) (fun _ hit => hit.2)
    exact (subset.trans (HeterogeneousBounds.targetHit_resample (honestTargets fixed secrets) query background)).trans_eq
      ((charge_at_query N query).trans (congrArg (levelCharge N) same))
  · exact (le_of_eq (prEvent_eq_zero_of_forall_not ($ᵗ (spec query))
      (fun value => CollisionAt fixed secrets level query (Function.update background query value))
      (fun _ hit => same hit.1))).trans zero_le

/-- The pinned second-preimage event names the decisive probe, its actual
forward-walk input, and equality to an honest output at the tested level. -/
def SecondPreimage {N t : Nat}
    (allowed : (Fin t → Option (HashChain.Sel N 1)) → Fin t → HashChain.Sel N 1 → Bool)
    (secrets : Fin N → Item) (level : Fin 2) (oracle : UpstreamTable)
    (tree : Tree UpstreamInput Item (HashChain.Sel N 1) (HashChain.Val Item Item) t) : Prop :=
  ∃ (index : Fin N) (depth : Fin 2) (value : HashChain.Val Item Item) (input : UpstreamInput)
    (forward : input.level ≤ level),
    HashChain.probe allowed oracle secrets tree Requests.empty = some ((index, depth), value) ∧
    HashChain.Val.toIn depth value = some input ∧
    HashChain.walkIn oracle input level forward ∉
      Set.range (fun index => HashChain.honestIn oracle secrets index level) ∧
    oracle (HashChain.walkIn oracle input level forward) =
      HashChain.chainOut oracle secrets index level

/-- A real decisive second preimage produces an uncached typed query in the
compiled upstream probe program. Both the original bytes and the typed answer
are preserved by the proven program/log correspondence. -/
theorem secondPreimage_fresh {N t : Nat}
    (allowed : (Fin t → Option (HashChain.Sel N 1)) → Fin t → HashChain.Sel N 1 → Bool)
    (fixed : Tables) (secrets : Fin N → Item) (level : Fin 2) (background : Answers)
    (tree : Tree UpstreamInput Item (HashChain.Sel N 1) (HashChain.Val Item Item) t)
    (event : SecondPreimage allowed secrets level (completedOracle fixed secrets level background) tree) :
    freshBadQuery
      (compile (HashChain.progLevel allowed (liftTable fixed) secrets level tree Requests.empty))
      (frozenCache fixed secrets level) background (CollisionAt fixed secrets level) := by
  obtain ⟨index, depth, value, input, forward, probed, parsed, missing, collision⟩ := event
  let oracle := completedOracle fixed secrets level background
  let query := HashChain.walkIn oracle input level forward
  have offLevel := completed_off_level fixed secrets level background
  have honest := completed_honest fixed secrets level background
  have queryLevel : query.level = level := HashChain.walkIn_level oracle input level forward
  have missingFixed : query ∉
      Set.range (fun index => HashChain.honestIn (liftTable fixed) secrets index level) := by
    rintro ⟨position, equal⟩
    apply missing
    refine ⟨position, ?_⟩
    exact (HashChain.honestIn_eq_of_agree_fixed offLevel honest position level).trans equal
  have logged := HashChain.walkIn_mem_progLevel_log allowed offLevel honest tree Requests.empty
    (fun position selection opening present => by simp [Requests.empty] at present)
    forward probed parsed
  have typedLogged := source_log_mem
    (HashChain.progLevel allowed (liftTable fixed) secrets level tree Requests.empty)
    (completeTable (frozenCache fixed secrets level) background) query logged
  have fresh : frozenCache fixed secrets level (typedOfSource query) = none := by
    apply (frozenCache_none fixed secrets level (typedOfSource query)).mpr
    intro known
    rcases known with different | present
    · exact different (by simpa only [sourceOfTyped_typedOfSource] using queryLevel)
    · exact missingFixed (by simpa only [sourceOfTyped_typedOfSource] using present)
  have typedLevel : (sourceOfTyped (typedOfSource query)).level = level := by
    simpa only [sourceOfTyped_typedOfSource] using queryLevel
  refine ⟨⟨typedOfSource query,
    completeTable (frozenCache fixed secrets level) background (typedOfSource query)⟩,
    typedLogged, fresh, typedLevel, index, ?_⟩
  apply embedAnswer_injective (typedOfSource query)
  rw [honestTargets_chainOut, typedLevel]
  change HashChain.chainOut (liftTable fixed) secrets index level = oracle query
  exact (HashChain.chainOut_eq_of_agree_fixed offLevel honest index level).symm.trans collision.symm

/-- The entire adversary tree is sampled from the actual protected public
key. Its decisive verification query adds one to the adversary's query bound.
The targets are secret-dependent outputs already fixed in the explicit cache. -/
theorem secondPreimage_frozen_le {N t : Nat}
    (allowed : (Fin t → Option (HashChain.Sel N 1)) → Fin t → HashChain.Sel N 1 → Bool)
    (fixed : Tables) (secrets : Fin N → Item) (level : Fin 2)
    (adversary : HeterogeneousForgery.ChainAdversary N t) (queries : Nat)
    (bounded : ∀ publicKey, ∀ tree ∈ support (adversary publicKey), tree.Within queries) :
    Pr{let background ← $ᵗ Answers; let tree ← adversary (HashChain.commit (liftTable fixed) secrets)}[
      SecondPreimage allowed secrets level (completedOracle fixed secrets level background) tree] ≤
      ((queries + 1 : Nat) : ℝ≥0∞) * levelCharge N level := by
  rw [prEvent_bind_map_swap]
  refine prEvent_bind_le (adversary (HashChain.commit (liftTable fixed) secrets)) _ fun tree present => ?_
  have programBound := compile_budget
    (HashChain.progLevel allowed (liftTable fixed) secrets level tree Requests.empty) (queries + 1)
    (HashChain.progLevel_budget allowed (liftTable fixed) secrets level tree Requests.empty queries
      (bounded _ tree present))
  exact (prEvent_mono ($ᵗ Answers)
    (fun background => SecondPreimage allowed secrets level
      (completedOracle fixed secrets level background) tree)
    (fun background => freshBadQuery
      (compile (HashChain.progLevel allowed (liftTable fixed) secrets level tree Requests.empty))
      (frozenCache fixed secrets level) background (CollisionAt fixed secrets level))
    (fun background event => secondPreimage_fresh allowed fixed secrets level background tree event)).trans
      (prEvent_freshBadQuery_le
        (compile (HashChain.progLevel allowed (liftTable fixed) secrets level tree Requests.empty))
        (queries + 1) programBound (frozenCache fixed secrets level)
        (CollisionAt fixed secrets level) (levelCharge N level)
        (collision_resample fixed secrets level))

end PQSBImprove.Security.HeterogeneousPreimage
