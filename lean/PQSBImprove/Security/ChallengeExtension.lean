/- Independent challenge extension for the literal upstream simulation
interface. The full challenge is a product of the source challenge and an
independent uniform alternative table. Search ignores the alternatives;
the checker and every output event may inspect the entire full challenge.
All component requests and direct hash-query budgets are preserved.

This is an intermediate independent-full-table experiment. It does not
identify shared SHA outputs, adaptive contexts, or previously observed
alternative answers with independent uniform coordinates. -/
import PQSBImprove.Security.GeneralPayload
import PQSBImprove.Security.FixedQueries

namespace PQSBImprove.Security.ChallengeExtension
open OracleComp OracleSpec Introspection.Script Introspection.Malleable
open scoped ENNReal

section Generic
variable {X V K P N S W G Full Extra : Type} {count : Nat}

def extend (source : Construction X V K P N S count W G) (split : Full ≃ Extra × W)
    (checker : P → Full → G → Bool) : Construction X V K P N S count Full G where
  base := source.base
  search := fun oracle key full => source.search oracle key (split full).2
  baseOf := source.baseOf
  check := checker
  search_sign := fun oracle key _full payload returned => source.search_sign oracle key _ payload returned

def joinOutput (split : Full ≃ Extra × W) (extra : Extra) (result : G × W) : G × Full :=
  (result.1, split.symm (extra, result.2))

/-- Extra private coins are drawn independently before the original request
tree. Only its final challenge is enlarged; oracle replies are untouched. -/
noncomputable def extendSimulator [SampleableType Extra] (split : Full ≃ Extra × W)
    (simulator : Simulator X V P N S count G W) : Simulator X V P N S count G Full :=
  fun publicKey => do
    let extra ← $ᵗ Extra
    GeneralPayload.mapTree (joinOutput split extra) <$> simulator publicKey

theorem extend_base (source : Construction X V K P N S count W G) (split : Full ≃ Extra × W)
    (checker : P → Full → G → Bool) : (extend source split checker).base = source.base := rfl

theorem extend_full (source : Construction X V K P N S count W G) (split : Full ≃ Extra × W)
    (checker : P → Full → G → Bool) (payload : G) :
    (extend source split checker).full payload = source.full payload := rfl

theorem extend_simOut (source : Construction X V K P N S count W G) (split : Full ≃ Extra × W)
    (checker : P → Full → G → Bool) (oracle : X → V) (key : K) (extra : Extra)
    (tree : SimTree X V N S count (G × W)) :
    (extend source split checker).simOut oracle key (GeneralPayload.mapTree (joinOutput split extra) tree) =
      (source.simOut oracle key tree).map (joinOutput split extra) := by
  simp only [Construction.simOut, extend, GeneralPayload.mapTree_run, Option.map_map]
  rfl

private theorem option_map_event {A B : Type} (transform : A → B) (value : Option A) (event : Set B) :
    (∃ output ∈ value.map transform, output ∈ event) ↔ ∃ output ∈ value, transform output ∈ event := by
  cases value <;> simp

theorem simulator_event [SampleableType Extra] (source : Construction X V K P N S count W G)
    (split : Full ≃ Extra × W) (checker : P → Full → G → Bool)
    (simulator : Simulator X V P N S count G W) (oracle : X → V) (key : K) (event : Set (G × Full)) :
    Pr{let tree ← extendSimulator split simulator (source.base.pk key)}[
      ∃ output ∈ (extend source split checker).simOut oracle key tree, output ∈ event] =
      Pr{let extra ← $ᵗ Extra; let tree ← simulator (source.base.pk key)}[
        ∃ output ∈ source.simOut oracle key tree, joinOutput split extra output ∈ event] := by
  simp only [extendSimulator, prEvent_norm, extend_simOut, option_map_event]

theorem full_uniform [SampleableType Extra] [SampleableType W] [SampleableType Full]
    (split : Full ≃ Extra × W) (event : Full → Prop) :
    Pr{let full ← $ᵗ Full}[event full] =
      Pr{let extra ← $ᵗ Extra; let words ← $ᵗ W}[event (split.symm (extra, words))] :=
  (SampleableType.prEvent_uniformSample_pair_of_bijective
    (g := fun extra words => split.symm (extra, words)) split.symm.bijective event).symm

theorem full_search_event [SampleableType Extra] [SampleableType W] [SampleableType Full]
    (source : Construction X V K P N S count W G) (split : Full ≃ Extra × W)
    (checker : P → Full → G → Bool) (oracle : X → V) (key : K) (event : Set (G × Full)) :
    Pr{let full ← $ᵗ Full}[
      ∃ payload, (extend source split checker).search oracle key full = some payload ∧ (payload, full) ∈ event] =
      Pr{let extra ← $ᵗ Extra; let words ← $ᵗ W}[
        ∃ payload, source.search oracle key words = some payload ∧ joinOutput split extra (payload, words) ∈ event] := by
  rw [full_uniform split]
  simp only [extend, Equiv.apply_symm_apply, joinOutput]

theorem full_success [SampleableType Extra] [SampleableType W] [SampleableType Full]
    (source : Construction X V K P N S count W G) (split : Full ≃ Extra × W)
    (checker : P → Full → G → Bool) (oracle : X → V) (key : K) :
    Pr{let full ← $ᵗ Full}[((extend source split checker).search oracle key full).isSome] =
      Pr{let words ← $ᵗ W}[(source.search oracle key words).isSome] := by
  rw [full_uniform split]
  simp only [extend, Equiv.apply_symm_apply]
  exact prEvent_bind_const ($ᵗ Extra) ((fun words => (source.search oracle key words).isSome = true) <$> ($ᵗ W))

private theorem average_bound {Index : Type} [Fintype Index] (draw : ProbComp Index)
    (left right : Index → ProbComp Prop) (factor : ℝ≥0∞)
    (bounded : ∀ index, prEvent (left index) ≤ factor * prEvent (right index)) :
    prEvent (draw >>= left) ≤ factor * prEvent (draw >>= right) := by
  rw [prEvent_bind_eq_tsum_prEvent, prEvent_bind_eq_tsum_prEvent, tsum_fintype, tsum_fintype, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro index _
  calc
    _ ≤ Pr{let value ← draw}[value = index] * (factor * prEvent (right index)) :=
      mul_le_mul_of_nonneg_left (bounded index) zero_le
    _ = _ := by ring

/-- Independent challenge coordinates cost no additional simulation loss.
The event may inspect every coordinate and the entire original payload. -/
theorem extended_simulatable [Fintype Extra] [SampleableType Extra] [SampleableType W] [SampleableType Full]
    (source : Construction X V K P N S count W G) (split : Full ≃ Extra × W)
    (checker : P → Full → G → Bool) (simulator : Simulator X V P N S count G W)
    (factor : ℝ≥0∞) (simulated : source.Simulatable simulator factor) :
    (extend source split checker).Simulatable (extendSimulator split simulator) factor := by
  refine ⟨?_, ?_⟩
  · intro oracle key tree member
    obtain ⟨extra, _, member⟩ := mem_support_bind_peel ($ᵗ Extra) _ member
    simp only [support_map, Set.mem_image] at member
    obtain ⟨original, present, rfl⟩ := member
    obtain ⟨payload, words, ran⟩ := simulated.requests oracle key original present
    refine ⟨payload, split.symm (extra, words), ?_⟩
    rw [show (extend source split checker).base = source.base from rfl,
      GeneralPayload.mapTree_run, ran]
    rfl
  · intro oracle key event
    rw [full_search_event, full_success]
    change _ ≤ factor * _ * Pr{let tree ← extendSimulator split simulator (source.base.pk key)}[
      ∃ output ∈ (extend source split checker).simOut oracle key tree, output ∈ event]
    rw [simulator_event]
    apply average_bound ($ᵗ Extra)
    intro extra
    exact simulated.dominates oracle key {result | joinOutput split extra result ∈ event}

theorem extended_within [SampleableType Extra] (split : Full ≃ Extra × W)
    (simulator : Simulator X V P N S count G W) (publicKey : P) (queries : Nat)
    (bounded : ∀ tree ∈ support (simulator publicKey), tree.Within queries)
    (tree : SimTree X V N S count (G × Full))
    (present : tree ∈ support (extendSimulator split simulator publicKey)) : tree.Within queries := by
  obtain ⟨extra, _, member⟩ := mem_support_bind_peel ($ᵗ Extra) _ present
  simp only [support_map, Set.mem_image] at member
  obtain ⟨original, member, rfl⟩ := member
  exact GeneralPayload.mapTree_within _ original queries (bounded original member)

end Generic

section FixedTable
variable {X V K P N S G : Type} {count : Nat}

def construction (source : Construction X V K P N S count FixedQueries.AllWords G)
    (checker : P → FixedQueries.Table → G → Bool) :
    Construction X V K P N S count FixedQueries.Table G :=
  extend source (FixedQueries.tableEquiv Curve.DigestSampling.Word) checker

noncomputable def simulator (source : Simulator X V P N S count G FixedQueries.AllWords) :
    Simulator X V P N S count G FixedQueries.Table :=
  extendSimulator (FixedQueries.tableEquiv Curve.DigestSampling.Word) source

theorem construction_base (source : Construction X V K P N S count FixedQueries.AllWords G)
    (checker : P → FixedQueries.Table → G → Bool) :
    (construction source checker).base = source.base :=
  extend_base source (FixedQueries.tableEquiv Curve.DigestSampling.Word) checker

theorem construction_baseOf (source : Construction X V K P N S count FixedQueries.AllWords G)
    (checker : P → FixedQueries.Table → G → Bool) :
    (construction source checker).baseOf = source.baseOf := rfl

theorem construction_full (source : Construction X V K P N S count FixedQueries.AllWords G)
    (checker : P → FixedQueries.Table → G → Bool) (payload : G) :
    (construction source checker).full payload = source.full payload :=
  extend_full source (FixedQueries.tableEquiv Curve.DigestSampling.Word) checker payload

theorem construction_check (source : Construction X V K P N S count FixedQueries.AllWords G)
    (checker : P → FixedQueries.Table → G → Bool) : (construction source checker).check = checker := rfl

theorem joinOutput_table (extra : FixedQueries.AlternativeWords) (result : G × FixedQueries.AllWords) :
    joinOutput (FixedQueries.tableEquiv Curve.DigestSampling.Word) extra result =
      (result.1, FixedQueries.combine extra result.2) := rfl

theorem construction_search (source : Construction X V K P N S count FixedQueries.AllWords G)
    (checker : P → FixedQueries.Table → G → Bool) (oracle : X → V) (key : K) (table : FixedQueries.Table) :
    (construction source checker).search oracle key table = source.search oracle key (FixedQueries.allAnswers table) := rfl

theorem simulatable (source : Construction X V K P N S count FixedQueries.AllWords G)
    (checker : P → FixedQueries.Table → G → Bool) (sim : Simulator X V P N S count G FixedQueries.AllWords)
    (factor : ℝ≥0∞) (simulated : source.Simulatable sim factor) :
    (construction source checker).Simulatable (simulator sim) factor :=
  extended_simulatable source (FixedQueries.tableEquiv Curve.DigestSampling.Word) checker sim factor simulated

theorem simulator_within (source : Simulator X V P N S count G FixedQueries.AllWords)
    (publicKey : P) (queries : Nat) (bounded : ∀ tree ∈ support (source publicKey), tree.Within queries)
    (tree : SimTree X V N S count (G × FixedQueries.Table))
    (present : tree ∈ support (simulator source publicKey)) : tree.Within queries :=
  extended_within (FixedQueries.tableEquiv Curve.DigestSampling.Word) source publicKey queries bounded tree present

end FixedTable
end PQSBImprove.Security.ChallengeExtension
