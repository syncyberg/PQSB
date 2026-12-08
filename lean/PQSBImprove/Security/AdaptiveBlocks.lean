/- Adaptive fresh-query bounds for an ideal oracle returning all nine ALL
words at once. A complete alternative table and the counting parameters are
fixed before the independent ALL-block table is sampled. Alternatives may be
arbitrarily correlated across keys. Initial cached blocks are retained.

This is a block-query experiment. It does not simulate a client that queries
individual digest bytes, prove freshness after adaptive prior disclosure,
identify component hashes with this same oracle, or assert concrete SHA256d
uniformity. Equality of ALL preimage blocks alone does not identify all
alternative queries; actual context quotienting requires another argument.
The pointwise event bound comes from the actual curve-counting theorems,
including the scalar-reduction error. -/
module
public import PQSBImprove.Security.FixedQueries
public import VCVio.OracleComp.QueryTracking.RandomOracle.FreshQuery
public import VCVio.OracleComp.Constructions.SampleableType.Measure

@[expose] public section
namespace PQSBImprove.Security.AdaptiveBlocks
open OracleComp OracleSpec Finset Curve.DigestSampling Curve.WordCounting FixedQueries
open scoped ENNReal

abbrev Block := AllWords
abbrev Alternatives (Key : Type) := Key → AlternativeWords
abbrev Answers (Key : Type) := Key → Block
abbrev spec (Key : Type) : OracleSpec Key := OracleSpec.ofFn (fun _ => Block)

instance wordCountNeZero : NeZero wordCount := ⟨by decide⟩

/-- Fixed counting data. In particular, disclosure sets are not updated from
answers in the ALL-block oracle transcript. -/
structure Parameters (n : Nat) where
  limits : Fin 8 → Nat
  bounded : ∀ index, limits index ≤ 59
  openingS : Fin n → ZMod Encoding.scalarOrder
  openings : Finset (Fin n)
  tags : Finset (Fin n)

noncomputable def event {n : Nat} (parameters : Parameters n)
    (alternative : AlternativeWords) : Finset (Fin 9 → ZMod Encoding.scalarOrder) :=
  Curve.PriorDigestSet parameters.limits parameters.openingS
    (alternativeAfter alternative) (alternativeBefore alternative)
    parameters.openings parameters.tags

/-- The actual union count over every eight-element prior opening subset,
with the already proved nine-word scalar-reduction bias paid once. -/
noncomputable def rationalCharge {n : Nat} (parameters : Parameters n) : ℚ :=
  ((∑ selected ∈ parameters.openings.powersetCard 8,
    PQSB.arrNum (PQSB.tagArrangementCount n selected (parameters.openings ∪ parameters.tags))
      parameters.limits : Nat) : ℚ) / (Encoding.scalarOrder : ℚ) ^ 9 + reductionBias

noncomputable def charge {n : Nat} (parameters : Parameters n) : ℝ≥0∞ :=
  ENNReal.ofReal (rationalCharge parameters : ℝ)

/-- VCV's uniform finite sampler has exactly the rational event mass used by
the curve-counting layer. This is equality of probabilities, not a new
uniformity assumption about a concrete hash function. -/
theorem uniform_block_mass (accepted : Finset (Fin 9 → ZMod Encoding.scalarOrder)) :
    Pr{let words ← $ᵗ Block}[reduceVector words ∈ accepted] =
      ENNReal.ofReal (wordProbability accepted : ℝ) := by
  classical
  rw [SampleableType.prEvent_uniformSample_eq_ofReal]
  congr 1
  simp only [wordProbability, eventWords, Rat.cast_div, Rat.cast_natCast,
    Rat.cast_pow, Block, AllWords, Fintype.card_pi_const, Fintype.card_fin, Nat.cast_pow]

theorem uniform_event_le {n : Nat} (parameters : Parameters n)
    (alternative : AlternativeWords) :
    Pr{let words ← $ᵗ Block}[reduceVector words ∈ event parameters alternative] ≤
      charge parameters := by
  rw [uniform_block_mass]
  apply ENNReal.ofReal_le_ofReal
  exact_mod_cast prior_wordProbability_le parameters.limits parameters.bounded
    parameters.openingS (alternativeAfter alternative) (alternativeBefore alternative)
    parameters.openings parameters.tags

/-- This event reads the nine responses at the queried key and the same fixed
alternative table used by the neighboring before/after gate predicates. -/
def Hit {Key : Type} {n : Nat} (parameters : Key → Parameters n)
    (alternatives : Alternatives Key) (key : Key) (answers : Answers Key) : Prop :=
  reduceVector (answers key) ∈ event (parameters key) (alternatives key)

theorem hit_resample {Key : Type} [DecidableEq Key] {n : Nat}
    (parameters : Key → Parameters n) (alternatives : Alternatives Key)
    (key : Key) (background : Answers Key) :
    Pr{let words ← $ᵗ Block}[
      Hit parameters alternatives key (Function.update background key words)] ≤
      charge (parameters key) := by
  simpa only [Hit, Function.update_self] using
    uniform_event_le (parameters key) (alternatives key)

section Adaptive
variable {Key Result : Type} [Fintype Key] [DecidableEq Key] {n : Nat}

/-- An arbitrary adaptive block-query client obeys the weighted counting
bound. The cost model charges every call, including repeated keys. Successes
on keys already present in the supplied initial cache are excluded explicitly. -/
theorem fresh_blocks_weighted (parameters : Key → Parameters n)
    (alternatives : Alternatives Key) (client : OracleComp (spec Key) Result)
    (budget : ℝ≥0∞)
    (bounded : WorstCaseCostBound client ⟨fun key => charge (parameters key)⟩ budget)
    (cache : (spec Key).QueryCache) :
    Pr{let answers ← $ᵗ (Answers Key)}[
      freshBadQuery client cache answers (Hit parameters alternatives)] ≤ budget :=
  prEvent_freshBadQuery_le_weighted client (fun key => charge (parameters key)) budget
    bounded cache (Hit parameters alternatives) (hit_resample parameters alternatives)

/-- When each block uses the same fixed prior data, an ordinary query-count
bound is the number of calls times the derived curve-counting charge. -/
theorem fresh_blocks_query_bound (parameters : Parameters n)
    (alternatives : Alternatives Key) (client : OracleComp (spec Key) Result)
    (queries : Nat) (bounded : IsTotalQueryBound client queries)
    (cache : (spec Key).QueryCache) :
    Pr{let answers ← $ᵗ (Answers Key)}[
      freshBadQuery client cache answers (Hit (fun _ => parameters) alternatives)] ≤
        queries * charge parameters :=
  prEvent_freshBadQuery_le client queries bounded cache
    (Hit (fun _ => parameters) alternatives) (charge parameters)
    (hit_resample (fun _ => parameters) alternatives)

/-- Any independently chosen distribution of the entire alternative family
is allowed, including global correlations and revelation to the client before
its ALL queries. Each client's cache is fixed before this new table is sampled. -/
theorem sampled_alternatives_weighted (parameters : Key → Parameters n)
    (sampler : ProbComp (Alternatives Key))
    (client : Alternatives Key → OracleComp (spec Key) Result)
    (cache : Alternatives Key → (spec Key).QueryCache) (budget : ℝ≥0∞)
    (bounded : ∀ alternatives,
      WorstCaseCostBound (client alternatives) ⟨fun key => charge (parameters key)⟩ budget) :
    Pr{let alternatives ← sampler; let answers ← $ᵗ (Answers Key)}[
      freshBadQuery (client alternatives) (cache alternatives) answers
        (Hit parameters alternatives)] ≤ budget := by
  simpa only [prEvent_norm, id_eq] using
    (prEvent_bind_le_of_forall_le sampler
      (fun alternatives =>
        (fun answers => freshBadQuery (client alternatives) (cache alternatives) answers
          (Hit parameters alternatives)) <$> ($ᵗ (Answers Key))) id
      (fun alternatives => by
        simpa only [prEvent_norm, id_eq] using
          fresh_blocks_weighted parameters alternatives (client alternatives) budget
            (bounded alternatives) (cache alternatives)))

/-- A previously cached successful block is an explicit separate event. No
fresh-response bound is assigned to its already fixed value. -/
def CachedHit (parameters : Key → Parameters n) (alternatives : Alternatives Key)
    (cache : (spec Key).QueryCache) : Prop :=
  ∃ key words, cache key = some words ∧
    reduceVector words ∈ event (parameters key) (alternatives key)

def QueriedHit (parameters : Key → Parameters n) (alternatives : Alternatives Key)
    (client : OracleComp (spec Key) Result) (cache : (spec Key).QueryCache)
    (answers : Answers Key) : Prop :=
  ∃ query ∈ tableQueryLog client (completeTable cache answers),
    Hit parameters alternatives query.1 (completeTable cache answers)

omit [Fintype Key] [DecidableEq Key] in
theorem queried_hit_cached_or_fresh (parameters : Key → Parameters n)
    (alternatives : Alternatives Key) (client : OracleComp (spec Key) Result)
    (cache : (spec Key).QueryCache) (answers : Answers Key)
    (hit : QueriedHit parameters alternatives client cache answers) :
    CachedHit parameters alternatives cache ∨
      freshBadQuery client cache answers (Hit parameters alternatives) := by
  obtain ⟨query, member, success⟩ := hit
  cases cached : cache query.1 with
  | none => exact Or.inr ⟨query, member, cached, success⟩
  | some words =>
    left
    refine ⟨query.1, words, cached, ?_⟩
    change reduceVector ((cache query.1).getD (answers query.1)) ∈ _ at success
    rw [cached] at success
    exact success

/-- Counting all queried successes requires an explicit contribution from
the initial cache. Freshness is never silently inferred for cached blocks. -/
theorem queried_blocks_weighted (parameters : Key → Parameters n)
    (alternatives : Alternatives Key) (client : OracleComp (spec Key) Result)
    (budget : ℝ≥0∞)
    (bounded : WorstCaseCostBound client ⟨fun key => charge (parameters key)⟩ budget)
    (cache : (spec Key).QueryCache) :
    Pr{let answers ← $ᵗ (Answers Key)}[
      QueriedHit parameters alternatives client cache answers] ≤
      Pr{let _answers ← $ᵗ (Answers Key)}[CachedHit parameters alternatives cache] + budget := by
  refine (prEvent_mono ($ᵗ (Answers Key)) _
    (fun answers => CachedHit parameters alternatives cache ∨
      freshBadQuery client cache answers (Hit parameters alternatives))
    (queried_hit_cached_or_fresh parameters alternatives client cache)).trans ?_
  exact (prEvent_or_le _ _ _).trans
    (add_le_add le_rfl (fresh_blocks_weighted parameters alternatives client budget bounded cache))

end Adaptive
end PQSBImprove.Security.AdaptiveBlocks
