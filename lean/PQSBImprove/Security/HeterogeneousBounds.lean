/- Probability bounds for the faithful heterogeneous bounded-input hash model.
These are ideal independent-table experiments, not distribution claims about
concrete SHA256 or RIPEMD160. The RIPEMD domain contains every bounded byte
string, including tags whose length is not 32. -/
import PQSBImprove.Security.TypedHashChain

namespace PQSBImprove.Security.HeterogeneousBounds
open OracleComp OracleSpec Introspection.Malleable.CommitReveal
open TypedHashChain
open scoped ENNReal
set_option maxRecDepth 4096

section UniformTable
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [SampleableType B]

/-- Two distinct cells of one uniformly sampled table agree with probability
at most the reciprocal output-space size. -/
theorem table_pair_collision (left right : A) (distinct : left ≠ right) :
    Pr{let table ← $ᵗ (A → B)}[table left = table right] ≤
      (Fintype.card B : ℝ≥0∞)⁻¹ := by
  rw [← bind_pure_comp, prEvent_resample left]
  simp only [Function.update_self, Function.update_of_ne distinct.symm]
  rw [prEvent_bind_bind_swap]
  have point : ∀ table : A → B,
      prEvent ($ᵗ B >>= fun value => pure (value = table right)) =
        (Fintype.card B : ℝ≥0∞)⁻¹ := by
    intro table
    simpa only [bind_pure_comp] using
      SampleableType.prEvent_uniformSample_eq_singleton (table right)
  exact prEvent_bind_le _ _ (fun table _ => (point table).le)

/-- An injective family of fixed input cells has the birthday collision bound.
The domain and codomain may be different finite types. -/
theorem table_family_collision {N : Nat} (inputs : Fin N → A)
    (distinct : Function.Injective inputs) :
    Pr{let table ← $ᵗ (A → B)}[¬ Function.Injective (fun i => table (inputs i))] ≤
      (N.choose 2 : ℝ≥0∞) * (Fintype.card B : ℝ≥0∞)⁻¹ := by
  classical
  let pairs := (Finset.univ : Finset (Fin N)).powersetCard 2
  have pairCount : pairs.card = N.choose 2 := by simp [pairs]
  rw [← pairCount]
  refine (prEvent_mono _ _ (fun table =>
    ∃ pair ∈ pairs, ∃ left ∈ pair, ∃ right ∈ pair,
      left ≠ right ∧ table (inputs left) = table (inputs right)) ?_).trans
    (prEvent_exists_finset_le_card_mul _ _ _ ?_)
  · intro table failed
    simp only [Function.Injective, not_forall] at failed
    obtain ⟨left, right, equal, different⟩ := failed
    exact ⟨{left, right}, by simp [pairs, Finset.mem_powersetCard, different],
      left, by simp, right, by simp, different, equal⟩
  · intro pair member
    obtain ⟨left, right, distinctPair, rfl⟩ :=
      Finset.card_eq_two.mp (Finset.mem_powersetCard.mp member).2
    refine (prEvent_mono _ _
      (fun table => table (inputs left) = table (inputs right)) ?_).trans ?_
    · rintro table ⟨a, ha, b, hb, different, equal⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (different rfl).elim
      · exact equal
      · exact equal.symm
      · exact (different rfl).elim
    · exact table_pair_collision (inputs left) (inputs right)
        (fun equal => distinctPair (distinct equal))

end UniformTable

/-- Independent two-output tables give one birthday term for each codomain.
The intermediate embedding is injective and does not restrict the second domain. -/
theorem two_table_collision {A B C : Type} [Fintype A] [DecidableEq A]
    [Fintype B] [SampleableType B] [Fintype C] [SampleableType C]
    (embedding : B → A) (embeddingInjective : Function.Injective embedding)
    {N : Nat} (secrets : Fin N → A) (distinct : Function.Injective secrets) :
    Pr{let tables ← $ᵗ ((A → B) × (A → C))}[
      ¬ (Function.Injective (fun i => tables.1 (secrets i)) ∧
        Function.Injective (fun i => tables.2 (embedding (tables.1 (secrets i)))))] ≤
      (N.choose 2 : ℝ≥0∞) *
        ((Fintype.card B : ℝ≥0∞)⁻¹ + (Fintype.card C : ℝ≥0∞)⁻¹) := by
  classical
  let middleBad : ((A → B) × (A → C)) → Prop := fun tables =>
    ¬ Function.Injective (fun i => tables.1 (secrets i))
  let terminalBad : ((A → B) × (A → C)) → Prop := fun tables =>
    Function.Injective (fun i => tables.1 (secrets i)) ∧
      ¬ Function.Injective (fun i => tables.2 (embedding (tables.1 (secrets i))))
  have split : Pr{let tables ← $ᵗ ((A → B) × (A → C))}[¬ (Function.Injective (fun i => tables.1 (secrets i)) ∧ Function.Injective (fun i => tables.2 (embedding (tables.1 (secrets i)))))] ≤
      Pr{let tables ← $ᵗ ((A → B) × (A → C))}[middleBad tables] +
        Pr{let tables ← $ᵗ ((A → B) × (A → C))}[terminalBad tables] := by
    refine (prEvent_mono _ _ (fun tables => middleBad tables ∨ terminalBad tables) ?_).trans
      (prEvent_or_le _ _ _)
    intro tables failed
    by_cases mid : Function.Injective (fun i => tables.1 (secrets i))
    · exact Or.inr ⟨mid, fun last => failed ⟨mid, last⟩⟩
    · exact Or.inl mid
  have first : Pr{let tables ← $ᵗ ((A → B) × (A → C))}[middleBad tables] ≤
      (N.choose 2 : ℝ≥0∞) * (Fintype.card B : ℝ≥0∞)⁻¹ := by
    rw [show middleBad = fun tables : ((A → B) × (A → C)) =>
      ¬ Function.Injective (fun i => tables.1 (secrets i)) from rfl,
      SampleableType.prEvent_uniformSample_fst (β := A → C)
        (fun middle : A → B => ¬ Function.Injective (fun i => middle (secrets i)))]
    exact table_family_collision (A := A) (B := B) secrets distinct
  have last : Pr{let tables ← $ᵗ ((A → B) × (A → C))}[terminalBad tables] ≤
      (N.choose 2 : ℝ≥0∞) * (Fintype.card C : ℝ≥0∞)⁻¹ := by
    apply SampleableType.prEvent_uniformSample_prod_le_of_forall_fst
    intro middle
    by_cases mid : Function.Injective (fun i => middle (secrets i))
    · exact (prEvent_mono ($ᵗ (A → C))
        (fun terminal => terminalBad (middle, terminal))
        (fun terminal =>
          ¬ Function.Injective (fun i : Fin N => terminal (embedding (middle (secrets i)))))
        (fun _ h => h.2)).trans
        (table_family_collision (A := A) (B := C)
          (fun i => embedding (middle (secrets i)))
          (embeddingInjective.comp mid))
    · exact (le_of_eq (prEvent_eq_zero_of_forall_not ($ᵗ (A → C))
        (fun terminal => terminalBad (middle, terminal))
        (fun _ h => mid h.1))).trans zero_le
  exact (split.trans (add_le_add first last)).trans_eq (mul_add _ _ _).symm

/- Match the generic table lemmas' finite-domain sampler explicitly. The
alternative executable finite enumeration has the same law but need not be
definitionally equal to this sampler. -/
noncomputable local instance middleTableSampler : SampleableType (Item → Middle) :=
  instSampleableTypePiFintype
noncomputable local instance terminalTableSampler : SampleableType (Item → Terminal) :=
  instSampleableTypePiFintype

/-- Distinctness at both actual output widths. The terminal input is the exact
32-byte embedding of the SHA256 output into the full bounded-byte domain. -/
def ChainDistinct {N : Nat} (tables : Tables) (secrets : Fin N → Item) : Prop :=
  Function.Injective (fun i => tables.1 (secrets i)) ∧
    Function.Injective (fun i => tables.2 (embedMiddle (tables.1 (secrets i))))

/-- For fixed distinct secrets, the two honest output levels have separate
birthday terms. -/
theorem chain_collision_uniform {N : Nat} (secrets : Fin N → Item)
    (distinct : Function.Injective secrets) :
    Pr{let tables ← $ᵗ Tables}[¬ ChainDistinct tables secrets] ≤
      (N.choose 2 : ℝ≥0∞) *
        ((Fintype.card Middle : ℝ≥0∞)⁻¹ + (Fintype.card Terminal : ℝ≥0∞)⁻¹) := by
  exact two_table_collision (A := Item) (B := Middle) (C := Terminal)
    embedMiddle embedMiddle_injective secrets distinct

/-- The typed property is precisely the pinned upstream deterministic property
under the faithful table embedding. No uniform-table identification is used. -/
theorem chainDistinct_iff {N : Nat} (tables : Tables) (secrets : Fin N → Item) :
    Introspection.Malleable.HashChain.ChainDistinct (liftTable tables) secrets ↔
      ChainDistinct tables secrets := by
  constructor
  · intro distinct
    constructor
    · intro left right same
      apply distinct 0
      exact congrArg embedMiddle same
    · intro left right same
      apply distinct 1
      exact congrArg embedTerminal same
  · intro distinct level
    fin_cases level
    · intro left right same
      exact distinct.1 (embedMiddle_injective same)
    · intro left right same
      exact distinct.2 (embedTerminal_injective same)

private theorem selected_event {T : Type} (left right : SampleableType T) (event : T → Prop) :
    Pr{let value ← left.selectElem}[event value] = Pr{let value ← right.selectElem}[event value] := by
  simpa only [uniformSample] using
    SampleableType.prEvent_uniformSample_inst_irrel left right event

/-- The explicit finite sampler has the same law as every uniform sampler of
the same heterogeneous product space. -/
theorem idealTables_event (sampler : SampleableType Tables) (event : Tables → Prop) :
    Pr{let tables ← idealTables}[event tables] =
      Pr{let tables ← @uniformSample Tables sampler}[event tables] := by
  change Pr{let tables ← tableSampler.selectElem}[event tables] = _
  exact selected_event tableSampler sampler event

/-- The actual separate-width sampler bounds failure of the literal upstream
chain-distinctness property. The only input condition is fixed distinct secrets. -/
theorem chain_collision_ideal {N : Nat} (secrets : Fin N → Item)
    (distinct : Function.Injective secrets) :
    Pr{let tables ← idealTables}[
      ¬ Introspection.Malleable.HashChain.ChainDistinct (liftTable tables) secrets] ≤
      (N.choose 2 : ℝ≥0∞) * ((2 ^ 256 : ℝ≥0∞)⁻¹ + (2 ^ 160 : ℝ≥0∞)⁻¹) := by
  have uniform : Pr{let tables ← idealTables}[
      ¬ Introspection.Malleable.HashChain.ChainDistinct (liftTable tables) secrets] =
      Pr{let tables ← $ᵗ Tables}[
        ¬ Introspection.Malleable.HashChain.ChainDistinct (liftTable tables) secrets] :=
    idealTables_event inferInstance
      (fun tables : Tables =>
        ¬ Introspection.Malleable.HashChain.ChainDistinct (liftTable tables) secrets)
  have eventEq : Pr{let tables ← $ᵗ Tables}[
      ¬ Introspection.Malleable.HashChain.ChainDistinct (liftTable tables) secrets] =
      Pr{let tables ← $ᵗ Tables}[¬ ChainDistinct tables secrets] :=
    prEvent_congr ($ᵗ Tables)
      (fun tables => ¬ Introspection.Malleable.HashChain.ChainDistinct (liftTable tables) secrets)
      (fun tables => ¬ ChainDistinct tables secrets)
      (fun tables => not_congr (chainDistinct_iff tables secrets))
  have rhs : (N.choose 2 : ℝ≥0∞) *
      ((Fintype.card Middle : ℝ≥0∞)⁻¹ + (Fintype.card Terminal : ℝ≥0∞)⁻¹) =
      (N.choose 2 : ℝ≥0∞) * ((2 ^ 256 : ℝ≥0∞)⁻¹ + (2 ^ 160 : ℝ≥0∞)⁻¹) := by
    rw [middle_card, terminal_card, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
  exact (le_of_eq (uniform.trans eventEq)).trans
    ((chain_collision_uniform secrets distinct).trans_eq rhs)

/-- The secret sampler is drawn independently of the two ideal tables.
Its duplicate probability remains an explicit term; it is not silently zero. -/
theorem sampled_chain_collision {N : Nat} (secretSampler : ProbComp (Fin N → Item)) :
    Pr{let secrets ← secretSampler; let tables ← idealTables}[
      ¬ Function.Injective secrets ∨
        ¬ Introspection.Malleable.HashChain.ChainDistinct (liftTable tables) secrets] ≤
      Pr{let secrets ← secretSampler}[¬ Function.Injective secrets] +
        (N.choose 2 : ℝ≥0∞) * ((2 ^ 256 : ℝ≥0∞)⁻¹ + (2 ^ 160 : ℝ≥0∞)⁻¹) := by
  classical
  let continuation := fun secrets : Fin N → Item => do
    let tables ← idealTables
    pure (secrets, tables)
  have bounded := prEvent_bind_le_prEvent_add secretSampler continuation
    (fun secrets => ¬ Function.Injective secrets)
    (fun pair => ¬ Function.Injective pair.1 ∨
      ¬ Introspection.Malleable.HashChain.ChainDistinct (liftTable pair.2) pair.1)
    (ε := (N.choose 2 : ℝ≥0∞) *
      ((2 ^ 256 : ℝ≥0∞)⁻¹ + (2 ^ 160 : ℝ≥0∞)⁻¹)) ?_
  · simpa only [continuation, prEvent_norm] using bounded
  · intro secrets noFailure
    have distinct : Function.Injective secrets := not_not.mp noFailure
    simpa only [continuation, prEvent_norm, distinct, not_true_eq_false, false_or] using
      chain_collision_ideal secrets distinct

/-- The upstream secret-guessing condition discharges the duplicate term.
No guessing condition for the actual PQSB key generator is assumed implicitly. -/
theorem sampled_chain_collision_of_guess {N : Nat}
    (secretSampler : ProbComp (Fin N → Item)) (epsilon : ℝ≥0∞)
    (guessing : GuessBound secretSampler epsilon) :
    Pr{let secrets ← secretSampler; let tables ← idealTables}[
      ¬ Function.Injective secrets ∨
        ¬ Introspection.Malleable.HashChain.ChainDistinct (liftTable tables) secrets] ≤
      (N.choose 2 : ℝ≥0∞) * epsilon +
        (N.choose 2 : ℝ≥0∞) * ((2 ^ 256 : ℝ≥0∞)⁻¹ + (2 ^ 160 : ℝ≥0∞)⁻¹) :=
  (sampled_chain_collision secretSampler).trans
    (add_le_add (not_injective_le secretSampler epsilon guessing) le_rfl)

/-- The dependent complete-table interface keeps the query's algorithm and
the answer's output width together. -/
abbrev Answers := (query : Input) → spec query

private noncomputable instance answerFintype : ∀ query, Fintype (spec query)
  | .inl _ => inferInstanceAs (Fintype Middle)
  | .inr _ => inferInstanceAs (Fintype Terminal)

noncomputable instance answerSampler : SampleableType Answers :=
  SampleableType.piOfFintype spec

/-- Fixed targets may be obtained by a prior conditioning step. This module
does not identify them with same-table secret-derived outputs without that step. -/
abbrev Targets (N : Nat) := (query : Input) → Fin N → spec query

def TargetHit {N : Nat} (targets : Targets N) (query : Input) (answers : Answers) : Prop :=
  ∃ index, targets query index = answers query

/-- Each algorithm incurs its own output-space reciprocal. -/
noncomputable def targetCharge (N : Nat) : Input → ℝ≥0∞
  | .inl _ => N / (2 ^ 256 : ℝ≥0∞)
  | .inr _ => N / (2 ^ 160 : ℝ≥0∞)

/-- The cell-resampling obligation is proved from uniformity, even for
malformed-length RIPEMD queries. Targets are fixed independently of this cell. -/
theorem targetHit_resample {N : Nat} (targets : Targets N) (query : Input) (background : Answers) :
    Pr{let value ← $ᵗ (spec query)}[
      TargetHit targets query (Function.update background query value)] ≤ targetCharge N query := by
  classical
  simp only [TargetHit, Function.update_self]
  cases query with
  | inl item =>
    have bounded := @SampleableType.prEvent_uniformSample_exists_eq_le Middle
        (rangeSampleable (.inl item)) inferInstance N (targets (.inl item))
    have rhs : (N : ℝ≥0∞) / Fintype.card Middle = targetCharge N (.inl item) := by
      rw [middle_card]
      norm_num [targetCharge]
    exact bounded.trans_eq rhs
  | inr item =>
    have bounded := @SampleableType.prEvent_uniformSample_exists_eq_le Terminal
        (rangeSampleable (.inr item)) inferInstance N (targets (.inr item))
    have rhs : (N : ℝ≥0∞) / Fintype.card Terminal = targetCharge N (.inr item) := by
      rw [terminal_card]
      norm_num [targetCharge]
    exact bounded.trans_eq rhs

/-- An arbitrary adaptive client obeys the separate-width weighted bound on
fresh target hits. Cached cells retain their values and are not fresh events. -/
theorem fresh_targets_weighted {N : Nat} {Result : Type}
    (targets : Targets N) (client : OracleComp spec Result) (budget : ℝ≥0∞)
    (bounded : WorstCaseCostBound client ⟨targetCharge N⟩ budget)
    (cache : spec.QueryCache) :
    Pr{let answers ← $ᵗ Answers}[
      freshBadQuery client cache answers (TargetHit targets)] ≤ budget :=
  prEvent_freshBadQuery_le_weighted client (targetCharge N) budget bounded cache
    (TargetHit targets) (targetHit_resample targets)

end PQSBImprove.Security.HeterogeneousBounds
