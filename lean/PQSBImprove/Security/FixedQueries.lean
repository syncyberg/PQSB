/- Exact finite-table decomposition for a fixed set of BIP143 queries.
The component-hash function, transaction, pool and public key are fixed before
the abstract response table is chosen. This is not a statement about concrete
double-SHA, adaptive transaction selection, previously queried ALL inputs, or
component hashes obtained from the same sampled oracle. -/
module
public import PQSBImprove.Sighash.Separation
public import PQSBImprove.Curve.WordCounting
public import Mathlib.Data.FinEnum

@[expose] public section
namespace PQSBImprove.Security.FixedQueries
open Selection Finset Curve.DigestSampling Curve.WordCounting

abbrev Query := Fin 9 × UInt8
abbrev Alternative := {query : Query // query.2 ≠ 1}
abbrev AllWords := Fin 9 → Word
abbrev AlternativeWords := Alternative → Word
abbrev Table := Query → Word

private instance wordNonempty : Nonempty Word := ⟨⟨0, by decide⟩⟩

def allAnswers {V : Type*} (table : Query → V) : Fin 9 → V :=
  fun index => table (index, 1)

def alternativeAnswers {V : Type*} (table : Query → V) : Alternative → V :=
  fun query => table query.val

/-- Reassemble all coordinates, using the distinguished byte 1 exactly once
per context. No restrictions are imposed on the alternative coordinates. -/
def combine {V : Type*} (alternative : Alternative → V) (all : Fin 9 → V) : Query → V :=
  fun query => if same : query.2 = 1 then all query.1 else alternative ⟨query, same⟩

@[simp] theorem allAnswers_combine {V : Type*} (alternative : Alternative → V) (all : Fin 9 → V) :
    allAnswers (combine alternative all) = all := by
  funext index
  simp [allAnswers, combine]

@[simp] theorem alternativeAnswers_combine {V : Type*} (alternative : Alternative → V)
    (all : Fin 9 → V) : alternativeAnswers (combine alternative all) = alternative := by
  funext query
  simp [alternativeAnswers, combine, query.property]

@[simp] theorem combine_answers {V : Type*} (table : Query → V) :
    combine (alternativeAnswers table) (allAnswers table) = table := by
  funext query
  simp only [combine, allAnswers, alternativeAnswers]
  split
  next same => cases query; simp_all
  next different => rfl

/-- Exact bijection of response spaces. Consequently, a uniform full table is
the product of a uniform alternative table and nine independent uniform values. -/
def tableEquiv (V : Type*) : (Query → V) ≃ ((Alternative → V) × (Fin 9 → V)) where
  toFun table := (alternativeAnswers table, allAnswers table)
  invFun pair := combine pair.1 pair.2
  left_inv := combine_answers
  right_inv pair := by simp

theorem table_card (V : Type*) [Fintype V] :
    Fintype.card (Query → V) = Fintype.card (Alternative → V) * Fintype.card V ^ 9 := by
  rw [Fintype.card_congr (tableEquiv V), Fintype.card_prod, Fintype.card_pi_const]

open scoped Classical in
/-- An event may depend arbitrarily on the alternative table. Its challenges
are the reductions of the nine ALL values from the same response table. -/
noncomputable def successes
    (events : AlternativeWords → Finset (Fin 9 → ZMod Encoding.scalarOrder)) : Finset Table :=
  univ.filter fun table => reduceVector (allAnswers table) ∈ events (alternativeAnswers table)

theorem successes_image
    (events : AlternativeWords → Finset (Fin 9 → ZMod Encoding.scalarOrder)) :
    (successes events).image (tableEquiv Word) = jointWords events := by
  classical
  ext pair
  simp only [mem_image, successes, mem_filter, mem_univ, true_and, jointWords]
  constructor
  · rintro ⟨table, member, rfl⟩
    exact member
  · intro member
    refine ⟨(tableEquiv Word).symm pair, ?_, (tableEquiv Word).apply_symm_apply pair⟩
    simpa only [tableEquiv, Equiv.coe_fn_symm_mk, allAnswers_combine,
      alternativeAnswers_combine] using member

theorem successes_card
    (events : AlternativeWords → Finset (Fin 9 → ZMod Encoding.scalarOrder)) :
    (successes events).card = ∑ alternative, (eventWords (events alternative)).card := by
  classical
  rw [← card_image_of_injective (successes events) (tableEquiv Word).injective,
    successes_image, jointWords_card]

noncomputable def tableProbability
    (events : AlternativeWords → Finset (Fin 9 → ZMod Encoding.scalarOrder)) : ℚ :=
  ((successes events).card : ℚ) / Fintype.card Table

/-- Uniform sampling over all fixed query coordinates agrees exactly with the
independent-table experiment used by the finite curve-counting theorems. -/
theorem tableProbability_eq_jointProbability
    (events : AlternativeWords → Finset (Fin 9 → ZMod Encoding.scalarOrder)) :
    tableProbability events = jointProbability events := by
  unfold tableProbability jointProbability
  rw [successes_card, jointWords_card, table_card Word]
  simp only [Fintype.card_fin, Nat.cast_mul, Nat.cast_pow]

theorem tableProbability_eq_average
    (events : AlternativeWords → Finset (Fin 9 → ZMod Encoding.scalarOrder)) :
    tableProbability events =
      (∑ alternative, wordProbability (events alternative)) / Fintype.card AlternativeWords := by
  rw [tableProbability_eq_jointProbability, jointProbability_eq_average]

theorem tableProbability_le
    (events : AlternativeWords → Finset (Fin 9 → ZMod Encoding.scalarOrder)) (bound : ℚ)
    (conditional : ∀ alternative, wordProbability (events alternative) ≤ bound) :
    tableProbability events ≤ bound := by
  rw [tableProbability_eq_jointProbability]
  exact jointProbability_le events bound conditional

/-- Conditioning on the entire non-ALL table leaves precisely nine free words.
This fiber condition says nothing about previous ALL answers. -/
abbrev AlternativeFiber (alternative : AlternativeWords) :=
  {table : Table // alternativeAnswers table = alternative}

def fiberEquiv (alternative : AlternativeWords) : AlternativeFiber alternative ≃ AllWords where
  toFun table := allAnswers table.val
  invFun all := ⟨combine alternative all, alternativeAnswers_combine alternative all⟩
  left_inv table := by
    apply Subtype.ext
    change combine alternative (allAnswers table.val) = table.val
    simpa only [table.property] using combine_answers table.val
  right_inv all := allAnswers_combine alternative all

theorem fiber_card (alternative : AlternativeWords) :
    Fintype.card (AlternativeFiber alternative) = wordCount ^ 9 := by
  rw [Fintype.card_congr (fiberEquiv alternative)]
  simp only [AllWords, Fintype.card_pi_const, Fintype.card_fin]

open scoped Classical in
noncomputable def conditionalSuccesses (alternative : AlternativeWords)
    (event : Finset (Fin 9 → ZMod Encoding.scalarOrder)) : Finset (AlternativeFiber alternative) :=
  univ.filter fun table => reduceVector (allAnswers table.val) ∈ event

theorem conditionalSuccesses_image (alternative : AlternativeWords)
    (event : Finset (Fin 9 → ZMod Encoding.scalarOrder)) :
    (conditionalSuccesses alternative event).image (fiberEquiv alternative) = eventWords event := by
  classical
  ext all
  simp only [mem_image, conditionalSuccesses, eventWords, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨table, member, rfl⟩
    exact member
  · intro member
    refine ⟨(fiberEquiv alternative).symm all, ?_, (fiberEquiv alternative).apply_symm_apply all⟩
    simpa only [fiberEquiv, Equiv.coe_fn_symm_mk, allAnswers_combine] using member

theorem conditionalSuccesses_card (alternative : AlternativeWords)
    (event : Finset (Fin 9 → ZMod Encoding.scalarOrder)) :
    (conditionalSuccesses alternative event).card = (eventWords event).card := by
  classical
  rw [← card_image_of_injective (conditionalSuccesses alternative event)
    (fiberEquiv alternative).injective, conditionalSuccesses_image]

noncomputable def conditionalProbability (alternative : AlternativeWords)
    (event : Finset (Fin 9 → ZMod Encoding.scalarOrder)) : ℚ :=
  ((conditionalSuccesses alternative event).card : ℚ) / Fintype.card (AlternativeFiber alternative)

/-- Exact finite conditional probability for every possible alternative table,
including arbitrarily correlated values within that table. -/
theorem conditionalProbability_eq (alternative : AlternativeWords)
    (event : Finset (Fin 9 → ZMod Encoding.scalarOrder)) :
    conditionalProbability alternative event = wordProbability event := by
  unfold conditionalProbability wordProbability
  rw [conditionalSuccesses_card, fiber_card, Nat.cast_pow]

theorem hashType_eq_one (hashType : Fin 256) :
    UInt8.ofNat hashType.val = 1 ↔ hashType = 1 := by
  constructor
  · intro same
    apply Fin.ext
    change hashType.val = 1
    simpa only [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hashType.isLt,
      show (1 : UInt8).toNat = 1 from rfl] using
      congrArg UInt8.toNat same
  · rintro rfl
    rfl

/-- The irrelevant ALL slot of an alternative table is fixed to zero. Both
adjacent gates read a shared context from this same table, preserving overlaps. -/
def alternativeScalars (alternative : AlternativeWords) (index : Fin 9)
    (hashType : Fin 256) : ZMod Encoding.scalarOrder :=
  if same : UInt8.ofNat hashType.val = 1 then 0
  else reduce (alternative ⟨(index, UInt8.ofNat hashType.val), same⟩)

theorem dig_alternativeScalars (table : Table) (index : Fin 9) (hashType : Fin 256) :
    PQSB.dig (alternativeScalars (alternativeAnswers table) index) hashType
      (reduce (allAnswers table index)) = reduce (table (index, UInt8.ofNat hashType.val)) := by
  by_cases one : hashType = 1
  · subst hashType
    simp [PQSB.dig, allAnswers]
  · have byteNotOne := (hashType_eq_one hashType).not.mpr one
    simp only [PQSB.dig, one, ↓reduceIte, alternativeScalars, byteNotOne, ↓reduceDIte,
      alternativeAnswers]

def alternativeAfter (alternative : AlternativeWords) : Fin 8 → Fin 256 → ZMod Encoding.scalarOrder :=
  fun index => alternativeScalars alternative index.succ

def alternativeBefore (alternative : AlternativeWords) : Fin 8 → Fin 256 → ZMod Encoding.scalarOrder :=
  fun index => alternativeScalars alternative index.castSucc

/-- Shared alternatives, fixed reference scalars and fixed prior sets give the
same curve count in the full uniform-query experiment. -/
theorem prior_tableProbability_le {n : Nat} (limits : Fin 8 → Nat)
    (bounded : ∀ i, limits i ≤ 59) (openingS : Fin n → ZMod Encoding.scalarOrder)
    (openings tags : Finset (Fin n)) :
    tableProbability (fun alternative => Curve.PriorDigestSet limits openingS
      (alternativeAfter alternative) (alternativeBefore alternative) openings tags) ≤
      ((∑ selected ∈ openings.powersetCard 8,
        PQSB.arrNum (PQSB.tagArrangementCount n selected (openings ∪ tags)) limits : Nat) : ℚ) /
          (Encoding.scalarOrder : ℚ) ^ 9 + reductionBias := by
  apply tableProbability_le
  intro alternative
  exact prior_wordProbability_le limits bounded openingS
    (alternativeAfter alternative) (alternativeBefore alternative) openings tags

theorem prior_conditionalProbability_le {n : Nat} (limits : Fin 8 → Nat)
    (bounded : ∀ i, limits i ≤ 59) (openingS : Fin n → ZMod Encoding.scalarOrder)
    (openings tags : Finset (Fin n)) (alternative : AlternativeWords) :
    conditionalProbability alternative (Curve.PriorDigestSet limits openingS
      (alternativeAfter alternative) (alternativeBefore alternative) openings tags) ≤
      ((∑ selected ∈ openings.powersetCard 8,
        PQSB.arrNum (PQSB.tagArrangementCount n selected (openings ∪ tags)) limits : Nat) : ℚ) /
          (Encoding.scalarOrder : ℚ) ^ 9 + reductionBias := by
  rw [conditionalProbability_eq]
  exact prior_wordProbability_le limits bounded openingS
    (alternativeAfter alternative) (alternativeBefore alternative) openings tags

/-- The concrete byte inputs are fixed parameters; only their abstract response
values are sampled by the later finite-table experiment. -/
def queryBytes (componentHash : Sighash.Hash256) (transaction : Sighash.Context)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) : Query → Bytes :=
  fun query => Sighash.actualGatePreimage componentHash transaction pool first pub query.1 query.2

abbrev PreimageImage (componentHash : Sighash.Hash256) (transaction : Sighash.Context)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) :=
  Set.range (queryBytes componentHash transaction pool first pub)

noncomputable def preimageEquiv (componentHash : Sighash.Hash256) (transaction : Sighash.Context)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) :
    Query ≃ PreimageImage componentHash transaction pool first pub :=
  Equiv.ofInjective _ (Sighash.actualGatePreimage_injective componentHash transaction pool first pub)

noncomputable instance preimageImageFintype (componentHash : Sighash.Hash256)
    (transaction : Sighash.Context) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) :
    Fintype (PreimageImage componentHash transaction pool first pub) :=
  Fintype.ofEquiv Query (preimageEquiv componentHash transaction pool first pub)

theorem preimageImage_card (componentHash : Sighash.Hash256) (transaction : Sighash.Context)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) :
    Fintype.card (PreimageImage componentHash transaction pool first pub) = 2304 := by
  rw [← Fintype.card_congr (preimageEquiv componentHash transaction pool first pub)]
  rw [Fintype.card_prod, Fintype.card_fin, ← FinEnum.card_eq_fintypeCard (α := UInt8),
    FinEnum.card_UInt8]
  rfl

/-- Relabeling an oracle on exactly the actual finite preimage image neither
identifies distinct queries nor introduces any extra independent coordinates. -/
noncomputable def preimageTableEquiv (componentHash : Sighash.Hash256)
    (transaction : Sighash.Context) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (V : Type*) :
    (PreimageImage componentHash transaction pool first pub → V) ≃ (Query → V) :=
  Equiv.arrowCongr (preimageEquiv componentHash transaction pool first pub).symm (Equiv.refl V)

@[simp] theorem preimageTableEquiv_apply (componentHash : Sighash.Hash256)
    (transaction : Sighash.Context) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    {V : Type*} (oracle : PreimageImage componentHash transaction pool first pub → V)
    (query : Query) :
    preimageTableEquiv componentHash transaction pool first pub V oracle query =
      oracle ⟨queryBytes componentHash transaction pool first pub query, ⟨query, rfl⟩⟩ := rfl

noncomputable def actualTableSplit (componentHash : Sighash.Hash256)
    (transaction : Sighash.Context) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (V : Type*) :
    (PreimageImage componentHash transaction pool first pub → V) ≃
      ((Alternative → V) × (Fin 9 → V)) :=
  (preimageTableEquiv componentHash transaction pool first pub V).trans (tableEquiv V)

open scoped Classical in
noncomputable def actualSuccesses (componentHash : Sighash.Hash256)
    (transaction : Sighash.Context) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (events : AlternativeWords → Finset (Fin 9 → ZMod Encoding.scalarOrder)) :
    Finset (PreimageImage componentHash transaction pool first pub → Word) :=
  univ.filter fun oracle => preimageTableEquiv componentHash transaction pool first pub Word oracle ∈
    successes events

theorem actualSuccesses_card (componentHash : Sighash.Hash256)
    (transaction : Sighash.Context) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (events : AlternativeWords → Finset (Fin 9 → ZMod Encoding.scalarOrder)) :
    (actualSuccesses componentHash transaction pool first pub events).card = (successes events).card := by
  classical
  apply Finset.card_equiv (preimageTableEquiv componentHash transaction pool first pub Word)
  intro oracle
  simp only [actualSuccesses, mem_filter, mem_univ, true_and]

noncomputable def actualProbability (componentHash : Sighash.Hash256)
    (transaction : Sighash.Context) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (events : AlternativeWords → Finset (Fin 9 → ZMod Encoding.scalarOrder)) : ℚ :=
  ((actualSuccesses componentHash transaction pool first pub events).card : ℚ) /
    Fintype.card (PreimageImage componentHash transaction pool first pub → Word)

theorem actualProbability_eq_tableProbability (componentHash : Sighash.Hash256)
    (transaction : Sighash.Context) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (events : AlternativeWords → Finset (Fin 9 → ZMod Encoding.scalarOrder)) :
    actualProbability componentHash transaction pool first pub events = tableProbability events := by
  unfold actualProbability tableProbability
  rw [actualSuccesses_card, Fintype.card_congr
    (preimageTableEquiv componentHash transaction pool first pub Word)]

/-- A uniform function on the exact fixed preimage image gives precisely the
independent-table average. This models one ideal response per distinct preimage;
it does not turn the concrete SHA256d implementation into a random oracle. -/
theorem actualProbability_eq_average (componentHash : Sighash.Hash256)
    (transaction : Sighash.Context) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (events : AlternativeWords → Finset (Fin 9 → ZMod Encoding.scalarOrder)) :
    actualProbability componentHash transaction pool first pub events =
      (∑ alternative, wordProbability (events alternative)) / Fintype.card AlternativeWords := by
  rw [actualProbability_eq_tableProbability, tableProbability_eq_average]

theorem actual_prior_probability_le (componentHash : Sighash.Hash256)
    (transaction : Sighash.Context) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    {n : Nat} (limits : Fin 8 → Nat) (bounded : ∀ i, limits i ≤ 59)
    (openingS : Fin n → ZMod Encoding.scalarOrder) (openings tags : Finset (Fin n)) :
    actualProbability componentHash transaction pool first pub
      (fun alternative => Curve.PriorDigestSet limits openingS
        (alternativeAfter alternative) (alternativeBefore alternative) openings tags) ≤
      ((∑ selected ∈ openings.powersetCard 8,
        PQSB.arrNum (PQSB.tagArrangementCount n selected (openings ∪ tags)) limits : Nat) : ℚ) /
          (Encoding.scalarOrder : ℚ) ^ 9 + reductionBias := by
  rw [actualProbability_eq_tableProbability]
  exact prior_tableProbability_le limits bounded openingS openings tags

end PQSBImprove.Security.FixedQueries
