/- A full-challenge simulator for the actual source signing support.
The experiment uses independent uniform 256-bit words, with explicit
nonempty source support and valid exact signature lengths. The simulator
first chooses a supported signed assignment uniformly, then a complete
accepted word block uniformly. This does not assert concrete SHA
uniformity or a simulator for an already queried adaptive oracle. -/
import PQSBImprove.Generator.SigningSupport
import PQSBImprove.Security.FiberSimulation

namespace PQSBImprove.Generator.SigningSimulation
open KeyMaterial SigningFibers SigningWordFibers Encoding
open OracleComp OracleSpec
open scoped ENNReal

attribute [local irreducible] SigningSupport.choices assignmentWords acceptedFor

abbrev Supported := ↥SigningSupport.choices

abbrev Fiber (cells : Equiv.Perm Cell) (noise : Cell → Offset) (lengths : Fin 8 → Nat)
    (assignment : Supported) := ↥(assignmentWords cells noise lengths assignment.val)

abbrev Accepted (cells : Equiv.Perm Cell) (noise : Cell → Offset) (lengths : Fin 8 → Nat) :=
  Sigma (Fiber cells noise lengths)

theorem supported_nonempty (present : SigningSupport.choices.Nonempty) : Nonempty Supported := by
  obtain ⟨assignment, member⟩ := present
  exact ⟨⟨assignment, member⟩⟩

theorem fiber_nonempty (cells : Equiv.Perm Cell) (noise : Cell → Offset) (lengths : Fin 8 → Nat)
    (valid : ∀ index, 30 ≤ lengths index) (bounded : ∀ index, lengths index ≤ 59)
    (assignment : Supported) : Nonempty (Fiber cells noise lengths assignment) := by
  obtain ⟨words, member⟩ := Finset.card_pos.mp
    (assignmentWords_card_pos cells noise lengths assignment.val valid bounded)
  exact ⟨⟨words, member⟩⟩

@[instance_reducible] noncomputable def acceptedSampler
    (cells : Equiv.Perm Cell) (noise : Cell → Offset) (lengths : Fin 8 → Nat)
    (present : SigningSupport.choices.Nonempty)
    (valid : ∀ index, 30 ≤ lengths index) (bounded : ∀ index, lengths index ≤ 59) :
    SampleableType (Accepted cells noise lengths) := by
  letI := supported_nonempty present
  letI := fiber_nonempty cells noise lengths valid bounded
  exact Security.FiberSimulation.totalSampler

/-- Uniform sampling from all accepted assignment-word pairs. -/
noncomputable def uniformAccepted (cells : Equiv.Perm Cell) (noise : Cell → Offset) (lengths : Fin 8 → Nat)
    (present : SigningSupport.choices.Nonempty)
    (valid : ∀ index, 30 ≤ lengths index) (bounded : ∀ index, lengths index ≤ 59) :
    ProbComp (Accepted cells noise lengths) :=
  @uniformSample (Accepted cells noise lengths) (acceptedSampler cells noise lengths present valid bounded)

theorem uniformAccepted_eq (cells : Equiv.Perm Cell) (noise : Cell → Offset) (lengths : Fin 8 → Nat)
    (present : SigningSupport.choices.Nonempty)
    (valid : ∀ index, 30 ≤ lengths index) (bounded : ∀ index, lengths index ≤ 59) :
    uniformAccepted cells noise lengths present valid bounded =
      @uniformSample (Accepted cells noise lengths) (acceptedSampler cells noise lengths present valid bounded) := rfl

/-- Public assignment first; the full original nine-word block is retained. -/
noncomputable def simulate (cells : Equiv.Perm Cell) (noise : Cell → Offset) (lengths : Fin 8 → Nat)
    (present : SigningSupport.choices.Nonempty)
    (valid : ∀ index, 30 ≤ lengths index) (bounded : ∀ index, lengths index ≤ 59) :
    ProbComp (Accepted cells noise lengths) := by
  letI := supported_nonempty present
  letI := fiber_nonempty cells noise lengths valid bounded
  exact Security.FiberSimulation.simulate (Fiber := Fiber cells noise lengths)

noncomputable def factor : ℝ≥0∞ := ENNReal.ofReal (wordFilterFactor : ℝ)

theorem factor_eq : factor =
    ((scalarOrder + 511 * Curve.DigestSampling.excess : Nat) : ℝ≥0∞) / ((scalarOrder - 16 : Nat) : ℝ≥0∞) := by
  rw [factor, wordFilterFactor, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast,
    ENNReal.ofReal_div_of_pos (by exact_mod_cast (show 0 < scalarOrder - 16 by decide +kernel)),
    ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

private theorem product_pos (lengths : Fin 8 → Nat)
    (valid : ∀ index, 30 ≤ lengths index) (bounded : ∀ index, lengths index ≤ 59) :
    0 < ∏ index, rowSize (lengths index) :=
  Finset.prod_pos (fun index _ => rowSize_pos (valid index) (bounded index))

/-- The proved common fiber bounds discharge the generic simulator's
density premise. No density or independence of individual gates is assumed. -/
theorem event_domination (cells : Equiv.Perm Cell) (noise : Cell → Offset) (lengths : Fin 8 → Nat)
    (present : SigningSupport.choices.Nonempty)
    (valid : ∀ index, 30 ≤ lengths index) (bounded : ∀ index, lengths index ≤ 59)
    (event : Accepted cells noise lengths → Prop) :
    Pr{let result ← uniformAccepted cells noise lengths present valid bounded}[event result] ≤
      factor * Pr{let result ← simulate cells noise lengths present valid bounded}[event result] := by
  let := supported_nonempty present
  let := fiber_nonempty cells noise lengths valid bounded
  have lowerPositive : 0 < (scalarOrder - 16) * (∏ index, rowSize (lengths index)) :=
    Nat.mul_pos (by decide +kernel) (product_pos lengths valid bounded)
  have lower : ∀ assignment : Supported,
      (scalarOrder - 16) * (∏ index, rowSize (lengths index)) ≤
        Fintype.card (Fiber cells noise lengths assignment) := by
    intro assignment
    simpa only [Fintype.card_coe] using
      (assignmentWords_card_bounds cells noise lengths assignment.val valid bounded).1
  have upper : ∀ assignment : Supported,
      Fintype.card (Fiber cells noise lengths assignment) ≤
        (scalarOrder + 511 * Curve.DigestSampling.excess) * (∏ index, rowSize (lengths index)) := by
    intro assignment
    simpa only [Fintype.card_coe] using
      (assignmentWords_card_bounds cells noise lengths assignment.val valid bounded).2
  have result := Security.FiberSimulation.event_domination _ _ lowerPositive lower upper event
  have productNonzero : (↑(∏ index, rowSize (lengths index)) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (product_pos lengths valid bounded))
  have productFinite : (↑(∏ index, rowSize (lengths index)) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [Nat.cast_mul, Nat.cast_mul,
    ENNReal.mul_div_mul_right _ _ productNonzero productFinite, ← factor_eq] at result
  exact result

private theorem conditional_uniform_subtype {α : Type} [Fintype α] [SampleableType α]
    (set : Finset α) [SampleableType ↥set] (event : α → Prop) :
    Pr{let value ← $ᵗ α}[value ∈ set ∧ event value] / Pr{let value ← $ᵗ α}[value ∈ set] =
      Pr{let value ← $ᵗ ↥set}[event value.val] := by
  classical
  have filtered : Finset.univ.filter (fun value : α => value ∈ set) = set := by ext; simp
  have eqCard : (Finset.univ.filter (fun value : α => value ∈ set ∧ event value)).card =
      (Finset.univ.filter (fun value : ↥set => event value.val)).card := by
    let equivalence : {value : α // value ∈ set ∧ event value} ≃ {value : ↥set // event value.val} :=
      { toFun := fun value => ⟨⟨value.val, value.property.1⟩, value.property.2⟩
        invFun := fun value => ⟨value.val.val, value.val.property, value.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    simpa only [Fintype.card_subtype] using Fintype.card_congr equivalence
  rw [SampleableType.prEvent_uniformSample, SampleableType.prEvent_uniformSample,
    SampleableType.prEvent_uniformSample, filtered, eqCard, Fintype.card_coe]
  simp only [div_eq_mul_inv]
  exact ENNReal.mul_div_mul_right _ _ (by simp) (by simp)

/-- Every sampled pair recovers the exact source output and the same word
block, including signs and the source's first-plan cap. -/
theorem accepted_source (cells : Equiv.Perm Cell) (noise : Cell → Offset) (lengths : Fin 8 → Nat)
    (bounded : ∀ index, lengths index ≤ 59) (result : Accepted cells noise lengths) :
    NonceSearch.checkedAttempt cells noise lengths result.2.val = some (List.ofFn result.1.val) :=
  (SigningSupport.checkedAttempt_eq_some_iff cells noise lengths bounded _ _).mpr
    ⟨result.2.property, result.1.property⟩

/-- A successful source attempt supplies the nonempty-family guard used by
the sampler, rather than assuming that every generated setup succeeds. -/
theorem support_of_success (cells : Equiv.Perm Cell) (noise : Cell → Offset) (lengths : Fin 8 → Nat)
    (bounded : ∀ index, lengths index ≤ 59) (words : WordBlock)
    (success : (NonceSearch.checkedAttempt cells noise lengths words).isSome) :
    SigningSupport.choices.Nonempty := by
  obtain ⟨output, returned⟩ := Option.isSome_iff_exists.mp success
  obtain ⟨assignment, _, _, member⟩ := SigningSupport.checkedAttempt_output cells noise lengths bounded words output returned
  exact ⟨assignment, member⟩

abbrev AcceptedWords (cells : Equiv.Perm Cell) (noise : Cell → Offset) (lengths : Fin 8 → Nat) :=
  ↥(acceptedFor cells noise lengths SigningSupport.choices)

private theorem acceptedWords_mem (cells : Equiv.Perm Cell) (noise : Cell → Offset) (lengths : Fin 8 → Nat)
    (words : WordBlock) :
    words ∈ acceptedFor cells noise lengths SigningSupport.choices ↔
      ∃ assignment ∈ SigningSupport.choices, words ∈ assignmentWords cells noise lengths assignment := by
  classical
  rw [acceptedFor, Finset.mem_biUnion]

private def familyErase {α β : Type} (allowed : α → Prop) (fiber : α → β → Prop)
    (accepted : β → Prop) (cover : ∀ value, accepted value ↔ ∃ label, allowed label ∧ fiber label value)
    (result : Σ label : {label // allowed label}, {value // fiber label.val value}) :
    {value // accepted value} :=
  ⟨result.2.val, (cover _).mpr ⟨result.1.val, result.1.property, result.2.property⟩⟩

private theorem familyErase_val {α β : Type} (allowed : α → Prop) (fiber : α → β → Prop)
    (accepted : β → Prop) (cover : ∀ value, accepted value ↔ ∃ label, allowed label ∧ fiber label value)
    (result : Σ label : {label // allowed label}, {value // fiber label.val value}) :
    (familyErase allowed fiber accepted cover result).val = result.2.val := rfl

private theorem bijective_val {α β : Type} {predicate : β → Prop} (function : α → {value // predicate value})
    (bijective : Function.Bijective function) (value : α) :
    (Equiv.ofBijective function bijective value).val = (function value).val := rfl

private theorem familyErase_bijective {α β : Type} (allowed : α → Prop) (fiber : α → β → Prop)
    (accepted : β → Prop) (cover : ∀ value, accepted value ↔ ∃ label, allowed label ∧ fiber label value)
    (unique : ∀ left right value, fiber left value → fiber right value → left = right) :
    Function.Bijective (familyErase allowed fiber accepted cover) := by
  constructor
  · rintro ⟨left, leftValue⟩ ⟨right, rightValue⟩ equal
    have values : leftValue.val = rightValue.val := congrArg Subtype.val equal
    have labels : left = right := Subtype.ext
      (unique _ _ _ leftValue.property (values.symm ▸ rightValue.property))
    subst right
    exact congrArg (Sigma.mk left) (Subtype.ext values)
  · intro value
    obtain ⟨label, valid, present⟩ := (cover _).mp value.property
    exact ⟨⟨⟨label, valid⟩, ⟨value.val, present⟩⟩, Subtype.ext rfl⟩

def erase (cells : Equiv.Perm Cell) (noise : Cell → Offset) (lengths : Fin 8 → Nat) :
    Accepted cells noise lengths → AcceptedWords cells noise lengths :=
  familyErase (fun assignment => assignment ∈ SigningSupport.choices)
    (fun assignment words => words ∈ assignmentWords cells noise lengths assignment)
    (fun words => words ∈ acceptedFor cells noise lengths SigningSupport.choices)
    (acceptedWords_mem cells noise lengths)

theorem erase_bijective (cells : Equiv.Perm Cell) (noise : Cell → Offset) (lengths : Fin 8 → Nat)
    (bounded : ∀ index, lengths index ≤ 59) : Function.Bijective (erase cells noise lengths) := by
  classical
  apply familyErase_bijective
  intro left right words leftMember rightMember
  by_contra different
  exact Finset.disjoint_left.mp (assignmentWords_disjoint cells noise lengths bounded different)
    leftMember rightMember

/-- Forgetting the assignment is bijective on accepted pairs, because
different generated assignments have disjoint word fibers. -/
noncomputable def acceptedEquiv (cells : Equiv.Perm Cell) (noise : Cell → Offset) (lengths : Fin 8 → Nat)
    (bounded : ∀ index, lengths index ≤ 59) :
    Accepted cells noise lengths ≃ AcceptedWords cells noise lengths :=
  Equiv.ofBijective (erase cells noise lengths) (erase_bijective cells noise lengths bounded)

theorem acceptedEquiv_val (cells : Equiv.Perm Cell) (noise : Cell → Offset) (lengths : Fin 8 → Nat)
    (bounded : ∀ index, lengths index ≤ 59) (value : Accepted cells noise lengths) :
    (acceptedEquiv cells noise lengths bounded value).val = value.2.val :=
  (bijective_val (erase cells noise lengths) (erase_bijective cells noise lengths bounded) value).trans
    (familyErase_val _ _ _ (acceptedWords_mem cells noise lengths) value)

def Released (cells : Equiv.Perm Cell) (noise : Cell → Offset) (lengths : Fin 8 → Nat)
    (event : List UniqueSigning.Candidate → WordBlock → Prop) (words : WordBlock) : Prop :=
  ∃ output, NonceSearch.checkedAttempt cells noise lengths words = some output ∧ event output words

theorem released_accepted (cells : Equiv.Perm Cell) (noise : Cell → Offset) (lengths : Fin 8 → Nat)
    (bounded : ∀ index, lengths index ≤ 59) (event : List UniqueSigning.Candidate → WordBlock → Prop)
    (result : Accepted cells noise lengths) :
    Released cells noise lengths event result.2.val ↔ event (List.ofFn result.1.val) result.2.val := by
  simp only [Released, accepted_source cells noise lengths bounded result, Option.some.injEq,
    exists_eq_left']

private theorem conditional_transport {α β : Type} [Fintype α] [SampleableType α] [SampleableType β]
    (set : Finset α) (equivalence : β ≃ ↥set)
    (event accepted : α → Prop) (outputEvent : β → Prop)
    (membership : ∀ value, accepted value ↔ value ∈ set)
    (eventAccepted : ∀ value, event value → accepted value)
    (eventTransport : ∀ value, event (equivalence value).val ↔ outputEvent value) :
    Pr{let value ← $ᵗ α}[event value] / Pr{let value ← $ᵗ α}[accepted value] =
      Pr{let value ← $ᵗ β}[outputEvent value] := by
  let : SampleableType ↥set := SampleableType.ofEquiv equivalence
  have numerator : ∀ value, event value ↔ value ∈ set ∧ event value :=
    fun value => ⟨fun good => ⟨(membership value).mp (eventAccepted value good), good⟩, And.right⟩
  have numeratorPr := prEvent_congr ($ᵗ α) event (fun value => value ∈ set ∧ event value) numerator
  have denominatorPr := prEvent_congr ($ᵗ α) accepted (fun value => value ∈ set) membership
  refine (congrArg₂ (fun numerator denominator : ℝ≥0∞ => numerator / denominator) numeratorPr denominatorPr).trans
    ((conditional_uniform_subtype set event).trans ?_)
  exact (SampleableType.prEvent_uniformSample_equiv equivalence (fun value => event value.val)).symm.trans
    (prEvent_congr ($ᵗ β) _ _ eventTransport)

/-- Exact success-conditioned one-draw law for the original source output
and its full word challenge. The sampler argument is any certified uniform
WordBlock sampler; no concrete hash distribution is substituted here. -/
theorem conditional_source_selected (cells : Equiv.Perm Cell) (noise : Cell → Offset) (lengths : Fin 8 → Nat)
    (present : SigningSupport.choices.Nonempty)
    (valid : ∀ index, 30 ≤ lengths index) (bounded : ∀ index, lengths index ≤ 59)
    (sampler : SampleableType WordBlock) (event : List UniqueSigning.Candidate → WordBlock → Prop) :
    Pr{let words ← @uniformSample WordBlock sampler}[Released cells noise lengths event words] /
        Pr{let words ← @uniformSample WordBlock sampler}[(NonceSearch.checkedAttempt cells noise lengths words).isSome] =
      Pr{let result ← @uniformSample (Accepted cells noise lengths) (acceptedSampler cells noise lengths present valid bounded)}[
        event (List.ofFn result.1.val) result.2.val] := by
  classical
  refine @conditional_transport WordBlock (Accepted cells noise lengths) inferInstance sampler
    (acceptedSampler cells noise lengths present valid bounded)
    (acceptedFor cells noise lengths SigningSupport.choices)
    (acceptedEquiv cells noise lengths bounded) (Released cells noise lengths event)
    (fun words => (NonceSearch.checkedAttempt cells noise lengths words).isSome = true)
    (fun result => event (List.ofFn result.1.val) result.2.val)
    (SigningSupport.checkedAttempt_isSome_iff cells noise lengths bounded) ?_ ?_
  · rintro words ⟨output, accepted, _⟩
    exact Option.isSome_iff_exists.mpr ⟨output, accepted⟩
  · intro value
    rw [acceptedEquiv_val]
    exact released_accepted cells noise lengths bounded event value

theorem conditional_source_eq (cells : Equiv.Perm Cell) (noise : Cell → Offset) (lengths : Fin 8 → Nat)
    (present : SigningSupport.choices.Nonempty)
    (valid : ∀ index, 30 ≤ lengths index) (bounded : ∀ index, lengths index ≤ 59)
    (sampler : SampleableType WordBlock) (event : List UniqueSigning.Candidate → WordBlock → Prop) :
    Pr{let words ← @uniformSample WordBlock sampler}[Released cells noise lengths event words] /
        Pr{let words ← @uniformSample WordBlock sampler}[(NonceSearch.checkedAttempt cells noise lengths words).isSome] =
      Pr{let result ← uniformAccepted cells noise lengths present valid bounded}[
        event (List.ofFn result.1.val) result.2.val] := by
  rw [uniformAccepted_eq]
  exact conditional_source_selected cells noise lengths present valid bounded sampler event

/-- Full-event simulation for the actual successful attempt, with the
proved word-reduction and joint zero-key correction factor. -/
theorem conditional_source_le (cells : Equiv.Perm Cell) (noise : Cell → Offset) (lengths : Fin 8 → Nat)
    (present : SigningSupport.choices.Nonempty)
    (valid : ∀ index, 30 ≤ lengths index) (bounded : ∀ index, lengths index ≤ 59)
    (sampler : SampleableType WordBlock) (event : List UniqueSigning.Candidate → WordBlock → Prop) :
    Pr{let words ← @uniformSample WordBlock sampler}[Released cells noise lengths event words] /
        Pr{let words ← @uniformSample WordBlock sampler}[(NonceSearch.checkedAttempt cells noise lengths words).isSome] ≤
      factor * Pr{let result ← simulate cells noise lengths present valid bounded}[
        event (List.ofFn result.1.val) result.2.val] := by
  rw [conditional_source_eq cells noise lengths present valid bounded sampler event]
  exact event_domination cells noise lengths present valid bounded _

/-- Nonempty supported assignments and the proved positive word-fiber
counts imply a positive actual one-draw success probability. -/
theorem source_success_pos (cells : Equiv.Perm Cell) (noise : Cell → Offset) (lengths : Fin 8 → Nat)
    (present : SigningSupport.choices.Nonempty)
    (valid : ∀ index, 30 ≤ lengths index) (bounded : ∀ index, lengths index ≤ 59)
    (sampler : SampleableType WordBlock) :
    0 < Pr{let words ← @uniformSample WordBlock sampler}[(NonceSearch.checkedAttempt cells noise lengths words).isSome] := by
  apply (@SampleableType.prEvent_uniformSample_pos_iff WordBlock sampler _).mpr
  obtain ⟨assignment, allowed⟩ := present
  obtain ⟨words, member⟩ := Finset.card_pos.mp (assignmentWords_card_pos cells noise lengths assignment valid bounded)
  exact ⟨words, Option.isSome_iff_exists.mpr ⟨List.ofFn assignment,
    (SigningSupport.checkedAttempt_eq_some_iff cells noise lengths bounded words assignment).mpr ⟨member, allowed⟩⟩⟩

/-- The unconditioned source event has its success probability retained as
an explicit multiplier. This form does not divide by a rare-success event. -/
theorem source_mass_le (cells : Equiv.Perm Cell) (noise : Cell → Offset) (lengths : Fin 8 → Nat)
    (present : SigningSupport.choices.Nonempty)
    (valid : ∀ index, 30 ≤ lengths index) (bounded : ∀ index, lengths index ≤ 59)
    (sampler : SampleableType WordBlock) (event : List UniqueSigning.Candidate → WordBlock → Prop) :
    Pr{let words ← @uniformSample WordBlock sampler}[Released cells noise lengths event words] ≤
      factor * Pr{let words ← @uniformSample WordBlock sampler}[(NonceSearch.checkedAttempt cells noise lengths words).isSome] *
        Pr{let result ← simulate cells noise lengths present valid bounded}[
          event (List.ofFn result.1.val) result.2.val] := by
  have positive := source_success_pos cells noise lengths present valid bounded sampler
  have finite : Pr{let words ← @uniformSample WordBlock sampler}[
      (NonceSearch.checkedAttempt cells noise lengths words).isSome] ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp) (prEvent_le_one _)
  have mass := (ENNReal.div_le_iff (ne_of_gt positive) finite).mp
    (conditional_source_le cells noise lengths present valid bounded sampler event)
  simpa only [mul_assoc, mul_left_comm, mul_comm] using mass

end PQSBImprove.Generator.SigningSimulation
