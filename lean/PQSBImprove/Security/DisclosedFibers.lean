/- A challenge fiber determined only by the eight disclosed root replies.
The exact short-signature and nonzero-key tests use parsed scalar values,
assignment signs, and public lengths. No undisclosed scalar, cell, or offset
is an input to the local predicate or its total finite sampler. Malformed
replies and empty fibers have a fixed fallback; the generated-key guard
proves that this fallback is not used in the honest execution.

The deterministic request tree uses a reply-indexed family of private draws
sampled before requests. The family is finite but enormous; no efficient
implementation of this existence construction is claimed. -/
import PQSBImprove.Security.ConstructionRequests
import PQSBImprove.Security.KeySampling
import VCVio.EvalDist.IndepProductMeasure

namespace PQSBImprove.Security.DisclosedFibers
open Selection Encoding Generator KeyMaterial UniqueSigning SourceItems
open SigningFibers SigningWordFibers ConstructionRequests TypedHashChain
open OracleComp OracleSpec
open scoped ENNReal ProbabilityTheory

attribute [local irreducible] assignmentWords SigningSupport.choices

abbrev Roots := Fin 8 → Value

/-- Exact scalar extraction from a disclosed depth-zero item. A depth-one
reply or malformed strict DER encoding is rejected. -/
def rootScalar : Value → Option Nat
  | .inl item => Signature.s <$> parseSignature (bytes item)
  | .inr _ => none

def roots (values : Fin 11 → Value) : Roots := fun index => values (index.castAdd 3)

def decoded (replies : Roots) : Prop := ∀ index, (rootScalar (replies index)).isSome = true

instance (replies : Roots) : Decidable (decoded replies) := by
  unfold decoded
  infer_instance

def scalars (replies : Roots) : Fin 8 → Nat := fun index => (rootScalar (replies index)).getD 0

/-- The exact per-assignment tests, without a global secret vector. The
two neighboring digests occur in the same order as the source items call. -/
def localPass (values : Fin 8 → Nat) (lengths : Fin 8 → Nat)
    (assignment : SigningFibers.Assignment) (words : WordBlock) : Prop :=
  (∀ index,
    30 ≤ lengths index ∧
    lowerBound (lengths index) ≤ folded (Curve.DigestSampling.reduceVector words index.succ).val
      (Curve.DigestSampling.reduceVector words index.castSucc).val (values index) (assignment index).1 ∧
    folded (Curve.DigestSampling.reduceVector words index.succ).val
      (Curve.DigestSampling.reduceVector words index.castSucc).val (values index) (assignment index).1 ≤
        upperBound (lengths index)) ∧
  (∀ index,
    (items (Curve.DigestSampling.reduceVector words index.succ).val
      (Curve.DigestSampling.reduceVector words index.castSucc).val (values index) (assignment index).1).isSome = true)

instance (values : Fin 8 → Nat) (lengths : Fin 8 → Nat)
    (assignment : SigningFibers.Assignment) (words : WordBlock) : Decidable (localPass values lengths assignment words) := by
  unfold localPass
  infer_instance

noncomputable def scalarWords (values : Fin 8 → Nat) (lengths : Fin 8 → Nat)
    (assignment : SigningFibers.Assignment) : Finset WordBlock := Finset.univ.filter (localPass values lengths assignment)

theorem localPass_generated (cells : Equiv.Perm Cell) (noise : Cell → Offset)
    (lengths : Fin 8 → Nat) (assignment : SigningFibers.Assignment) (values : Fin 8 → Nat)
    (same : ∀ index, values index = generated cells noise (assignment index).2) (words : WordBlock) :
    localPass values lengths assignment words ↔
      words ∈ assignmentWords cells noise lengths assignment := by
  rw [mem_assignmentWords]
  simp only [localPass, BlocksPass, ItemsPass, SourcePass, same]

theorem scalarWords_generated (cells : Equiv.Perm Cell) (noise : Cell → Offset)
    (lengths : Fin 8 → Nat) (assignment : SigningFibers.Assignment) (values : Fin 8 → Nat)
    (same : ∀ index, values index = generated cells noise (assignment index).2) :
    scalarWords values lengths assignment = assignmentWords cells noise lengths assignment := by
  ext words
  simp only [scalarWords, Finset.mem_filter, Finset.mem_univ, true_and,
    localPass_generated cells noise lengths assignment values same]

/-- Two complete setups with identical selected scalar values induce
exactly the same full nine-word fiber, even if all other secrets differ. -/
theorem assignmentWords_locality (leftCells rightCells : Equiv.Perm Cell)
    (leftNoise rightNoise : Cell → Offset) (lengths : Fin 8 → Nat) (assignment : SigningFibers.Assignment)
    (same : ∀ index, generated leftCells leftNoise (assignment index).2 =
      generated rightCells rightNoise (assignment index).2) :
    assignmentWords leftCells leftNoise lengths assignment =
      assignmentWords rightCells rightNoise lengths assignment := by
  rw [← scalarWords_generated leftCells leftNoise lengths assignment
    (fun index => generated leftCells leftNoise (assignment index).2) (fun _ => rfl)]
  exact scalarWords_generated rightCells rightNoise lengths assignment _ same

noncomputable def replyWords (lengths : Fin 8 → Nat) (assignment : SigningFibers.Assignment)
    (replies : Roots) : Finset WordBlock :=
  if decoded replies then scalarWords (scalars replies) lengths assignment else ∅

theorem replyWords_decoded (cells : Equiv.Perm Cell) (noise : Cell → Offset)
    (lengths : Fin 8 → Nat) (assignment : SigningFibers.Assignment) (replies : Roots)
    (parsed : ∀ index, rootScalar (replies index) = some (generated cells noise (assignment index).2)) :
    replyWords lengths assignment replies = assignmentWords cells noise lengths assignment := by
  have valid : decoded replies := by
    intro index
    rw [parsed index]
    rfl
  rw [replyWords, ite_eq_left valid]
  apply scalarWords_generated
  intro index
  simp only [scalars, parsed index, Option.getD_some]

theorem rootScalar_reference (opening : Segwit.ReferenceOpening) :
    rootScalar (.inl (referenceItem opening)) = some opening.signature.s := by
  simp only [rootScalar, bytes_referenceItem, opening.parsed, Functor.map, Option.map_some]

theorem honest_roots_decode (secrets : ProbComp (Fin 113 → Item)) (oracle : UpstreamTable)
    (key : Key) (cells : Equiv.Perm Cell) (noise : Cell → Offset) (assignment : SigningFibers.Assignment)
    (selected : ∀ index, bytes (key.1 (openings assignment index)) =
      (ReferenceKeys.references cells noise (openings assignment index)).bytes) :
    ∀ index, rootScalar (roots (honestPayload secrets oracle key assignment).values index) =
      some (generated cells noise (assignment index).2) := by
  intro index
  rw [roots, honest_opening, rootScalar, selected index,
    (ReferenceKeys.references cells noise (openings assignment index)).parsed]
  simp only [Functor.map, Option.map_some, ReferenceKeys.references_scalar, openings]

theorem honest_replyWords (secrets : ProbComp (Fin 113 → Item)) (oracle : UpstreamTable)
    (key : Key) (cells : Equiv.Perm Cell) (noise : Cell → Offset) (lengths : Fin 8 → Nat)
    (assignment : SigningFibers.Assignment)
    (selected : ∀ index, bytes (key.1 (openings assignment index)) =
      (ReferenceKeys.references cells noise (openings assignment index)).bytes) :
    replyWords lengths assignment (roots (honestPayload secrets oracle key assignment).values) =
      assignmentWords cells noise lengths assignment :=
  replyWords_decoded cells noise lengths assignment _
    (honest_roots_decode secrets oracle key cells noise assignment selected)

def fallback : WordBlock := fun _ => 0

/-- A finite nonempty set for every possible reply. The singleton is only
used when the decoded challenge set is empty. -/
noncomputable def totalSet (set : Finset WordBlock) : Finset WordBlock :=
  if set.Nonempty then set else {fallback}

theorem totalSet_nonempty (set : Finset WordBlock) : (totalSet set).Nonempty := by
  classical
  unfold totalSet
  split
  next present => exact present
  next absent => exact Finset.singleton_nonempty _

theorem totalSet_eq (set : Finset WordBlock) (present : set.Nonempty) : totalSet set = set := by
  classical
  exact ite_eq_left present

@[instance_reducible] noncomputable def setSampler (set : Finset WordBlock) : SampleableType ↥(totalSet set) := by
  letI : Nonempty ↥(totalSet set) := ⟨⟨(totalSet_nonempty set).choose, (totalSet_nonempty set).choose_spec⟩⟩
  exact SampleableType.ofFintype _

noncomputable def sampleSet (set : Finset WordBlock) : ProbComp WordBlock :=
  Subtype.val <$> @uniformSample ↥(totalSet set) (setSampler set)

/-- The sampler's only private-data input is the actual root reply vector. -/
noncomputable def sample (lengths : Fin 8 → Nat) (assignment : SigningFibers.Assignment) (replies : Roots) :
    ProbComp WordBlock := sampleSet (replyWords lengths assignment replies)

private theorem uniformSubtype_law {TypeOfValue : Type} (left right : Finset TypeOfValue)
    (same : left = right) (leftSampler : SampleableType ↥left) (rightSampler : SampleableType ↥right) :
    (Subtype.val <$> @uniformSample ↥left leftSampler) =ᵈ
      (Subtype.val <$> @uniformSample ↥right rightSampler) := by
  subst right
  let : MeasurableSpace ↥left := ⊤
  exact (EvalDistEq.of_evalDist_eq
    (SampleableType.evalDist_uniformSample_inst_irrel leftSampler rightSampler)).map Subtype.val

theorem sampleSet_law (set : Finset WordBlock) (present : set.Nonempty)
    (sampler : SampleableType ↥set) :
    sampleSet set =ᵈ (Subtype.val <$> @uniformSample ↥set sampler) :=
  uniformSubtype_law (totalSet set) set (totalSet_eq set present) (setSampler set) sampler

theorem honest_sample_law (secrets : ProbComp (Fin 113 → Item)) (oracle : UpstreamTable)
    (key : Key) (cells : Equiv.Perm Cell) (noise : Cell → Offset) (lengths : Fin 8 → Nat)
    (assignment : SigningFibers.Assignment)
    (selected : ∀ index, bytes (key.1 (openings assignment index)) =
      (ReferenceKeys.references cells noise (openings assignment index)).bytes)
    (valid : ∀ index, 30 ≤ lengths index) (bounded : ∀ index, lengths index ≤ 59)
    (sampler : SampleableType ↥(assignmentWords cells noise lengths assignment)) :
    sample lengths assignment (roots (honestPayload secrets oracle key assignment).values) =ᵈ
      (Subtype.val <$> @uniformSample ↥(assignmentWords cells noise lengths assignment) sampler) := by
  rw [sample, honest_replyWords secrets oracle key cells noise lengths assignment selected]
  exact sampleSet_law _ (Finset.card_pos.mp (assignmentWords_card_pos cells noise lengths assignment valid bounded)) sampler

theorem sampleSet_support (set : Finset WordBlock) (words : WordBlock)
    (present : words ∈ support (sampleSet set)) : words ∈ totalSet set := by
  simp only [sampleSet, support_map, Set.mem_image] at present
  obtain ⟨value, _, rfl⟩ := present
  exact value.property

theorem honest_sample_support (secrets : ProbComp (Fin 113 → Item)) (oracle : UpstreamTable)
    (key : Key) (cells : Equiv.Perm Cell) (noise : Cell → Offset) (lengths : Fin 8 → Nat)
    (assignment : SigningFibers.Assignment)
    (selected : ∀ index, bytes (key.1 (openings assignment index)) =
      (ReferenceKeys.references cells noise (openings assignment index)).bytes)
    (valid : ∀ index, 30 ≤ lengths index) (bounded : ∀ index, lengths index ≤ 59)
    (words : WordBlock)
    (member : words ∈ support (sample lengths assignment (roots (honestPayload secrets oracle key assignment).values))) :
    words ∈ assignmentWords cells noise lengths assignment := by
  unfold sample at member
  have included := sampleSet_support _ words member
  rw [honest_replyWords secrets oracle key cells noise lengths assignment selected,
    totalSet_eq _ (Finset.card_pos.mp (assignmentWords_card_pos cells noise lengths assignment valid bounded))] at included
  exact included

theorem honest_sample_source (secrets : ProbComp (Fin 113 → Item)) (oracle : UpstreamTable)
    (key : Key) (cells : Equiv.Perm Cell) (noise : Cell → Offset) (lengths : Fin 8 → Nat)
    (assignment : SigningFibers.Assignment) (supported : assignment ∈ SigningSupport.choices)
    (selected : ∀ index, bytes (key.1 (openings assignment index)) =
      (ReferenceKeys.references cells noise (openings assignment index)).bytes)
    (valid : ∀ index, 30 ≤ lengths index) (bounded : ∀ index, lengths index ≤ 59)
    (words : WordBlock)
    (member : words ∈ support (sample lengths assignment (roots (honestPayload secrets oracle key assignment).values))) :
    NonceSearch.checkedAttempt cells noise lengths words = some (List.ofFn assignment) :=
  (SigningSupport.checkedAttempt_eq_some_iff cells noise lengths bounded words assignment).mpr
    ⟨honest_sample_support secrets oracle key cells noise lengths assignment selected valid bounded words member,
      supported⟩

/-- A finite family of independent private draws may be sampled before a
fixed coordinate is known. Reading that coordinate has the original law. -/
theorem family_read {Index Draw : Type} [Fintype Index] [Fintype Draw]
    (draw : Index → ProbComp Draw) (index : Index) :
    (Function.eval index <$> Fintype.mPi draw) =ᵈ draw index := by
  let : MeasurableSpace Draw := ⊤
  apply EvalDistEq.of_evalDist_eq
  rw [evalDist_map _ (measurable_pi_apply index)]
  exact evalDist_map_eval_mPi draw (fun _ => evalDist_apply_univ_eq_one _) index

theorem family_read_output {Index Draw Result : Type} [Fintype Index] [Fintype Draw]
    (draw : Index → ProbComp Draw) (index : Index) (finish : Draw → Result) :
    (do let family ← Fintype.mPi draw
        pure (finish (family index))) =ᵈ
      (do let value ← draw index
          pure (finish value)) := by
  have law := (family_read draw index).map finish
  simpa only [Functor.map_map, Function.comp_def, Function.eval,
    map_eq_bind_pure_comp, bind_assoc, pure_bind] using law

/-- All coins are selected without the secret key, oracle, or undisclosed
values. Only the eventual coordinate is supplied by actual root replies. -/
noncomputable def coins (lengths : Fin 8 → Nat) (assignment : SigningFibers.Assignment) :
    ProbComp (Roots → WordBlock) := Fintype.mPi (sample lengths assignment)

theorem coins_read (lengths : Fin 8 → Nat) (assignment : SigningFibers.Assignment) (replies : Roots) :
    ((fun family => family replies) <$> coins lengths assignment) =ᵈ sample lengths assignment replies :=
  family_read (sample lengths assignment) replies

/-- Challenge selection is postponed until the eleven actual requests
have completed. Only the eight root replies select the pre-sampled draw. -/
def requestTree (assignment : SigningFibers.Assignment) (family : Roots → WordBlock) :
    Introspection.Script.SimTree UpstreamInput Item Entry Value 11 (Payload × WordBlock) :=
  collect (selections assignment)
    (fun values => ((⟨assignment, values⟩ : Payload), family (roots values)))
    (List.finRange 11) (fun _ => .inl emptyItem)

theorem requestTree_within (assignment : SigningFibers.Assignment) (family : Roots → WordBlock) :
    (requestTree assignment family).Within 0 := collect_within _ _ _ _

theorem requestTree_run (secrets : ProbComp (Fin 113 → Item)) (oracle : UpstreamTable)
    (key : Key) (assignment : SigningFibers.Assignment) (family : Roots → WordBlock) :
    (requestTree assignment family).run (base secrets) oracle key Introspection.Malleable.Requests.empty =
      some ((honestPayload secrets oracle key assignment,
        family (roots (honestPayload secrets oracle key assignment).values)),
        (honestPayload secrets oracle key assignment).full) :=
  collect_all_run (base secrets) oracle key (selections assignment)
    (fun values => ((⟨assignment, values⟩ : Payload), family (roots values)))
    (selections_allowed assignment) (fun _ => .inl emptyItem)

/-- Unlike an assignment/challenge sampler parameterized by the global
setup, this simulator's arguments contain no secret scalar vector. -/
noncomputable def simulator (lengths : Fin 8 → Nat)
    (assignments : (Fin 113 → Item) → ProbComp SigningFibers.Assignment) :
    Introspection.Script.Simulator UpstreamInput Item (Fin 113 → Item) Entry Value 11 Payload WordBlock :=
  fun publicKey => do
    let assignment ← assignments publicKey
    let family ← coins lengths assignment
    pure (requestTree assignment family)

theorem simulator_requests (lengths : Fin 8 → Nat)
    (assignments : (Fin 113 → Item) → ProbComp SigningFibers.Assignment)
    (secrets : ProbComp (Fin 113 → Item)) (oracle : UpstreamTable) (key : Key)
    (tree : Introspection.Script.SimTree UpstreamInput Item Entry Value 11 (Payload × WordBlock))
    (member : tree ∈ support (simulator lengths assignments ((base secrets).pk key))) :
    ∃ payload challenge, tree.run (base secrets) oracle key Introspection.Malleable.Requests.empty =
      some ((payload, challenge), payload.full) := by
  obtain ⟨assignment, _, member⟩ := mem_support_bind_peel (assignments ((base secrets).pk key)) _ member
  obtain ⟨family, _, member⟩ := mem_support_bind_peel (coins lengths assignment) _ member
  simp only [support_pure, Set.mem_singleton_iff] at member
  subst tree
  exact ⟨honestPayload secrets oracle key assignment, _, requestTree_run secrets oracle key assignment family⟩

theorem simulator_within (lengths : Fin 8 → Nat)
    (assignments : (Fin 113 → Item) → ProbComp SigningFibers.Assignment) (publicKey : Fin 113 → Item)
    (tree : Introspection.Script.SimTree UpstreamInput Item Entry Value 11 (Payload × WordBlock))
    (member : tree ∈ support (simulator lengths assignments publicKey)) : tree.Within 0 := by
  obtain ⟨assignment, _, member⟩ := mem_support_bind_peel (assignments publicKey) _ member
  obtain ⟨family, _, member⟩ := mem_support_bind_peel (coins lengths assignment) _ member
  simp only [support_pure, Set.mem_singleton_iff] at member
  subst tree
  exact requestTree_within assignment family

theorem construction_requests (lengths : Fin 8 → Nat)
    (assignments : (Fin 113 → Item) → ProbComp SigningFibers.Assignment)
    (secrets : ProbComp (Fin 113 → Item))
    (construction : Introspection.Script.Construction UpstreamInput Item Key (Fin 113 → Item)
      Entry Value 11 WordBlock Payload)
    (sameBase : construction.base = base secrets) (sameProjection : construction.baseOf = Payload.baseOf) :
    ∀ oracle key, ∀ tree ∈ support (simulator lengths assignments (construction.base.pk key)),
      ∃ payload challenge, tree.run construction.base oracle key Introspection.Malleable.Requests.empty =
        some ((payload, challenge), construction.full payload) := by
  intro oracle key tree member
  rw [sameBase] at member ⊢
  obtain ⟨payload, challenge, ran⟩ := simulator_requests lengths assignments secrets oracle key tree member
  refine ⟨payload, challenge, ?_⟩
  have fullEq : construction.full payload = payload.full := by
    funext slot
    change some ((construction.baseOf payload).1 slot, (construction.baseOf payload).2 slot) = _
    rw [sameProjection]
    rfl
  rw [fullEq]
  exact ran

theorem requestTree_simOut (secrets : ProbComp (Fin 113 → Item))
    (construction : Introspection.Script.Construction UpstreamInput Item Key (Fin 113 → Item)
      Entry Value 11 WordBlock Payload) (sameBase : construction.base = base secrets)
    (oracle : UpstreamTable) (key : Key) (assignment : SigningFibers.Assignment) (family : Roots → WordBlock) :
    construction.simOut oracle key (requestTree assignment family) =
      some (honestPayload secrets oracle key assignment,
        family (roots (honestPayload secrets oracle key assignment).values)) := by
  rw [Introspection.Script.Construction.simOut, sameBase, requestTree_run]
  rfl

/-- Exact full-output law for the valid public/request-only simulator. The
read coordinate is fixed by H, k and the already chosen assignment, and is
independent of the pre-sampled private family. Actual tags are retained. -/
theorem simulator_output (lengths : Fin 8 → Nat)
    (assignments : (Fin 113 → Item) → ProbComp SigningFibers.Assignment)
    (secrets : ProbComp (Fin 113 → Item))
    (construction : Introspection.Script.Construction UpstreamInput Item Key (Fin 113 → Item)
      Entry Value 11 WordBlock Payload) (sameBase : construction.base = base secrets)
    (oracle : UpstreamTable) (key : Key) :
    (construction.simOut oracle key <$> simulator lengths assignments (construction.base.pk key)) =ᵈ
      (do let assignment ← assignments (construction.base.pk key)
          let words ← sample lengths assignment (roots (honestPayload secrets oracle key assignment).values)
          pure (some (honestPayload secrets oracle key assignment, words))) := by
  simp only [simulator, map_bind, map_pure, requestTree_simOut secrets construction sameBase oracle key]
  apply EvalDistEq.bind_right
  intro assignment
  exact family_read_output (sample lengths assignment)
    (roots (honestPayload secrets oracle key assignment).values)
    (fun words => some (honestPayload secrets oracle key assignment, words))

private theorem output_law {Draw Source Result : Type} (draw : ProbComp Draw) (source : ProbComp Source)
    (erase : Source → Draw) (finish : Draw → Result) (law : draw =ᵈ (erase <$> source)) :
    (do let value ← draw
        pure (finish value)) =ᵈ
      (do let value ← source
          pure (finish (erase value))) := by
  have transported := law.map finish
  simpa only [Functor.map_map, Function.comp_def, map_eq_bind_pure_comp, bind_assoc, pure_bind] using transported

/-- Guarded identification with the assignment-first global benchmark. The
global setup occurs only in the theorem's honesty premise and right-hand
benchmark; it is not an input to the actual request-only simulator. -/
theorem simulator_generated_output (lengths : Fin 8 → Nat)
    (assignments : (Fin 113 → Item) → ProbComp SigningFibers.Assignment)
    (secrets : ProbComp (Fin 113 → Item))
    (construction : Introspection.Script.Construction UpstreamInput Item Key (Fin 113 → Item)
      Entry Value 11 WordBlock Payload) (sameBase : construction.base = base secrets)
    (oracle : UpstreamTable) (key : Key) (cells : Equiv.Perm Cell) (noise : Cell → Offset)
    (generatedKey : ∀ index, bytes (key.1 index) = (ReferenceKeys.references cells noise index).bytes)
    (valid : ∀ index, 30 ≤ lengths index) (bounded : ∀ index, lengths index ≤ 59)
    (samplers : ∀ assignment, SampleableType ↥(assignmentWords cells noise lengths assignment)) :
    (construction.simOut oracle key <$> simulator lengths assignments (construction.base.pk key)) =ᵈ
      (do let assignment ← assignments (construction.base.pk key)
          let value ← @uniformSample ↥(assignmentWords cells noise lengths assignment) (samplers assignment)
          pure (some (honestPayload secrets oracle key assignment, value.val))) := by
  refine (simulator_output lengths assignments secrets construction sameBase oracle key).trans ?_
  apply EvalDistEq.bind_right
  intro assignment
  exact output_law _ _ Subtype.val (fun words => some (honestPayload secrets oracle key assignment, words))
    (honest_sample_law secrets oracle key cells noise lengths assignment
      (fun index => generatedKey (openings assignment index)) valid bounded (samplers assignment))

end PQSBImprove.Security.DisclosedFibers
