/- A guarded one-attempt Construction with the literal upstream request
and domination interface. The guard recognizes generated reference bytes,
binds the public commitments to the supplied oracle, and excludes duplicate
commitments. Off-guard signing fails; excluded honest collision setups must
be charged separately in a game reduction, not silently conditioned away.

The puzzle checker is an explicit parameter. The claims in this module
concern source search, actual base replies, and simulation. They do not
identify that parameter with raw-script verification or prove ForgerBound.
The simulator uses only its public input and actual component replies. -/
import PQSBImprove.Generator.SigningSimulation
import PQSBImprove.Security.DisclosedFibers

namespace PQSBImprove.Security.GuardedSigning
open Selection Encoding Generator KeyMaterial UniqueSigning SigningWordFibers
open ConstructionRequests TypedHashChain OracleComp OracleSpec
open Introspection.Script
open scoped ENNReal

attribute [local irreducible] SigningSupport.choices assignmentWords

structure Setup where
  cells : Equiv.Perm Cell
  noise : Cell → Offset

def Represents (key : Key) (setup : Setup) : Prop :=
  ∀ index, bytes (key.1 index) = (ReferenceKeys.references setup.cells setup.noise index).bytes

structure Guard (oracle : UpstreamTable) (key : Key) : Prop where
  generated : ∃ setup, Represents key setup
  committed : key.2 = Introspection.Malleable.HashChain.commit oracle key.1
  distinct : Function.Injective key.2

noncomputable def chosen (oracle : UpstreamTable) (key : Key) (guard : Guard oracle key) : Setup :=
  guard.generated.choose

theorem chosen_represents (oracle : UpstreamTable) (key : Key) (guard : Guard oracle key) :
    Represents key (chosen oracle key guard) := guard.generated.choose_spec

theorem same_scalars (key : Key) (left right : Setup)
    (leftRep : Represents key left) (rightRep : Represents key right) (index : Cell) :
    generated left.cells left.noise index = generated right.cells right.noise index := by
  have same := (leftRep index).symm.trans (rightRep index)
  have parsed := (ReferenceKeys.references left.cells left.noise index).parsed
  rw [same, (ReferenceKeys.references right.cells right.noise index).parsed] at parsed
  have scalars := congrArg Signature.s (Option.some.inj parsed)
  simpa only [ReferenceKeys.references_scalar] using scalars.symm

/-- The exact ordered output and its signs depend only on the generated
scalar at each original entry, not on a chosen representation of those bytes. -/
theorem attempt_representation (key : Key) (left right : Setup)
    (leftRep : Represents key left) (rightRep : Represents key right)
    (lengths : Fin 8 → Nat) (bounded : ∀ index, lengths index ≤ 59) (words : WordBlock) :
    NonceSearch.checkedAttempt left.cells left.noise lengths words =
      NonceSearch.checkedAttempt right.cells right.noise lengths words := by
  have fibers : ∀ assignment, assignmentWords left.cells left.noise lengths assignment =
      assignmentWords right.cells right.noise lengths assignment := by
    intro assignment
    exact DisclosedFibers.assignmentWords_locality left.cells right.cells left.noise right.noise
      lengths assignment (fun index => same_scalars key left right leftRep rightRep (assignment index).2)
  have forward : ∀ output, NonceSearch.checkedAttempt left.cells left.noise lengths words = some output →
      NonceSearch.checkedAttempt right.cells right.noise lengths words = some output := by
    intro output returned
    obtain ⟨assignment, layout, member, allowed⟩ :=
      SigningSupport.checkedAttempt_output left.cells left.noise lengths bounded words output returned
    rw [layout]
    exact (SigningSupport.checkedAttempt_eq_some_iff right.cells right.noise lengths bounded words assignment).mpr
      ⟨fibers assignment ▸ member, allowed⟩
  cases leftResult : NonceSearch.checkedAttempt left.cells left.noise lengths words with
  | some output => exact (forward output leftResult).symm
  | none =>
    cases rightResult : NonceSearch.checkedAttempt right.cells right.noise lengths words with
    | none => rfl
    | some output =>
      obtain ⟨assignment, layout, member, allowed⟩ :=
        SigningSupport.checkedAttempt_output right.cells right.noise lengths bounded words output rightResult
      have impossible := (SigningSupport.checkedAttempt_eq_some_iff left.cells left.noise lengths bounded words assignment).mpr
        ⟨(fibers assignment).symm ▸ member, allowed⟩
      rw [leftResult] at impossible
      contradiction

def assignmentOfList (output : List Candidate) : SigningFibers.Assignment :=
  fun index => output[index.val]?.getD (false, 0)

theorem assignmentOfList_ofFn (assignment : SigningFibers.Assignment) :
    assignmentOfList (List.ofFn assignment) = assignment := by
  funext index
  simp only [assignmentOfList, List.getElem?_ofFn, index.isLt, ↓reduceDIte, Option.getD_some]

def sourcePayload (secrets : ProbComp (Fin 113 → Item)) (oracle : UpstreamTable) (key : Key)
    (setup : Setup) (lengths : Fin 8 → Nat) (words : WordBlock) : Option Payload :=
  (NonceSearch.checkedAttempt setup.cells setup.noise lengths words).map
    (fun output => honestPayload secrets oracle key (assignmentOfList output))

noncomputable def search (secrets : ProbComp (Fin 113 → Item)) (lengths : Fin 8 → Nat)
    (oracle : UpstreamTable) (key : Key) (words : WordBlock) : Option Payload := by
  classical
  exact if guard : Guard oracle key then sourcePayload secrets oracle key (chosen oracle key guard) lengths words else none

theorem search_off_guard (secrets : ProbComp (Fin 113 → Item)) (lengths : Fin 8 → Nat)
    (oracle : UpstreamTable) (key : Key) (absent : ¬ Guard oracle key) (words : WordBlock) :
    search secrets lengths oracle key words = none := by simp only [search, dite_eq_right absent]

/-- On the guard, every witnessing generated setup produces exactly the
same source output, filled with the actual eleven base-signing replies. -/
theorem search_on_guard (secrets : ProbComp (Fin 113 → Item)) (lengths : Fin 8 → Nat)
    (bounded : ∀ index, lengths index ≤ 59) (oracle : UpstreamTable) (key : Key)
    (guard : Guard oracle key) (setup : Setup) (represented : Represents key setup) (words : WordBlock) :
    search secrets lengths oracle key words = sourcePayload secrets oracle key setup lengths words := by
  rw [search, dite_eq_left guard]
  unfold sourcePayload
  rw [attempt_representation key (chosen oracle key guard) setup (chosen_represents oracle key guard) represented
    lengths bounded words]

noncomputable def construction (secrets : ProbComp (Fin 113 → Item)) (lengths : Fin 8 → Nat)
    (puzzleCheck : (Fin 113 → Item) → WordBlock → Payload → Bool) :
    Construction UpstreamInput Item Key (Fin 113 → Item) Entry Value 11 WordBlock Payload where
  base := base secrets
  search := search secrets lengths
  baseOf := Payload.baseOf
  check := puzzleCheck
  search_sign := by
    classical
    intro oracle key words payload returned
    unfold search at returned
    split at returned
    next guard =>
      obtain ⟨output, _, same⟩ := Option.map_eq_some_iff.mp returned
      subst payload
      rfl
    next absent => contradiction

theorem construction_pk (secrets : ProbComp (Fin 113 → Item)) (lengths : Fin 8 → Nat)
    (puzzleCheck : (Fin 113 → Item) → WordBlock → Payload → Bool) (key : Key) :
    (construction secrets lengths puzzleCheck).base.pk key = key.2 := rfl

@[instance_reducible] noncomputable def labelSampler (present : SigningSupport.choices.Nonempty) :
    SampleableType SigningSimulation.Supported := by
  letI := SigningSimulation.supported_nonempty present
  exact FiberSimulation.indexSampler

/-- The public simulator uses a fixed uniform supported assignment. Its
distribution does not depend on secret cells, offsets, or hidden replies. -/
noncomputable def assignments (present : SigningSupport.choices.Nonempty)
    (_publicKey : Fin 113 → Item) : ProbComp SigningFibers.Assignment :=
  Subtype.val <$> @uniformSample SigningSimulation.Supported (labelSampler present)

noncomputable def simulator (lengths : Fin 8 → Nat) (present : SigningSupport.choices.Nonempty) :=
  DisclosedFibers.simulator lengths (assignments present)

@[instance_reducible] noncomputable def fiberSampler (setup : Setup) (lengths : Fin 8 → Nat)
    (valid : ∀ index, 30 ≤ lengths index) (bounded : ∀ index, lengths index ≤ 59)
    (assignment : SigningFibers.Assignment) :
    SampleableType ↥(assignmentWords setup.cells setup.noise lengths assignment) := by
  letI : Nonempty ↥(assignmentWords setup.cells setup.noise lengths assignment) :=
    let present := Finset.card_pos.mp (assignmentWords_card_pos setup.cells setup.noise lengths assignment valid bounded)
    ⟨⟨present.choose, present.choose_spec⟩⟩
  exact SampleableType.ofFintype _

private theorem uniform_law {α : Type} (left right : SampleableType α) :
    @uniformSample α left =ᵈ @uniformSample α right := by
  let : MeasurableSpace α := ⊤
  exact EvalDistEq.of_evalDist_eq (SampleableType.evalDist_uniformSample_inst_irrel left right)

private theorem sigma_sampler_law {Index : Type} {Fiber : Index → Type}
    [Fintype Index] [Nonempty Index] [∀ index, Fintype (Fiber index)] [∀ index, Nonempty (Fiber index)]
    (labels : SampleableType Index) (fibers : ∀ index, SampleableType (Fiber index)) :
    (do let index ← @uniformSample Index labels
        let value ← @uniformSample (Fiber index) (fibers index)
        pure (⟨index, value⟩ : Sigma Fiber)) =ᵈ FiberSimulation.simulate := by
  refine ((uniform_law labels FiberSimulation.indexSampler).bind_left
    (fun index => do
      let value ← @uniformSample (Fiber index) (fibers index)
      pure (⟨index, value⟩ : Sigma Fiber))).trans ?_
  unfold FiberSimulation.simulate
  apply EvalDistEq.bind_right
  intro index
  simpa only [map_eq_bind_pure_comp, Function.comp_def] using
    (uniform_law (fibers index) (FiberSimulation.fiberSampler index)).map (Sigma.mk index)

/-- On a generated setup, the actual request-only simulator has the full
benchmark law, including all eleven actual replies and all original words. -/
theorem simulator_generated_law (secrets : ProbComp (Fin 113 → Item)) (lengths : Fin 8 → Nat)
    (puzzleCheck : (Fin 113 → Item) → WordBlock → Payload → Bool)
    (present : SigningSupport.choices.Nonempty)
    (valid : ∀ index, 30 ≤ lengths index) (bounded : ∀ index, lengths index ≤ 59)
    (oracle : UpstreamTable) (key : Key) (setup : Setup) (represented : Represents key setup) :
    ((construction secrets lengths puzzleCheck).simOut oracle key <$> simulator lengths present key.2) =ᵈ
      ((fun result : SigningSimulation.Accepted setup.cells setup.noise lengths =>
        some (honestPayload secrets oracle key result.1.val, result.2.val)) <$>
          SigningSimulation.simulate setup.cells setup.noise lengths present valid bounded) := by
  let := SigningSimulation.supported_nonempty present
  let := SigningSimulation.fiber_nonempty setup.cells setup.noise lengths valid bounded
  have output := DisclosedFibers.simulator_generated_output lengths (assignments present) secrets
    (construction secrets lengths puzzleCheck) rfl oracle key setup.cells setup.noise represented valid bounded
    (fiberSampler setup lengths valid bounded)
  have source := (sigma_sampler_law (Fiber := SigningSimulation.Fiber setup.cells setup.noise lengths)
    (labelSampler present) (fun label => fiberSampler setup lengths valid bounded label.val)).map
      (fun result => some (honestPayload secrets oracle key result.1.val, result.2.val))
  refine output.trans ?_
  simpa only [assignments, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind,
    SigningSimulation.simulate] using source

theorem simulator_event (secrets : ProbComp (Fin 113 → Item)) (lengths : Fin 8 → Nat)
    (puzzleCheck : (Fin 113 → Item) → WordBlock → Payload → Bool)
    (present : SigningSupport.choices.Nonempty)
    (valid : ∀ index, 30 ≤ lengths index) (bounded : ∀ index, lengths index ≤ 59)
    (oracle : UpstreamTable) (key : Key) (setup : Setup) (represented : Represents key setup)
    (event : Set (Payload × WordBlock)) :
    Pr{let tree ← simulator lengths present key.2}[
      ∃ output ∈ (construction secrets lengths puzzleCheck).simOut oracle key tree, output ∈ event] =
      Pr{let result ← SigningSimulation.simulate setup.cells setup.noise lengths present valid bounded}[
        (honestPayload secrets oracle key result.1.val, result.2.val) ∈ event] := by
  have law := (simulator_generated_law secrets lengths puzzleCheck present valid bounded oracle key setup represented).prEvent_eq
    (fun output => ∃ value ∈ output, value ∈ event)
  simpa only [prEvent_map, Option.mem_some_iff, exists_eq_left'] using law

theorem sourcePayload_event (secrets : ProbComp (Fin 113 → Item)) (oracle : UpstreamTable) (key : Key)
    (setup : Setup) (lengths : Fin 8 → Nat) (words : WordBlock) (event : Set (Payload × WordBlock)) :
    (∃ payload, sourcePayload secrets oracle key setup lengths words = some payload ∧ (payload, words) ∈ event) ↔
      SigningSimulation.Released setup.cells setup.noise lengths
        (fun output words => (honestPayload secrets oracle key (assignmentOfList output), words) ∈ event) words := by
  unfold sourcePayload SigningSimulation.Released
  simp only [Option.map_eq_some_iff]
  constructor
  · rintro ⟨payload, ⟨output, returned, same⟩, member⟩
    exact ⟨output, returned, same ▸ member⟩
  · rintro ⟨output, returned, member⟩
    exact ⟨_, ⟨output, returned, rfl⟩, member⟩

/-- Literal universal domination: honest generated setups use the proved
source density; all off-guard oracle/key pairs have zero signing mass. -/
theorem dominates (secrets : ProbComp (Fin 113 → Item)) (lengths : Fin 8 → Nat)
    (puzzleCheck : (Fin 113 → Item) → WordBlock → Payload → Bool)
    (present : SigningSupport.choices.Nonempty)
    (valid : ∀ index, 30 ≤ lengths index) (bounded : ∀ index, lengths index ≤ 59)
    (oracle : UpstreamTable) (key : Key) (event : Set (Payload × WordBlock)) :
    Pr{let words ← $ᵗ WordBlock}[
      ∃ payload, (construction secrets lengths puzzleCheck).search oracle key words = some payload ∧
        (payload, words) ∈ event] ≤
      SigningSimulation.factor * Pr{let words ← $ᵗ WordBlock}[
        ((construction secrets lengths puzzleCheck).search oracle key words).isSome] *
        Pr{let tree ← simulator lengths present ((construction secrets lengths puzzleCheck).base.pk key)}[
          ∃ output ∈ (construction secrets lengths puzzleCheck).simOut oracle key tree, output ∈ event] := by
  classical
  by_cases guarded : Guard oracle key
  · let setup := chosen oracle key guarded
    have represented := chosen_represents oracle key guarded
    have mass := SigningSimulation.source_mass_le setup.cells setup.noise lengths present valid bounded inferInstance
      (fun output words => (honestPayload secrets oracle key (assignmentOfList output), words) ∈ event)
    have source : ∀ words, (construction secrets lengths puzzleCheck).search oracle key words =
        sourcePayload secrets oracle key setup lengths words :=
      search_on_guard secrets lengths bounded oracle key guarded setup represented
    simp only [source, sourcePayload_event] at ⊢
    have success : ∀ words, (sourcePayload secrets oracle key setup lengths words).isSome =
        (NonceSearch.checkedAttempt setup.cells setup.noise lengths words).isSome := by
      intro words
      simp only [sourcePayload, Option.isSome_map]
    simp only [success]
    rw [construction_pk, simulator_event secrets lengths puzzleCheck present valid bounded oracle key setup represented event]
    simpa only [assignmentOfList_ofFn] using mass
  · have impossible : ∀ words payload,
        (construction secrets lengths puzzleCheck).search oracle key words ≠ some payload := by
      intro words payload
      rw [show (construction secrets lengths puzzleCheck).search oracle key words = none from
        search_off_guard secrets lengths oracle key guarded words]
      simp
    exact (le_of_eq (prEvent_eq_zero_of_forall_not _ _
      (fun words ⟨payload, returned, _⟩ => impossible words payload returned))).trans zero_le

/-- The actual request-only simulator satisfies both fields of the pinned
upstream Simulatable structure. This theorem has no target-density premise. -/
theorem simulatable (secrets : ProbComp (Fin 113 → Item)) (lengths : Fin 8 → Nat)
    (puzzleCheck : (Fin 113 → Item) → WordBlock → Payload → Bool)
    (present : SigningSupport.choices.Nonempty)
    (valid : ∀ index, 30 ≤ lengths index) (bounded : ∀ index, lengths index ≤ 59) :
    (construction secrets lengths puzzleCheck).Simulatable (simulator lengths present) SigningSimulation.factor := by
  refine ⟨?_, dominates secrets lengths puzzleCheck present valid bounded⟩
  exact DisclosedFibers.construction_requests lengths (assignments present) secrets
    (construction secrets lengths puzzleCheck) rfl rfl

theorem simulator_within (lengths : Fin 8 → Nat) (present : SigningSupport.choices.Nonempty)
    (publicKey : Fin 113 → Item)
    (tree : SimTree UpstreamInput Item Entry Value 11 (Payload × WordBlock))
    (member : tree ∈ support (simulator lengths present publicKey)) : tree.Within 0 :=
  DisclosedFibers.simulator_within lengths (assignments present) publicKey tree member

theorem search_requires_guard (secrets : ProbComp (Fin 113 → Item)) (lengths : Fin 8 → Nat)
    (oracle : UpstreamTable) (key : Key) (words : WordBlock) (payload : Payload)
    (returned : search secrets lengths oracle key words = some payload) : Guard oracle key := by
  classical
  by_contra absent
  rw [search_off_guard secrets lengths oracle key absent words] at returned
  contradiction

/-- The guarded signer releases exactly a source-supported signed vector
with its original challenge and the actual base signature, in either
generated representation of the same key bytes. -/
theorem search_output_iff (secrets : ProbComp (Fin 113 → Item)) (lengths : Fin 8 → Nat)
    (bounded : ∀ index, lengths index ≤ 59) (oracle : UpstreamTable) (key : Key)
    (guard : Guard oracle key) (setup : Setup) (represented : Represents key setup)
    (words : WordBlock) (payload : Payload) :
    search secrets lengths oracle key words = some payload ↔
      ∃ assignment ∈ SigningSupport.choices,
        words ∈ assignmentWords setup.cells setup.noise lengths assignment ∧
        payload = honestPayload secrets oracle key assignment := by
  rw [search_on_guard secrets lengths bounded oracle key guard setup represented words]
  unfold sourcePayload
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨output, returned, same⟩
    obtain ⟨assignment, layout, member, allowed⟩ :=
      SigningSupport.checkedAttempt_output setup.cells setup.noise lengths bounded words output returned
    rw [layout, assignmentOfList_ofFn] at same
    exact ⟨assignment, allowed, member, same.symm⟩
  · rintro ⟨assignment, allowed, member, rfl⟩
    refine ⟨List.ofFn assignment,
      (SigningSupport.checkedAttempt_eq_some_iff setup.cells setup.noise lengths bounded words assignment).mpr
        ⟨member, allowed⟩, ?_⟩
    rw [assignmentOfList_ofFn]

end PQSBImprove.Security.GuardedSigning
