/- Actual base-signature requests for the source-supported PQSB assignment.
The first source tag plan and its cap are retained. The request tree is total
even when the guard fails or the supplied key/oracle is inconsistent: all
eleven component slots are legally requested exactly once and the actual
oracle replies are returned. Off-guard payload validity is not asserted.

This discharges the request-tree obligation used by literal Construction
packaging. It does not assume ForgerBound, Simulatable domination, or the
desired protocol security theorem. -/
import PQSBImprove.Generator.SigningSupport
import PQSBImprove.Security.ByteChainSecurity
import PQSBImprove.Security.Payload
import Introspection.Script.Basic

namespace PQSBImprove.Security.ConstructionRequests
open OracleComp OracleSpec Introspection.Malleable Introspection.Script
open TypedHashChain Generator

section Collect
variable {X V K P N S A : Type} {count : Nat}

/-- Collect actual component-oracle replies in the supplied slot order. No
query to the base hash oracle is made by this helper. -/
def collect (selections : Fin count → N) (finish : (Fin count → S) → A) :
    List (Fin count) → (Fin count → S) → SimTree X V N S count A
  | [], values => .done (finish values)
  | slot :: rest, values => .request slot (selections slot)
      (fun answer => collect selections finish rest (Function.update values slot answer))

theorem collect_within (selections : Fin count → N) (finish : (Fin count → S) → A)
    (slots : List (Fin count)) (values : Fin count → S) :
    (collect (X := X) (V := V) selections finish slots values).Within 0 := by
  induction slots generalizing values with
  | nil => exact .done _ _
  | cons slot rest ih => exact .request _ _ _ _ (fun answer => ih _)

def fill (slots : List (Fin count)) (before after : Fin count → S) : Fin count → S :=
  fun slot => if slot ∈ slots then after slot else before slot

def record (slots : List (Fin count)) (selections : Fin count → N) (answers : Fin count → S)
    (before : Requests N S count) : Requests N S count :=
  fun slot => if slot ∈ slots then some (selections slot, answers slot) else before slot

theorem fill_cons (slot : Fin count) (slots : List (Fin count)) (before after : Fin count → S) :
    fill slots (Function.update before slot (after slot)) after = fill (slot :: slots) before after := by
  funext index
  by_cases same : index = slot
  · subst index
    simp [fill]
  · simp [fill, same]

theorem record_cons (slot : Fin count) (slots : List (Fin count)) (selections : Fin count → N)
    (answers : Fin count → S) (before : Requests N S count) :
    record slots selections answers (Function.update before slot (some (selections slot, answers slot))) =
      record (slot :: slots) selections answers before := by
  funext index
  by_cases same : index = slot
  · subst index
    simp [record]
  · simp [record, same]

/-- A legal distinct-slot collection returns its exact filled answer vector
and exact updated request transcript for every oracle and every key. -/
theorem collect_run (scheme : Scheme X V K P N S count) (oracle : X → V) (key : K)
    (selections : Fin count → N) (finish : (Fin count → S) → A)
    (allowed : ∀ asked slot, scheme.allowed asked slot (selections slot) = true)
    (slots : List (Fin count)) (distinct : slots.Nodup) (values : Fin count → S)
    (transcript : Requests N S count) (fresh : ∀ slot ∈ slots, transcript slot = none) :
    (collect selections finish slots values).run scheme oracle key transcript =
      some (finish (fill slots values (fun slot => scheme.sign oracle key slot (selections slot))),
        record slots selections (fun slot => scheme.sign oracle key slot (selections slot)) transcript) := by
  induction slots generalizing values transcript with
  | nil => rfl
  | cons slot rest ih =>
    have absent := fresh slot (by simp)
    have noRepeat := List.nodup_cons.mp distinct
    simp only [collect, SimTree.run, absent, Option.isNone_none, allowed, Bool.true_and,
      ↓reduceIte]
    rw [ih noRepeat.2]
    · rw [fill_cons slot rest values (fun slot => scheme.sign oracle key slot (selections slot)),
        record_cons slot rest selections (fun slot => scheme.sign oracle key slot (selections slot)) transcript]
    · intro next member
      have different : next ≠ slot := by
        intro equal
        exact noRepeat.1 (equal ▸ member)
      rw [Function.update_of_ne different]
      exact fresh next (by simp [member])

theorem collect_all_run (scheme : Scheme X V K P N S count) (oracle : X → V) (key : K)
    (selections : Fin count → N) (finish : (Fin count → S) → A)
    (allowed : ∀ asked slot, scheme.allowed asked slot (selections slot) = true)
    (values : Fin count → S) :
    (collect selections finish (List.finRange count) values).run scheme oracle key Requests.empty =
      some (finish (fun slot => scheme.sign oracle key slot (selections slot)),
        fun slot => some (selections slot, scheme.sign oracle key slot (selections slot))) := by
  have filled : fill (List.finRange count) values (fun slot => scheme.sign oracle key slot (selections slot)) =
      fun slot => scheme.sign oracle key slot (selections slot) := by
    funext slot
    simp [fill]
  have recorded : record (List.finRange count) selections (fun slot => scheme.sign oracle key slot (selections slot))
      Requests.empty = fun slot => some (selections slot, scheme.sign oracle key slot (selections slot)) := by
    funext slot
    simp [record]
  rw [collect_run scheme oracle key selections finish allowed (List.finRange count)
    (List.nodup_finRange count) values Requests.empty (fun _ _ => rfl), filled, recorded]

end Collect

abbrev Entry := HashChain.Sel 113 1
abbrev Value := HashChain.Val Item Item
abbrev Key := ByteChainSecurity.Key
abbrev Assignment := SigningFibers.Assignment

def openings (assignment : Assignment) : Fin 8 → Fin 113 := fun index => (assignment index).2

def firstPlan (assignment : Assignment) : Option TagPlanning.Plan :=
  TagPlanning.plan (openings assignment) 1

/-- The fallback only makes the request tree total. It cannot turn a failed
first plan into a supported source assignment. -/
def tags (assignment : Assignment) : Fin 3 → Fin 113 :=
  ((firstPlan assignment).map (fun plan => plan.solution.tags)).getD (fun _ => 0)

def guard (assignment : Assignment) : Bool := SigningSupport.entryAllowed (openings assignment)

theorem guard_iff (assignment : Assignment) : guard assignment = true ↔ assignment ∈ SigningSupport.choices := by
  rw [SigningSupport.mem_choices]
  simp only [guard, SigningSupport.entryAllowed, Bool.and_eq_true, decide_eq_true_eq,
    List.map_ofFn]
  rfl

theorem missing_plan_rejected (assignment : Assignment) (missing : firstPlan assignment = none) :
    guard assignment = false := by
  simp only [firstPlan] at missing
  simp only [guard, SigningSupport.entryAllowed, TagPlanning.checkEntries,
    TagPlanning.decodeEntries_ofFn, missing, Option.any_none, Bool.and_false]

theorem over_cap_rejected (assignment : Assignment) (plan : TagPlanning.Plan)
    (first : firstPlan assignment = some plan) (over : 1 < plan.count) : guard assignment = false := by
  change TagPlanning.plan (openings assignment) 1 = some plan at first
  simp only [guard, SigningSupport.entryAllowed, TagPlanning.checkEntries,
    TagPlanning.decodeEntries_ofFn, first, Option.any_some, show ¬ plan.count ≤ 1 by omega,
    decide_false, Bool.and_false]

attribute [local irreducible] PQSB.tagArrangementCount PQSB.TagAccepts SigningSupport.choices

theorem supported_plan (assignment : Assignment) (supported : assignment ∈ SigningSupport.choices) :
    ∃ plan, firstPlan assignment = some plan ∧ plan.count ≤ 1 ∧
      tags assignment = plan.solution.tags ∧
      PQSB.TagAccepts 113 (openings assignment) (tags assignment) ∧
      PQSB.tagArrangementCount 113 (Finset.univ.image (openings assignment))
        (Finset.univ.image (tags assignment)) = 1 := by
  have checked := ((SigningSupport.mem_choices assignment).mp supported).2
  rw [List.map_ofFn] at checked
  obtain ⟨selected, plan, decoded, planned, capped⟩ := (TagPlanning.checkEntries_iff _ 1).mp checked
  rw [TagPlanning.decodeEntries_ofFn] at decoded
  have selectedEq : selected = openings assignment := (Option.some.inj decoded).symm
  subst selected
  have first : firstPlan assignment = some plan := planned
  have tagEq : tags assignment = plan.solution.tags := by
    simp only [tags, first, Option.map_some, Option.getD_some]
  refine ⟨plan, first, capped, tagEq, ?_, ?_⟩
  · rw [tagEq]
    exact (TagPlanning.plan_sound _ 1 plan planned).2.1
  · rw [tagEq]
    exact TagPlanning.plan_cap_one _ plan planned capped

def selections (assignment : Assignment) : Fin 11 → Entry :=
  fun position => Fin.addCases (motive := fun _ => Entry)
    (fun index : Fin 8 => (openings assignment index, 0))
    (fun index : Fin 3 => (tags assignment index, 1)) position

@[simp] theorem selections_opening (assignment : Assignment) (index : Fin 8) :
    selections assignment (index.castAdd 3) = (openings assignment index, 0) := by
  simp only [selections, Fin.addCases_left]

@[simp] theorem selections_tag (assignment : Assignment) (index : Fin 3) :
    selections assignment (index.natAdd 8) = (tags assignment index, 1) := by
  simp only [selections, Fin.addCases_right]

theorem selections_allowed (assignment : Assignment) (asked : Fin 11 → Option Entry) (slot : Fin 11) :
    ChainAdapter.allowed asked slot (selections assignment slot) = true := by
  unfold ChainAdapter.allowed
  apply decide_eq_true_eq.mpr
  refine Fin.addCases (m := 8) (n := 3) (fun index => ?_) (fun index => ?_) slot
  · simp only [selections_opening, ChainAdapter.componentDepth, Fin.addCases_left]
  · simp only [selections_tag, ChainAdapter.componentDepth, Fin.addCases_right]

theorem selections_admissible (assignment : Assignment) (supported : assignment ∈ SigningSupport.choices) :
    ChainAdapter.admissible (selections assignment) = true := by
  obtain ⟨_, _, _, _, accepted, _⟩ := supported_plan assignment supported
  unfold ChainAdapter.admissible
  apply decide_eq_true_eq.mpr
  exact ⟨fun index => by simp, fun index => by simp, by simpa only [selections_opening, selections_tag] using accepted⟩

structure Payload where
  assignment : Assignment
  values : Fin 11 → Value

def Payload.baseOf (payload : Payload) : (Fin 11 → Entry) × (Fin 11 → Value) :=
  (selections payload.assignment, payload.values)

def Payload.full (payload : Payload) : Requests Entry Value 11 :=
  fun slot => some (payload.baseOf.1 slot, payload.baseOf.2 slot)

/-- The secret sampler does not affect request execution. The underlying
scheme is the literal pinned hash-chain scheme, with the actual PQSB slots. -/
def base (secrets : ProbComp (Fin 113 → Item)) :
    Scheme UpstreamInput Item Key (Fin 113 → Item) Entry Value 11 :=
  HashChain.scheme secrets ChainAdapter.allowed ChainAdapter.admissible (by decide : 0 < 11)

def requestTree {Challenge : Type} (assignment : Assignment) (challenge : Challenge) :
    SimTree UpstreamInput Item Entry Value 11 (Payload × Challenge) :=
  collect (selections assignment) (fun values => (⟨assignment, values⟩, challenge))
    (List.finRange 11) (fun _ => .inl emptyItem)

theorem requestTree_within {Challenge : Type} (assignment : Assignment) (challenge : Challenge) :
    (requestTree assignment challenge).Within 0 := collect_within _ _ _ _

/-- Universal total execution, including every off-guard assignment and
every key that is outside the honest key-generation support. Replies come
from the signing oracle, not from a preinstalled reference-opening vector. -/
theorem requestTree_run {Challenge : Type} (secrets : ProbComp (Fin 113 → Item))
    (oracle : UpstreamTable) (key : Key) (assignment : Assignment) (challenge : Challenge) :
    (requestTree assignment challenge).run (base secrets) oracle key Requests.empty =
      some ((⟨assignment, fun slot => (base secrets).sign oracle key slot (selections assignment slot)⟩,
        challenge), fun slot => some (selections assignment slot,
          (base secrets).sign oracle key slot (selections assignment slot))) :=
  collect_all_run (base secrets) oracle key (selections assignment)
    (fun values => ((⟨assignment, values⟩ : Payload), challenge))
    (selections_allowed assignment) (fun _ => .inl emptyItem)

theorem requestTree_full {Challenge : Type} (secrets : ProbComp (Fin 113 → Item))
    (oracle : UpstreamTable) (key : Key) (assignment : Assignment) (challenge : Challenge) :
    ∃ payload, (requestTree assignment challenge).run (base secrets) oracle key Requests.empty =
      some ((payload, challenge), payload.full) ∧ payload.assignment = assignment ∧
      payload.values = fun slot => (base secrets).sign oracle key slot (selections assignment slot) := by
  exact ⟨⟨assignment, _⟩, requestTree_run secrets oracle key assignment challenge, rfl, rfl⟩

def honestPayload (secrets : ProbComp (Fin 113 → Item)) (oracle : UpstreamTable) (key : Key)
    (assignment : Assignment) : Payload :=
  ⟨assignment, fun slot => (base secrets).sign oracle key slot (selections assignment slot)⟩

theorem honest_opening (secrets : ProbComp (Fin 113 → Item)) (oracle : UpstreamTable)
    (key : Key) (assignment : Assignment) (index : Fin 8) :
    (honestPayload secrets oracle key assignment).values (index.castAdd 3) =
      .inl (key.1 (openings assignment index)) := by
  simp only [honestPayload, selections_opening, base, HashChain.sign_eq]
  rfl

theorem honest_tag (secrets : ProbComp (Fin 113 → Item)) (oracle : UpstreamTable)
    (key : Key) (assignment : Assignment) (index : Fin 3) :
    (honestPayload secrets oracle key assignment).values (index.natAdd 8) =
      .inr (oracle (.inl (key.1 (tags assignment index)))) := by
  simp only [honestPayload, selections_tag, base, HashChain.sign_eq]
  rfl

/-- Arbitrary public-key-dependent assignment/challenge sampling is lifted
to actual request trees. Its probability law is not constrained here; the
separate signing-fiber theorem supplies the concrete simulator law. -/
def simulator {Challenge : Type}
    (sample : (Fin 113 → Item) → ProbComp (Assignment × Challenge)) :
    Simulator UpstreamInput Item (Fin 113 → Item) Entry Value 11 Payload Challenge :=
  fun publicKey => (fun result => requestTree result.1 result.2) <$> sample publicKey

theorem simulator_requests {Challenge : Type} (secrets : ProbComp (Fin 113 → Item))
    (sample : (Fin 113 → Item) → ProbComp (Assignment × Challenge))
    (oracle : UpstreamTable) (key : Key)
    (tree : SimTree UpstreamInput Item Entry Value 11 (Payload × Challenge))
    (member : tree ∈ support (simulator sample ((base secrets).pk key))) :
    ∃ payload challenge, tree.run (base secrets) oracle key Requests.empty =
      some ((payload, challenge), payload.full) := by
  simp only [simulator, support_map, Set.mem_image] at member
  obtain ⟨⟨assignment, challenge⟩, _, rfl⟩ := member
  exact ⟨honestPayload secrets oracle key assignment, challenge,
    requestTree_run secrets oracle key assignment challenge⟩

theorem simulator_within {Challenge : Type}
    (sample : (Fin 113 → Item) → ProbComp (Assignment × Challenge)) (publicKey : Fin 113 → Item)
    (tree : SimTree UpstreamInput Item Entry Value 11 (Payload × Challenge))
    (member : tree ∈ support (simulator sample publicKey)) : tree.Within 0 := by
  simp only [simulator, support_map, Set.mem_image] at member
  obtain ⟨⟨assignment, challenge⟩, _, rfl⟩ := member
  exact requestTree_within assignment challenge

/-- This is exactly the universal `requests` field of the pinned
Construction.Simulatable structure for any construction using this base and
payload projection. No domination premise is used to obtain it. -/
theorem construction_requests {Challenge : Type} (secrets : ProbComp (Fin 113 → Item))
    (construction : Construction UpstreamInput Item Key (Fin 113 → Item) Entry Value 11 Challenge Payload)
    (sameBase : construction.base = base secrets) (sameProjection : construction.baseOf = Payload.baseOf)
    (sample : (Fin 113 → Item) → ProbComp (Assignment × Challenge)) :
    ∀ oracle key, ∀ tree ∈ support (simulator sample (construction.base.pk key)),
      ∃ payload challenge, tree.run construction.base oracle key Requests.empty =
        some ((payload, challenge), construction.full payload) := by
  intro oracle key tree member
  rw [sameBase] at member ⊢
  obtain ⟨payload, challenge, ran⟩ := simulator_requests secrets sample oracle key tree member
  refine ⟨payload, challenge, ?_⟩
  have fullEq : construction.full payload = payload.full := by
    funext slot
    change some ((construction.baseOf payload).1 slot, (construction.baseOf payload).2 slot) = _
    rw [sameProjection]
    rfl
  rw [fullEq]
  exact ran

theorem construction_simOut {Challenge : Type} (secrets : ProbComp (Fin 113 → Item))
    (construction : Construction UpstreamInput Item Key (Fin 113 → Item) Entry Value 11 Challenge Payload)
    (sameBase : construction.base = base secrets)
    (oracle : UpstreamTable) (key : Key) (assignment : Assignment) (challenge : Challenge) :
    construction.simOut oracle key (requestTree assignment challenge) =
      some (honestPayload secrets oracle key assignment, challenge) := by
  rw [Construction.simOut, sameBase, requestTree_run]
  rfl

/-- All-event transport can now retain the complete payload and challenge:
the simulator's output is the sampled assignment filled with exactly the
eleven base signing replies from the same oracle and key. -/
theorem simulator_output {Challenge : Type} (secrets : ProbComp (Fin 113 → Item))
    (construction : Construction UpstreamInput Item Key (Fin 113 → Item) Entry Value 11 Challenge Payload)
    (sameBase : construction.base = base secrets)
    (sample : (Fin 113 → Item) → ProbComp (Assignment × Challenge))
    (oracle : UpstreamTable) (key : Key) :
    (construction.simOut oracle key <$> simulator sample (construction.base.pk key)) =
      ((fun result => some (honestPayload secrets oracle key result.1, result.2)) <$>
        sample (construction.base.pk key)) := by
  simp only [simulator, Functor.map_map]
  congr 1
  funext result
  exact construction_simOut secrets construction sameBase oracle key result.1 result.2

end PQSBImprove.Security.ConstructionRequests
