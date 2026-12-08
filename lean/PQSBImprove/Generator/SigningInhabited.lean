/- An explicit supported source assignment. The pinned upstream example is
checked against our source-shaped first-plan cap gate, not substituted for the
plan actually selected by that gate. This supplies nonemptiness for finite
signer simulation without an external key/setup assumption. -/
import PQSBImprove.Generator.SigningSupport
import PQSBImprove.Generator.ArrangementExact
import PQSBImprove.Generator.TagPlanningCompleteness

namespace PQSBImprove.Generator.SigningInhabited
set_option maxRecDepth 8192
open SigningFibers SigningSupport

attribute [local irreducible] SigningSupport.choices PQSB.TagAccepts PQSB.tagArrangementCount

/-- All eight signs may be positive; the public gate depends only on entries. -/
def exampleAssignment : Assignment := fun index => (false, PQSB.tagExample index)

/-- The source's first solution has the unique accepted tag vector. -/
theorem example_tags (solution : TagPlanning.Solution)
    (solved : TagPlanning.solveTags PQSB.tagExample = some solution) :
    solution.tags = PQSB.tagExampleTags := by
  have accepted := (TagPlanning.solveTags_sound _ _ solved).2
  have member : solution.tags ∈ Finset.univ.filter
      (fun tags => PQSB.TagAccepts 113 PQSB.tagExample tags) := by simp [accepted]
  rw [PQSB.tagExample_tags] at member
  exact Finset.mem_singleton.mp member

/-- The actual first tag plan for the upstream example passes the source cap. -/
theorem example_gate :
    TagPlanning.checkEntries (List.ofFn PQSB.tagExample) 1 = true := by
  have inhabited := (TagPlanningCompleteness.solveTags_isSome_iff PQSB.tagExample).mpr
    ⟨PQSB.tagExampleTags, PQSB.tagAccepts_example⟩
  obtain ⟨solution, solved⟩ := Option.isSome_iff_exists.mp inhabited
  have same := example_tags solution solved
  simp only [TagPlanning.checkEntries, TagPlanning.decodeEntries_ofFn,
    TagPlanning.plan, solved, Option.map_some, Option.any_some]
  simpa only [same, decide_eq_true_eq] using ArrangementExact.example_count

/-- The eight source entry occurrences are distinct. -/
theorem example_distinct : (List.ofFn PQSB.tagExample).Nodup :=
  List.nodup_ofFn.mpr (PQSB.injective_of_tagAccepts PQSB.tagAccepts_example)

/-- The source-supported assignment family is inhabited, independently of
secret offsets and independently of the subsequently sampled digest words. -/
theorem example_mem : exampleAssignment ∈ choices := by
  rw [mem_choices]
  simpa only [List.map_ofFn, exampleAssignment, Function.comp_def] using
    And.intro example_distinct example_gate

theorem choices_nonempty : choices.Nonempty := ⟨exampleAssignment, example_mem⟩

end PQSBImprove.Generator.SigningInhabited
