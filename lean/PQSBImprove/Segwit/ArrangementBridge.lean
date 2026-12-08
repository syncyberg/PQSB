/- Recover the distinct original pool occurrences used by an accepted depth run. -/
module
public import PQSBImprove.Segwit.OpeningProvenance

@[expose] public section
namespace PQSBImprove.Segwit
open Selection

theorem takeAtIdx_map {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) (pool : List α) (depth : Int) :
    PQSB.takeAtIdx (pool.map f) depth =
      (PQSB.takeAtIdx pool depth).map (fun pair => (f pair.1, pair.2.map f)) := by
  unfold PQSB.takeAtIdx
  split
  · dsimp only
    rw [List.getElem?_map]
    cases pool[depth.toNat]? <;> simp [List.eraseIdx_map]
  · rfl

set_option maxHeartbeats 2000000 in
/-- The depth model is parametric in pool values. Mapping commitments cannot
change which original occurrences the same eleven removals select. -/
theorem tagPoolRunDepth_map {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) (pool : List α) (w : Fin 8 → Nat) :
    PQSB.tagPoolRunDepth (pool.map f) w =
      (PQSB.tagPoolRunDepth pool w).map
        (fun result => (f ∘ result.1, f ∘ result.2.1, result.2.2.map f)) := by
  simp only [PQSB.tagPoolRunDepth]
  repeat'
    rw [takeAtIdx_map, Option.bind_map, Option.map_bind]
    congr 1
    funext pair
    dsimp only [Function.comp_def]
  simp only [takeAtIdx_map, Option.map_map, Function.comp_def]
  congr 1
  funext pair
  apply Prod.ext
  · funext i
    fin_cases i <;> rfl
  · apply Prod.ext
    · funext i
      fin_cases i <;> rfl
    · rfl

/-- A value-level run lifts to the same run over distinct position labels,
without assuming the commitments themselves are pairwise distinct. -/
theorem indexed_tag_selection (pool : Bytecode.CommitmentPool) {w : Fin 8 → Nat}
    {es : Fin 8 → Bytes} {ts : Fin 3 → Bytes} {rest : Stack}
    (run : PQSB.tagPoolRunDepth (Bytecode.poolBytes pool) w = some (es, ts, rest)) :
    ∃ openingIndices : Fin 8 → Fin 113, ∃ tagIndices : Fin 3 → Fin 113,
      ∃ remaining : List (Fin 113),
        PQSB.tagPoolRunDepth (List.finRange 113) w = some (openingIndices, tagIndices, remaining) ∧
        PQSB.TagAccepts 113 openingIndices tagIndices ∧
        Function.Injective openingIndices ∧ Function.Injective tagIndices ∧
        Disjoint (Finset.univ.image openingIndices) (Finset.univ.image tagIndices) ∧
        (∀ i, es i = List.ofFn (pool (openingIndices i))) ∧
        (∀ i, ts i = List.ofFn (pool (tagIndices i))) ∧
        rest = remaining.map (fun j => List.ofFn (pool j)) := by
  change PQSB.tagPoolRunDepth (List.ofFn (fun i => List.ofFn (pool i))) w = _ at run
  rw [List.ofFn_eq_map, tagPoolRunDepth_map] at run
  obtain ⟨⟨openingIndices, tagIndices, remaining⟩, indexed, same⟩ := Option.map_eq_some_iff.mp run
  obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj same
  have accepted : PQSB.TagAccepts 113 openingIndices tagIndices :=
    PQSB.tagAccepts_iff.mpr ⟨w, remaining, PQSB.tagPoolRun_of_depth (List.nodup_finRange _) indexed⟩
  exact ⟨openingIndices, tagIndices, remaining, indexed, accepted,
    PQSB.injective_of_tagAccepts accepted, PQSB.injective_tags_of_tagAccepts accepted,
    PQSB.disjoint_of_tagAccepts accepted, fun _ => rfl, fun _ => rfl, rfl⟩

theorem arrangement_of_indexed_selection {openingIndices : Fin 8 → Fin 113}
    {tagIndices : Fin 3 → Fin 113} (accepted : PQSB.TagAccepts 113 openingIndices tagIndices) :
    PQSB.IsTagArrangement 113 (Finset.univ.image openingIndices) (Finset.univ.image tagIndices)
      openingIndices tagIndices := by
  refine ⟨PQSB.injective_of_tagAccepts accepted, rfl,
    PQSB.injective_tags_of_tagAccepts accepted, ?_, accepted⟩
  intro i
  exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

end PQSBImprove.Segwit
