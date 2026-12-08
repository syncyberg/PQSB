/- Authentic opening provenance or an explicit collision from the accepted transcript. -/
module
public import PQSBImprove.Segwit.CurveSoundness
public import PQSBImprove.Curve.Fibers

@[expose] public section
namespace PQSBImprove.Segwit
open Selection Encoding

/-- A reference opening used to construct the lock. Its integer scalars and
hash-type byte are constrained at the original encoded-signature level. -/
structure ReferenceOpening where
  bytes : Bytes
  signature : Signature
  parsed : parseSignature bytes = some signature
  inRange : signature.InRange
  fixedR : signature.r = PQSB.secpR
  sighashAll : signature.hashType = 1

/-- Every pool entry commits to an opening, including entries later used as tags.
The pinned generator's tag preimage is SHA256 of that same opening. -/
def referencePool (hash : Bool → Bytes → Fin 20 → UInt8)
    (references : Fin 113 → ReferenceOpening) : Bytecode.CommitmentPool :=
  fun i => hash true (references i).bytes

def OpeningReferences (references : Fin 113 → ReferenceOpening) (frames : List Frame) : Prop :=
  ∀ i : Fin 8, ∃ j : Fin 113, ∃ frame,
    frames[i.val]? = some frame ∧ frame.opening = (references j).bytes

/-- Both unequal inputs are identified in the actual gate transcript and the
committed reference pool. This is a concrete collision witness, not an assumed
absence of collisions or an unqualified existential over all hash inputs. -/
def OpeningCollision (hash : Bool → Bytes → Fin 20 → UInt8)
    (references : Fin 113 → ReferenceOpening) (frames : List Frame) : Prop :=
  ∃ i : Fin 8, ∃ j : Fin 113, ∃ frame,
    frames[i.val]? = some frame ∧ frame.opening ≠ (references j).bytes ∧
      hash true frame.opening = hash true (references j).bytes

theorem takeSigned_selected_mem {pool rest : Stack} {depth : Int} {selected : Bytes}
    (run : takeSigned pool depth = some (selected, rest)) : selected ∈ pool := by
  unfold takeSigned at run
  split at run
  · exact List.mem_of_getElem? (removeAt_of_takeAtDepth run).erase.1
  · contradiction

theorem poolRun_selected_mem {pool rest selected : Stack} {depths : List (Int × Nat)}
    (run : poolRun pool depths = some (selected, rest)) : ∀ value ∈ selected, value ∈ pool := by
  induction depths generalizing pool selected with
  | nil =>
    have empty : selected = [] := (by simpa [poolRun] using run : [] = selected ∧ pool = rest).1.symm
    simp [empty]
  | cons pair depths ih =>
    rcases pair with ⟨raw, above⟩
    unfold poolRun at run
    cases first : takeSigned pool (raw - above) with
    | none => simp [first] at run
    | some pair =>
      rcases pair with ⟨value, next⟩
      cases tail : poolRun next depths with
      | none => simp [first, tail] at run
      | some pair =>
        rcases pair with ⟨values, finalPool⟩
        obtain ⟨rfl, rfl⟩ := (by simpa [first, tail] using run :
          value :: values = selected ∧ finalPool = rest)
        intro candidate member
        rcases List.mem_cons.mp member with rfl | member
        · exact takeSigned_selected_mem first
        · exact takeSigned_subset first candidate (ih tail candidate member)

theorem regroup_opening_mem {selected rest finalPool : Stack}
    {es : Fin 8 → Bytes} {ts : Fin 3 → Bytes}
    (regrouped : regroup (selected, rest) = some (es, ts, finalPool)) (i : Fin 8) : es i ∈ selected := by
  unfold regroup at regrouped
  split at regrouped
  · cases regrouped
    fin_cases i <;> simp_all
  · contradiction

/-- Selection membership follows from the actual depth run even when pool
commitments repeat; the entry-based model's Nodup premise is unnecessary. -/
theorem tagPoolRunDepth_opening_mem {pool rest : Stack} {w : Fin 8 → Nat}
    {es : Fin 8 → Bytes} {ts : Fin 3 → Bytes}
    (run : PQSB.tagPoolRunDepth pool w = some (es, ts, rest)) (i : Fin 8) : es i ∈ pool := by
  rw [← regroup_poolRun] at run
  obtain ⟨⟨selected, remaining⟩, selectedRun, regrouped⟩ := Option.bind_eq_some_iff.mp run
  exact poolRun_selected_mem selectedRun (es i) (regroup_opening_mem regrouped i)

/-- Accepted opening hashes identify their reference bytes, or expose a
collision between one gate opening and one committed reference opening. -/
theorem openings_reference_or_collision
    (hash : Bool → Bytes → Fin 20 → UInt8) (references : Fin 113 → ReferenceOpening)
    {witness : Stack} {frames : List Frame} {w : Fin 8 → Nat}
    {es : Fin 8 → Bytes} {ts : Fin 3 → Bytes} {rest : Stack}
    (run : PQSB.tagPoolRunDepth (Bytecode.poolBytes (referencePool hash references)) w = some (es, ts, rest))
    (bound : OpeningsBound (fun mode bytes => List.ofFn (hash mode bytes)) witness frames es) :
    OpeningReferences references frames ∨ OpeningCollision hash references frames := by
  classical
  by_cases collision : OpeningCollision hash references frames
  · exact Or.inr collision
  · left
    intro i
    obtain ⟨frame, atFrame, _, checked⟩ := bound i
    have membership := tagPoolRunDepth_opening_mem run i
    obtain ⟨j, committed⟩ := List.mem_ofFn.mp membership
    change List.ofFn (hash true (references j).bytes) = es i at committed
    have equalHashes : hash true frame.opening = hash true (references j).bytes := by
      exact List.ofFn_inj.mp (checked.trans committed.symm)
    refine ⟨j, frame, atFrame, ?_⟩
    by_contra unequal
    exact collision ⟨i, j, frame, atFrame, unequal, equalHashes⟩

theorem ReferenceOpening.parsed_eq {reference : ReferenceOpening} {bytes : Bytes} {signature : Signature}
    (same : bytes = reference.bytes) (parsed : parseSignature bytes = some signature) :
    signature = reference.signature := by
  rw [same, reference.parsed] at parsed
  exact (Option.some.inj parsed).symm

end PQSBImprove.Segwit
