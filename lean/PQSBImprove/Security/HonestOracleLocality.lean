/- The honest source search and its legal component replies depend only
on the generated root SHA answers and their terminal RIPEMD images. Other
physical SHA queries remain in the shared oracle game; this lemma does not
give an adversary the honest-view table or assert its independence.
The source predicate may consequently be fixed with alpha and RIPEMD,
without fixing the complete physical base SHA table. -/
import PQSBImprove.Security.GeneratedSetup
import PQSBImprove.Security.SourceSimulation

namespace PQSBImprove.Security.HonestOracleLocality
open OracleComp OracleSpec Introspection.Malleable Introspection.Script
open TypedHashChain ConstructionRequests Generator GuardedSigning

/-- A request-only simulator retains its entire result and request record
when the actual component replies agree. No hidden hash query is allowed. -/
theorem request_run_eq {X V K P N S A : Type} {count : Nat}
    (scheme : Scheme X V K P N S count) (left right : X → V) (key : K)
    (same : ∀ slot entry, scheme.sign left key slot entry = scheme.sign right key slot entry)
    (tree : SimTree X V N S count A) (bounded : tree.Within 0)
    (requests : Requests N S count) :
    tree.run scheme left key requests = tree.run scheme right key requests := by
  induction tree generalizing requests with
  | done output => rfl
  | query input next ih => cases bounded
  | request slot entry next ih =>
    cases bounded with
    | request _ _ _ _ children =>
      simp only [SimTree.run, same slot entry]
      split
      · exact ih _ (children _) _
      · rfl

def SameRoots (left right : UpstreamTable) (key : Key) : Prop :=
  ∀ index, left (.inl (key.1 index)) = right (.inl (key.1 index))

/-- All honest component selections, not just one successful assignment,
have the same actual returned root or tag under root-query agreement. -/
theorem sign_eq (secrets : ProbComp (Fin 113 → Item)) (left right : UpstreamTable)
    (key : Key) (same : SameRoots left right key) (slot : Fin 11) (entry : Entry) :
    (base secrets).sign left key slot entry = (base secrets).sign right key slot entry := by
  rcases entry with ⟨index, depth⟩
  fin_cases depth
  · rfl
  · change (Sum.inr (left (.inl (key.1 index))) : Value) =
      Sum.inr (right (.inl (key.1 index)))
    exact congrArg (fun item : Item => (Sum.inr item : Value)) (same index)

theorem payload_eq (secrets : ProbComp (Fin 113 → Item)) (left right : UpstreamTable)
    (key : Key) (same : SameRoots left right key) (assignment : Assignment) :
    honestPayload secrets left key assignment = honestPayload secrets right key assignment := by
  unfold honestPayload
  congr 1
  funext slot
  exact sign_eq secrets left right key same slot (selections assignment slot)

theorem guard_iff (left right : UpstreamTable) (key : Key)
    (committed : HashChain.commit left key.1 = HashChain.commit right key.1) :
    Guard left key ↔ Guard right key := by
  constructor
  · intro good
    exact ⟨good.generated, good.committed.trans committed, good.distinct⟩
  · intro good
    exact ⟨good.generated, good.committed.trans committed.symm, good.distinct⟩

/-- Both successful and off-guard source results are invariant. The
chosen representation is reconciled by the existing source-refinement
theorem, so no representation choice is assumed equal. -/
theorem search_eq (secrets : ProbComp (Fin 113 → Item)) (lengths : Fin 8 → Nat)
    (bounded : ∀ index, lengths index ≤ 59) (left right : UpstreamTable) (key : Key)
    (roots : SameRoots left right key)
    (committed : HashChain.commit left key.1 = HashChain.commit right key.1)
    (words : SigningWordFibers.WordBlock) :
    search secrets lengths left key words = search secrets lengths right key words := by
  classical
  by_cases good : Guard left key
  · have other := (guard_iff left right key committed).mp good
    obtain ⟨setup, represented⟩ := good.generated
    rw [search_on_guard secrets lengths bounded left key good setup represented words,
      search_on_guard secrets lengths bounded right key other setup represented words]
    unfold sourcePayload
    congr 1
    funext output
    exact payload_eq secrets left right key roots (assignmentOfList output)
  · have absent : ¬ Guard right key := fun other => good ((guard_iff left right key committed).mpr other)
    rw [search_off_guard secrets lengths left key good, search_off_guard secrets lengths right key absent]

theorem source_search_eq (secrets : ProbComp (Fin 113 → Item)) (level : SourceSimulation.Level)
    (checker : (Fin 113 → Item) → SigningWordFibers.WordBlock → GeneralPayload.Payload → Bool)
    (left right : UpstreamTable) (key : Key) (roots : SameRoots left right key)
    (committed : HashChain.commit left key.1 = HashChain.commit right key.1)
    (words : SigningWordFibers.WordBlock) :
    (SourceSimulation.construction secrets level checker).search left key words =
      (SourceSimulation.construction secrets level checker).search right key words := by
  change (search secrets (SourceSimulation.lengths level) left key words).map GeneralPayload.embed =
    (search secrets (SourceSimulation.lengths level) right key words).map GeneralPayload.embed
  rw [search_eq secrets _ (SourceSimulation.lengths_bounded level) left right key roots committed words]

theorem source_simOut_eq (secrets : ProbComp (Fin 113 → Item)) (level : SourceSimulation.Level)
    (checker : (Fin 113 → Item) → SigningWordFibers.WordBlock → GeneralPayload.Payload → Bool)
    (left right : UpstreamTable) (key : Key) (roots : SameRoots left right key)
    (tree : SimTree UpstreamInput Item Entry Value 11
      (GeneralPayload.Payload × SigningWordFibers.WordBlock))
    (present : tree ∈ support (SourceSimulation.simulator level key.2)) :
    (SourceSimulation.construction secrets level checker).simOut left key tree =
      (SourceSimulation.construction secrets level checker).simOut right key tree := by
  change (tree.run (base secrets) left key Requests.empty).map Prod.fst =
    (tree.run (base secrets) right key Requests.empty).map Prod.fst
  rw [request_run_eq (base secrets) left right key (sign_eq secrets left right key roots)
    tree (SourceSimulation.simulator_within level key.2 tree present) Requests.empty]

theorem tables_roots (left right : Tables) (key : Key)
    (roots : ∀ index, left.1 (key.1 index) = right.1 (key.1 index)) :
    SameRoots (liftTable left) (liftTable right) key :=
  fun index => congrArg embedMiddle (roots index)

theorem tables_commit (left right : Tables) (key : Key)
    (roots : ∀ index, left.1 (key.1 index) = right.1 (key.1 index))
    (terminals : ∀ index, left.2 (embedMiddle (right.1 (key.1 index))) =
      right.2 (embedMiddle (right.1 (key.1 index)))) :
    HashChain.commit (liftTable left) key.1 = HashChain.commit (liftTable right) key.1 := by
  funext index
  rw [TypedHashChain.commit_eq, TypedHashChain.commit_eq, roots index, terminals index]

section Generated
open Selection Segwit ByteDoubleHash

/-- A table used only to interpret honest key queries. The arbitrary
32-byte fallback is never asserted equal to the physical SHA oracle. -/
def view {bound : Nat} (enough : 520 ≤ bound) (alpha : Outside32 bound → Middle)
    (ripemd : Bytes → Terminal) : Tables :=
  (fun item => if narrow : (bytes item).length = 32 then default
    else alpha ⟨ByteOracleDomains.widen enough item, narrow⟩,
   fun item => ripemd (bytes item))

def roots (cells : Equiv.Perm KeyMaterial.Cell) (offsets : KeyMaterial.Cell → KeyMaterial.Offset) :
    Fin 113 → Item := fun index => referenceItem (ReferenceKeys.references cells offsets index)

theorem view_root {bound : Nat} (enough : 520 ≤ bound) (alpha : Outside32 bound → Middle)
    (ripemd : Bytes → Terminal) (cells : Equiv.Perm KeyMaterial.Cell)
    (offsets : KeyMaterial.Cell → KeyMaterial.Offset) (index : Fin 113) :
    (view enough alpha ripemd).1 (roots cells offsets index) =
      GeneratedPool.tags (by omega : 60 ≤ bound) cells offsets alpha index := by
  have narrow : (bytes (roots cells offsets index)).length ≠ 32 := by
    simp only [roots, bytes_referenceItem, ReferenceKeys.references_bytes_length]
    decide
  change (if short : (bytes (roots cells offsets index)).length = 32 then default
    else alpha ⟨ByteOracleDomains.widen enough (roots cells offsets index), short⟩) = _
  rw [dite_eq_right narrow]
  apply congrArg alpha
  apply Subtype.ext
  exact bytes_injective bound rfl

def key {bound : Nat} (enough : 520 ≤ bound) (alpha : Outside32 bound → Middle)
    (ripemd : Bytes → Terminal) (cells : Equiv.Perm KeyMaterial.Cell)
    (offsets : KeyMaterial.Cell → KeyMaterial.Offset) : Key :=
  (roots cells offsets, fun index => embedTerminal
    (GeneratedPool.pool (by omega : 60 ≤ bound) cells offsets alpha ripemd index))

theorem view_commit {bound : Nat} (enough : 520 ≤ bound) (alpha : Outside32 bound → Middle)
    (ripemd : Bytes → Terminal) (cells : Equiv.Perm KeyMaterial.Cell)
    (offsets : KeyMaterial.Cell → KeyMaterial.Offset) :
    HashChain.commit (liftTable (view enough alpha ripemd)) (roots cells offsets) =
      (key enough alpha ripemd cells offsets).2 := by
  funext index
  rw [TypedHashChain.commit_eq, view_root]
  rfl

theorem represented {bound : Nat} (enough : 520 ≤ bound) (alpha : Outside32 bound → Middle)
    (ripemd : Bytes → Terminal) (cells : Equiv.Perm KeyMaterial.Cell)
    (offsets : KeyMaterial.Cell → KeyMaterial.Offset) :
    Represents (key enough alpha ripemd cells offsets) ⟨cells, offsets⟩ := fun _ => rfl

/-- This guard is derived from actual generated bytes and commitments.
The only remaining guard condition is public terminal injectivity. -/
theorem generated_guard {bound : Nat} (enough : 520 ≤ bound) (alpha : Outside32 bound → Middle)
    (ripemd : Bytes → Terminal) (cells : Equiv.Perm KeyMaterial.Cell)
    (offsets : KeyMaterial.Cell → KeyMaterial.Offset)
    (distinct : Function.Injective (GeneratedPool.pool (by omega : 60 ≤ bound) cells offsets alpha ripemd)) :
    Guard (liftTable (view enough alpha ripemd)) (key enough alpha ripemd cells offsets) :=
  ⟨⟨⟨cells, offsets⟩, represented enough alpha ripemd cells offsets⟩,
    (view_commit enough alpha ripemd cells offsets).symm,
    embedTerminal_injective.comp distinct⟩

/-- Only these actual honest query answers are required to substitute the
alpha/RIPEMD source view. All other physical SHA responses stay untouched. -/
theorem generated_agreement {bound : Nat} (enough : 520 ≤ bound) (alpha : Outside32 bound → Middle)
    (ripemd : Bytes → Terminal) (cells : Equiv.Perm KeyMaterial.Cell)
    (offsets : KeyMaterial.Cell → KeyMaterial.Offset) (actual : Tables)
    (first : ∀ index, actual.1 (roots cells offsets index) =
      GeneratedPool.tags (by omega : 60 ≤ bound) cells offsets alpha index)
    (terminal : ∀ index, actual.2 (embedMiddle
      (GeneratedPool.tags (by omega : 60 ≤ bound) cells offsets alpha index)) =
        GeneratedPool.pool (by omega : 60 ≤ bound) cells offsets alpha ripemd index) :
    SameRoots (liftTable actual) (liftTable (view enough alpha ripemd)) (key enough alpha ripemd cells offsets) ∧
      HashChain.commit (liftTable actual) (key enough alpha ripemd cells offsets).1 =
        HashChain.commit (liftTable (view enough alpha ripemd)) (key enough alpha ripemd cells offsets).1 := by
  have same : ∀ index, actual.1 ((key enough alpha ripemd cells offsets).1 index) =
      (view enough alpha ripemd).1 ((key enough alpha ripemd cells offsets).1 index) := by
    intro index
    rw [show (key enough alpha ripemd cells offsets).1 = roots cells offsets from rfl,
      view_root, first index]
  refine ⟨tables_roots actual (view enough alpha ripemd) _ same,
    tables_commit actual (view enough alpha ripemd) _ same ?_⟩
  intro index
  change actual.2 (embedMiddle ((view enough alpha ripemd).1 (roots cells offsets index))) = _
  rw [view_root, terminal index]
  rfl

end Generated
end PQSBImprove.Security.HonestOracleLocality
