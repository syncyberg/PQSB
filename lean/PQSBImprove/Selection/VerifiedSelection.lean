/- End-to-end refinement of the selection and guard prefix at opcode level. -/
module
public import PQSBImprove.Selection.ModelBridge
public import PQSBImprove.Selection.Opcodes
@[expose] public section
namespace PQSBImprove.Selection

open PQSB

def checkedPrefix (limit : Nat) : List Op :=
  programCode selectionProgram ++ List.replicate 51 .drop2 ++ firstGateCode limit

theorem selectedOrder_of_length {xs : List Bytes} (hlen : xs.length = 11) :
    ∃ es : Fin 8 → Bytes, ∃ ts : Fin 3 → Bytes, xs = selectedOrder es ts := by
  obtain ⟨t0, xs, rfl⟩ := List.length_pos_iff_exists_cons.mp (show 0 < xs.length by omega)
  simp only [List.length_cons] at hlen
  obtain ⟨e0, xs, rfl⟩ := List.length_pos_iff_exists_cons.mp (show 0 < xs.length by omega)
  simp only [List.length_cons] at hlen
  obtain ⟨e1, xs, rfl⟩ := List.length_pos_iff_exists_cons.mp (show 0 < xs.length by omega)
  simp only [List.length_cons] at hlen
  obtain ⟨t1, xs, rfl⟩ := List.length_pos_iff_exists_cons.mp (show 0 < xs.length by omega)
  simp only [List.length_cons] at hlen
  obtain ⟨e2, xs, rfl⟩ := List.length_pos_iff_exists_cons.mp (show 0 < xs.length by omega)
  simp only [List.length_cons] at hlen
  obtain ⟨t2, xs, rfl⟩ := List.length_pos_iff_exists_cons.mp (show 0 < xs.length by omega)
  simp only [List.length_cons] at hlen
  obtain ⟨e3, xs, rfl⟩ := List.length_pos_iff_exists_cons.mp (show 0 < xs.length by omega)
  simp only [List.length_cons] at hlen
  obtain ⟨e4, xs, rfl⟩ := List.length_pos_iff_exists_cons.mp (show 0 < xs.length by omega)
  simp only [List.length_cons] at hlen
  obtain ⟨e5, xs, rfl⟩ := List.length_pos_iff_exists_cons.mp (show 0 < xs.length by omega)
  simp only [List.length_cons] at hlen
  obtain ⟨e6, xs, rfl⟩ := List.length_pos_iff_exists_cons.mp (show 0 < xs.length by omega)
  simp only [List.length_cons] at hlen
  obtain ⟨e7, xs, rfl⟩ := List.length_pos_iff_exists_cons.mp (show 0 < xs.length by omega)
  simp only [List.length_cons] at hlen
  have hz : xs = [] := by simpa using (show xs.length = 0 by omega)
  subst xs
  exact ⟨![e0,e1,e2,e3,e4,e5,e6,e7], ![t0,t1,t2], rfl⟩

/-- Any successful primitive execution of the generated selection prefix,
cleanup, and first two signature checks has exactly the existing pool-model
behavior. No range restriction or honest layout is imposed on the witness. -/
theorem checked_prefix_refines
    {codec : NumberCodec} {hash : Bool → Bytes → Bytes} {sig : SignatureSemantics}
    {pool witness out : Stack} {limit : Nat}
    (execution : Eval codec hash sig (checkedPrefix limit) (pool ++ witness) out)
    (poolSize : pool.length = 113) (digests : ∀ b ∈ pool, Digest b)
    (hashSize : ∀ mode b, Digest (hash mode b)) :
    ∃ w es ts rest selectedStack raws,
      Eval codec hash sig (programCode selectionProgram) (pool ++ witness) selectedStack ∧
      Execution codec.decode hash selectionProgram (pool ++ witness) selectedStack raws (selectedOrder es ts) ∧
      FirstGate sig limit (selectedStack.drop 102) out ∧
      tagPoolRunDepth pool w = some (es, ts, rest) := by
  obtain ⟨selectedStack, selection, continuation⟩ := Eval.append
    (as := programCode selectionProgram) (bs := List.replicate 51 .drop2 ++ firstGateCode limit)
    (by simpa [checkedPrefix, List.append_assoc] using execution)
  obtain ⟨cleaned, cleanup, guard⟩ := Eval.append continuation
  have hc := cleanup.cleanup
  obtain ⟨raws, xs, run⟩ := selection.program
    (by simp [selectionProgram])
  obtain ⟨es, ts, hx⟩ := selectedOrder_of_length (by simpa [selectionProgram] using run.selected_length)
  rw [hx] at run
  have hg : FirstGate sig limit (selectedStack.drop 102) out := by
    simpa [hc] using guard.firstGate
  obtain ⟨w, rest, result⟩ := implementation_to_tagPoolRunDepth run hg poolSize digests hashSize
  exact ⟨w, es, ts, rest, selectedStack, raws, selection, run, hg, result⟩

theorem checked_prefix_to_depth_model
    {codec : NumberCodec} {hash : Bool → Bytes → Bytes} {sig : SignatureSemantics}
    {pool witness out : Stack} {limit : Nat}
    (execution : Eval codec hash sig (checkedPrefix limit) (pool ++ witness) out)
    (poolSize : pool.length = 113) (digests : ∀ b ∈ pool, Digest b)
    (hashSize : ∀ mode b, Digest (hash mode b)) :
    ∃ w es ts rest, tagPoolRunDepth pool w = some (es, ts, rest) := by
  obtain ⟨w, es, ts, rest, _, _, _, _, _, result⟩ :=
    checked_prefix_refines execution poolSize digests hashSize
  exact ⟨w, es, ts, rest, result⟩

/-- A duplicate-free committed pool also refines the entry-driven model used
by the arrangement-counting proofs. -/
theorem checked_prefix_to_entry_model
    {codec : NumberCodec} {hash : Bool → Bytes → Bytes} {sig : SignatureSemantics}
    {pool witness out : Stack} {limit : Nat}
    (execution : Eval codec hash sig (checkedPrefix limit) (pool ++ witness) out)
    (poolSize : pool.length = 113) (digests : ∀ b ∈ pool, Digest b)
    (distinct : pool.Nodup) (hashSize : ∀ mode b, Digest (hash mode b)) :
    ∃ w es ts rest, tagPoolRun pool es ts = some (w, rest) := by
  obtain ⟨w, es, ts, rest, h⟩ := checked_prefix_to_depth_model execution poolSize digests hashSize
  exact ⟨w, es, ts, rest, tagPoolRun_of_depth distinct h⟩

end PQSBImprove.Selection
