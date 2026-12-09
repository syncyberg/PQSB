/- Resource bounds for actual source-created witness items. Numeric depth,
compressed keys, generated root/tag bytes and successful ordinary signing
derive the native witness item limits before Script execution. No accepted
execution is used to justify its own input resource checks. -/
import PQSBImprove.Generator.SourceIntegerWitness
import PQSBImprove.Segwit.Resources

namespace PQSBImprove.Generator.WitnessResources
open Selection Encoding Curve Segwit KeyMaterial UniqueSigning

theorem frame_lengths (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    {length z0 z1 : Nat} {candidate : Candidate} {output : Frame}
    (bounded : length ≤ 59) (accepted : SourcePass cells offsets length z0 z1 candidate)
    (returned : SourceIntegerWitness.frame cells offsets z0 z1 candidate = some output) :
    output.b.length = 33 ∧ output.a.length = 33 ∧ output.opening.length = 60 ∧ output.short.length = length := by
  rw [SourceIntegerWitness.frame_eq] at returned
  obtain ⟨numbers, a, b, items, _, _, rfl⟩ := SourceGate.frame_explicit cells offsets returned
  have short := WitnessAssembly.short_signature cells offsets bounded accepted items a b
    (ReferenceKeys.references cells offsets candidate.2).bytes
  exact ⟨SourceSerialization.compressed_length b, SourceSerialization.compressed_length a,
    ReferenceKeys.references_bytes_length cells offsets candidate.2, short.2⟩

theorem frame_bounded (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    {length z0 z1 : Nat} {candidate : Candidate} {output : Frame}
    (bounded : length ≤ 59) (accepted : SourcePass cells offsets length z0 z1 candidate)
    (returned : SourceIntegerWitness.frame cells offsets z0 z1 candidate = some output) :
    Resources.ItemsBounded output.stack := by
  have lengths := frame_lengths cells offsets bounded accepted returned
  simp only [Frame.stack, Resources.itemsBounded_cons, Resources.itemsBounded_nil,
    lengths.1, lengths.2.1, lengths.2.2.1, lengths.2.2.2]
  exact ⟨by decide, by decide, by decide, by omega, trivial⟩

theorem stack_bounded (frames : Fin 8 → Frame) (numbers : Fin 8 → Nat)
    (tags : Fin 3 → Bytes) (ordinary : Bytes)
    (framesBound : ∀ index, Resources.ItemsBounded (frames index).stack)
    (numbersBound : ∀ index, numbers index ≤ 113)
    (tagsBound : ∀ index, (tags index).length ≤ 520) (ordinaryBound : ordinary.length ≤ 520) :
    Resources.ItemsBounded (WitnessAssembly.stack frames numbers tags ordinary) := by
  intro item member
  unfold WitnessAssembly.stack at member
  rw [List.append_assoc] at member
  rcases List.mem_append.mp member with group | tail
  · obtain ⟨part, present, inside⟩ := List.mem_flatten.mp group
    obtain ⟨index, rfl⟩ := List.mem_ofFn.mp present
    rcases List.mem_cons.mp inside with rfl | inside
    · have size := Resources.scriptNum_length (numbers index : Int)
        (by simpa only [Int.natAbs_natCast] using (numbersBound index).trans (by decide : 113 ≤ 4294967294))
      omega
    · exact framesBound index item inside
  · rcases List.mem_append.mp tail with tag | ordinaryItem
    · obtain ⟨index, rfl⟩ := List.mem_ofFn.mp (List.mem_reverse.mp tag)
      exact tagsBound index
    · have same := List.mem_singleton.mp ordinaryItem
      simpa only [same] using ordinaryBound

/-- Actual generated tags and successful integer signing discharge their
item-size obligations. Only the source plan's bounded numbers remain. -/
theorem source_stack_bounded (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    (frames : Fin 8 → Frame) (numbers : Fin 8 → Nat) (tags : Fin 3 → Fin 113)
    (limits z0 z1 : Fin 8 → Nat) (assignment : Fin 8 → Candidate)
    {fuel secret message : Nat} {ordinary pub : Bytes}
    (range : 0 < secret ∧ secret < scalarOrder)
    (signed : SourceIntegerSign.bytes fuel secret message 1 = some (ordinary, pub))
    (limitsBound : ∀ index, limits index ≤ 59)
    (numbersBound : ∀ index, numbers index ≤ 113)
    (accepted : ∀ index, SourcePass cells offsets (limits index) (z0 index) (z1 index) (assignment index))
    (returned : ∀ index, SourceIntegerWitness.frame cells offsets (z0 index) (z1 index) (assignment index) = some (frames index)) :
    Resources.ItemsBounded (WitnessAssembly.stack frames numbers
      (fun group => referenceTag (ReferenceKeys.references cells offsets (tags group))) ordinary) ∧ pub.length = 33 := by
  have signed' : OrdinarySignature.sign fuel secret message 1 = some (ordinary, pub) := by
    simpa only [SourceIntegerSign.bytes_eq] using signed
  have lengths := OrdinarySignature.sign_lengths range signed'
  refine ⟨stack_bounded frames numbers _ ordinary ?_ numbersBound ?_ (by omega), lengths.2.2⟩
  · intro index
    exact frame_bounded cells offsets (limitsBound index) (accepted index) (returned index)
  · intro index
    rw [ReferenceKeys.references_tag_length]
    decide

/-- Native envelope checks follow from the constructed stack and locking
script before its separate constructive Script-acceptance proof. -/
theorem native_checks (sha256 : Sighash.Hash256) (pool : Bytecode.CommitmentPool)
    (first : Nat) (pub : Bytes) (pubFits : pub.length ≤ 75) (witness : Stack)
    (bounded : Resources.ItemsBounded witness) :
    Transaction.NativeChecks sha256 [] (Transaction.p2wsh sha256 (fullBytes pool first pub))
      (fullBytes pool first pub) witness :=
  ⟨rfl, rfl, (Sighash.fullBytes_length_lt pool first pub pubFits).le, bounded⟩

end PQSBImprove.Generator.WitnessResources
