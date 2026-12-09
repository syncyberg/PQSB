/- Exact SHA-read footprint and cache preservation of the public witness
decoders. The patched decoder forwards only non-overlapping opening reads;
RIPEMD calls use the same fixed terminal table. The cache premise is explicit
here and is discharged by actual accepted-verifier receipts separately. -/
import PQSBImprove.Security.WitnessHashReceipts

set_option maxRecDepth 4096

namespace PQSBImprove.Security.WitnessDecoderCache
open OracleComp OracleSpec Selection Segwit Transaction
open TypedHashChain ByteOracleDomains ByteDoubleHash SourceScanTrace
open PublicWitnessPrograms BaseClassifierReads BaseClassifierDecoderReads LazyDoubleHash

variable {bound : Nat}

theorem tag_log (tables : FullTables bound) (root : Item) :
    rawLog tables (WitnessPayloadDecoder.hashItem false root) = [] := by
  simp only [WitnessPayloadDecoder.hashItem, OraclePrimitives.scriptHash, Bool.false_eq_true, ite_false,
    rawLog_map, OraclePrimitives.ripe]
  split <;> rfl

theorem program_reads (enough : 520 ≤ bound) (tables : FullTables bound)
    (pool : Bytecode.CommitmentPool) (witness : Stack) (entry : Sigma (byteSpec bound))
    (present : entry ∈ rawLog tables (WitnessPayloadDecoder.program pool witness)) :
    ∃ index, entry = receipt enough tables (WitnessPayloadDecoder.opening witness index) := by
  simp only [WitnessPayloadDecoder.program, rawLog_bind, rawLog_pure, List.append_nil] at present
  rcases List.mem_append.mp present with roots | tags
  · obtain ⟨index, selected⟩ := family_reads tables _ entry roots
    rw [hashItem_log enough tables] at selected
    exact ⟨index, List.mem_singleton.mp selected⟩
  · obtain ⟨index, selected⟩ := family_reads tables _ entry tags
    rw [tag_log] at selected
    exact False.elim (List.not_mem_nil selected)

theorem patched_hash_log (enough : 520 ≤ bound) (patch : Patch) (tables : FullTables bound) (root : Item) :
    rawLog tables (PublicWitnessPrograms.execute (by omega) patch (WitnessPayloadDecoder.hashItem true root)) =
      match choose (by omega) patch (.inl (widen enough root)) with
      | none => [receipt enough tables root]
      | some _ => [] := by
  cases selected : choose (by omega) patch (.inl (widen enough root)) with
  | none => rw [execute_hashItem enough patch root selected, hashItem_log enough tables]
  | some gate =>
    have first : PublicWitnessPrograms.execute (by omega : 32 ≤ bound) patch (OraclePrimitives.sha (bytes root)) =
        pure (some (CanonicalBlocks.responseEquiv.symm (patch.words gate))) := by
      simp only [OraclePrimitives.sha, dite_eq_left ((bytes_bound root).trans enough), PublicWitnessPrograms.execute,
        simulateQ_map, simulateQ_spec_query]
      change (some ∘ FullChallengeProgram.decodeMiddle) <$> handler (by omega) patch (.inl (widen enough root)) = _
      simp only [handler, selected, map_pure, Function.comp_apply, reply, FullChallengeProgram.decodeMiddle_embed]
    simp only [WitnessPayloadDecoder.hashItem, PublicWitnessPrograms.execute, simulateQ_map, rawLog_map]
    change rawLog tables (PublicWitnessPrograms.execute (by omega) patch (OraclePrimitives.scriptHash true (bytes root))) = []
    simp only [OraclePrimitives.scriptHash, ite_true, PublicWitnessPrograms.execute, simulateQ_bind]
    change rawLog tables (PublicWitnessPrograms.execute (by omega) patch (OraclePrimitives.sha (bytes root)) >>= _) = []
    rw [first]
    simp only [pure_bind]
    change rawLog tables (PublicWitnessPrograms.execute (by omega) patch
      (OraclePrimitives.ripe (List.ofFn (CanonicalBlocks.responseEquiv.symm (patch.words gate))))) = []
    rw [execute_ripe]
    simp only [OraclePrimitives.ripe, List.length_ofFn, dite_eq_left (by omega : 32 ≤ bound)]
    rfl

theorem patched_tag_log (enough : 32 ≤ bound) (patch : Patch) (tables : FullTables bound) (root : Item) :
    rawLog tables (PublicWitnessPrograms.execute enough patch (WitnessPayloadDecoder.hashItem false root)) = [] := by
  simp only [WitnessPayloadDecoder.hashItem, PublicWitnessPrograms.execute, simulateQ_map, rawLog_map,
    OraclePrimitives.scriptHash, Bool.false_eq_true, ite_false]
  change rawLog tables (PublicWitnessPrograms.execute enough patch (OraclePrimitives.ripe (bytes root))) = []
  rw [execute_ripe]
  simp only [OraclePrimitives.ripe]
  split <;> rfl

/-- Every original SHA query made by the actual public patched decoder
is one exact non-overlapping opening query. -/
theorem patched_reads (enough : 520 ≤ bound) (patch : Patch) (tables : FullTables bound)
    (output : WitnessBaseReduction.Output) (entry : Sigma (byteSpec bound))
    (present : entry ∈ rawLog tables (PatchedWitnessDecoder.program enough patch output)) :
    ∃ index, choose (by omega) patch (.inl (widen enough (WitnessPayloadDecoder.opening output.witness index))) = none ∧
      entry = receipt enough tables (WitnessPayloadDecoder.opening output.witness index) := by
  simp only [PatchedWitnessDecoder.program, rawLog_map, WitnessPayloadDecoder.program, PublicWitnessPrograms.execute,
    simulateQ_bind, simulateQ_pure, rawLog_bind, rawLog_pure, List.append_nil, simulateQ_fin_mOfFn] at present
  rcases List.mem_append.mp present with roots | tags
  · obtain ⟨index, selected⟩ := family_reads tables _ entry roots
    change entry ∈ rawLog tables (PublicWitnessPrograms.execute (by omega) patch
      (WitnessPayloadDecoder.hashItem true (WitnessPayloadDecoder.opening output.witness index))) at selected
    rw [patched_hash_log] at selected
    cases choice : choose (by omega : 32 ≤ bound) patch
      (.inl (widen enough (WitnessPayloadDecoder.opening output.witness index))) with
    | none => exact ⟨index, choice, List.mem_singleton.mp (by simpa only [choice] using selected)⟩
    | some gate => simp only [choice, List.not_mem_nil] at selected
  · obtain ⟨index, selected⟩ := family_reads tables _ entry tags
    change entry ∈ rawLog tables (PublicWitnessPrograms.execute (by omega) patch
      (WitnessPayloadDecoder.hashItem false (WitnessPayloadDecoder.tag output.witness index))) at selected
    rw [patched_tag_log] at selected
    exact False.elim (List.not_mem_nil selected)

/-- The ordinary decoder has the same exact cache-preservation property. -/
theorem cached (enough : 520 ≤ bound) (tables : FullTables bound)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (cache : Cache (Outside32 bound) Middle) (coherent : cache.Coherent)
    (pool : Bytecode.CommitmentPool) (witness : Stack)
    (known : ∀ index,
      cache.raw (queryEquiv bound (by omega) (widen enough (WitnessPayloadDecoder.opening witness index))) =
        some (tables.1 (widen enough (WitnessPayloadDecoder.opening witness index)))) :
    (simulateQ (DeferredPrivateTables.answer alpha beta flat)
      (SourceExecution.compileTyped enough tables.2 (WitnessPayloadDecoder.program pool witness))).run cache =
      (WitnessPayloadDecoder.decode (OraclePrimitives.algorithms tables) pool witness, cache) := by
  have replayed := PublicPatchPreparation.cached_program alpha beta flat cache coherent
    (splitTable bound (by omega) tables.1)
    (SourceExecution.compileTyped enough tables.2 (WitnessPayloadDecoder.program pool witness))
  refine (replayed ?_).trans ?_
  · intro entry present
    rw [SourceExecution.compileTyped_log] at present
    obtain ⟨original, member, same⟩ := List.mem_map.mp present
    obtain ⟨index, receiptEq⟩ := program_reads enough tables pool witness original member
    subst original
    subst entry
    exact known index
  · congr 1
    rw [SourceExecution.compileTyped, ByteDoubleHash.compile_eval, OracleScript.compile_eval,
      WitnessPayloadDecoder.program_eval]
    exact enough

/-- All actual decoder calls reuse the original cache; no new failure
flag, ownership entry, hash value, or presence bit is introduced. -/
theorem patched_cached (enough : 520 ≤ bound) (patch : Patch) (tables : FullTables bound)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (cache : Cache (Outside32 bound) Middle) (coherent : cache.Coherent)
    (output : WitnessBaseReduction.Output)
    (known : ∀ index, choose (by omega) patch
      (.inl (widen enough (WitnessPayloadDecoder.opening output.witness index))) = none →
      cache.raw (queryEquiv bound (by omega) (widen enough (WitnessPayloadDecoder.opening output.witness index))) =
        some (tables.1 (widen enough (WitnessPayloadDecoder.opening output.witness index)))) :
    (simulateQ (DeferredPrivateTables.answer alpha beta flat)
      (SourceExecution.compileTyped enough tables.2 (PatchedWitnessDecoder.program enough patch output))).run cache =
      (PatchedWitnessDecoder.decode enough patch tables output, cache) := by
  have cached := PublicPatchPreparation.cached_program alpha beta flat cache coherent
    (splitTable bound (by omega) tables.1)
    (SourceExecution.compileTyped enough tables.2 (PatchedWitnessDecoder.program enough patch output))
  refine (cached ?_).trans ?_
  · intro entry present
    rw [SourceExecution.compileTyped_log] at present
    obtain ⟨original, member, same⟩ := List.mem_map.mp present
    obtain ⟨index, absent, receiptEq⟩ := patched_reads enough patch tables output original member
    subst original
    subst entry
    exact known index absent
  · congr 1
    rw [SourceExecution.compileTyped, ByteDoubleHash.compile_eval, OracleScript.compile_eval,
      PatchedWitnessDecoder.program_eval]

end PQSBImprove.Security.WitnessDecoderCache
