/- Actual public decoders query every root-valued final output they emit.
The overlap branch emits tags, so it introduces no root-read obligation.
An arbitrary 32-byte forged root is retained: the non-overlap branch proves
that its exact query was forwarded to the original oracle. -/
import PQSBImprove.Security.BaseClassifierReads

noncomputable section
namespace PQSBImprove.Security.BaseClassifierDecoderReads
open OracleComp OracleSpec Introspection.Malleable
open Selection Segwit Transaction TypedHashChain ByteOracleDomains WitnessBaseReduction
open SourceScanTrace BaseClassifierReads PublicWitnessPrograms

variable {bound : Nat}

theorem hashItem_log (enough : 520 ≤ bound) (tables : FullTables bound) (root : Item) :
    rawLog tables (WitnessPayloadDecoder.hashItem true root) = [receipt enough tables root] := by
  simp only [WitnessPayloadDecoder.hashItem, rawLog_map, OraclePrimitives.scriptHash, ite_true,
    rawLog_bind, OraclePrimitives.sha, dite_eq_left ((bytes_bound root).trans enough), rawLog_map,
    PublicPatchPreparation.sha_log, evalWithAnswerFn_map, evalWithAnswerFn_liftM_query,
    QueryImpl.ofFn_apply, Function.comp_apply, liftFull, FullChallengeProgram.decodeMiddle_embed]
  simp only [OraclePrimitives.ripe, List.length_ofFn, dite_eq_left (by omega : 32 ≤ bound), rawLog_map]
  rfl

theorem execute_ripe (enough : 32 ≤ bound) (patch : Patch) (input : Bytes) :
    PublicWitnessPrograms.execute enough patch (OraclePrimitives.ripe input) = OraclePrimitives.ripe input := by
  unfold OraclePrimitives.ripe
  split
  · rename_i fits
    have absent := (choose_none enough patch (.inr (0, ofBytes input fits))).mpr
      (fun _ impossible => by cases impossible)
    simp only [PublicWitnessPrograms.execute, simulateQ_map, simulateQ_spec_query, handler, absent]
  · rfl

theorem execute_hashItem (enough : 520 ≤ bound) (patch : Patch) (root : Item)
    (absent : choose (by omega : 32 ≤ bound) patch (.inl (widen enough root)) = none) :
    PublicWitnessPrograms.execute (by omega : 32 ≤ bound) patch (WitnessPayloadDecoder.hashItem true root) =
      WitnessPayloadDecoder.hashItem true root := by
  have first : PublicWitnessPrograms.execute (by omega : 32 ≤ bound) patch (OraclePrimitives.sha (bytes root)) =
      OraclePrimitives.sha (bytes root) := by
    simp only [OraclePrimitives.sha, dite_eq_left ((bytes_bound root).trans enough), PublicWitnessPrograms.execute,
      simulateQ_map, simulateQ_spec_query]
    change _ <$> handler (by omega) patch (.inl (widen enough root)) = _
    simp only [handler, absent]
    rfl
  simp only [WitnessPayloadDecoder.hashItem, PublicWitnessPrograms.execute, simulateQ_map]
  congr 1
  simp only [OraclePrimitives.scriptHash, ite_true, simulateQ_bind]
  change (PublicWitnessPrograms.execute (by omega : 32 ≤ bound) patch (OraclePrimitives.sha (bytes root)) >>= _) = _
  rw [first]
  congr 1
  funext result
  cases result with
  | none => rfl
  | some middle => exact execute_ripe (by omega) patch (List.ofFn middle)

theorem decoder_opening_receipt (enough : 520 ≤ bound) (tables : FullTables bound)
    (pool : Bytecode.CommitmentPool) (witness : Stack) (index : Fin 8) :
    receipt enough tables (WitnessPayloadDecoder.opening witness index) ∈
      rawLog tables (WitnessPayloadDecoder.program pool witness) := by
  simp only [WitnessPayloadDecoder.program, rawLog_bind]
  apply List.mem_append_left
  rw [rawLog_family]
  apply List.mem_flatten.mpr
  refine ⟨_, List.mem_ofFn.mpr ⟨index, rfl⟩, ?_⟩
  rw [hashItem_log]
  exact List.mem_cons_self

theorem patched_opening_receipt (enough : 520 ≤ bound) (patch : Patch) (tables : FullTables bound)
    (output : WitnessBaseReduction.Output) (index : Fin 8)
    (absent : choose (by omega : 32 ≤ bound) patch (.inl (widen enough (WitnessPayloadDecoder.opening output.witness index))) = none) :
    receipt enough tables (WitnessPayloadDecoder.opening output.witness index) ∈
      rawLog tables (PatchedWitnessDecoder.program enough patch output) := by
  simp only [PatchedWitnessDecoder.program, rawLog_map, WitnessPayloadDecoder.program,
    PublicWitnessPrograms.execute, simulateQ_bind, rawLog_bind]
  apply List.mem_append_left
  rw [simulateQ_fin_mOfFn, rawLog_family]
  apply List.mem_flatten.mpr
  refine ⟨_, List.mem_ofFn.mpr ⟨index, rfl⟩, ?_⟩
  change _ ∈ rawLog tables (PublicWitnessPrograms.execute (by omega : 32 ≤ bound) patch (WitnessPayloadDecoder.hashItem true (WitnessPayloadDecoder.opening output.witness index)))
  rw [execute_hashItem enough patch _ absent, hashItem_log]
  exact List.mem_cons_self

theorem payload_root (payload : OracleDisclosure.Payload) (position : Fin 11) (root : Item)
    (same : payload.values position = .inl root) : ∃ index, payload.openingItems index = root := by
  revert same
  refine Fin.addCases (m := 8) (n := 3) (fun index => ?_) (fun index => ?_) position
  · simp only [OracleDisclosure.Payload.values, Fin.addCases_left, Sum.inl.injEq]
    exact fun same => ⟨index, same⟩
  · simp only [OracleDisclosure.Payload.values, Fin.addCases_right, Sum.inr_ne_inl, false_implies]

/-- Unpatched public decoding really queried the exact root it returned. -/
theorem decoder_root (enough : 520 ≤ bound) (tables : FullTables bound)
    (pool : Bytecode.CommitmentPool) (witness : Stack) (position : Fin 11) (root : Item)
    (same : (WitnessPayloadDecoder.decode (OraclePrimitives.algorithms tables) pool witness).values position = .inl root) :
    receipt enough tables root ∈ rawLog tables (WitnessPayloadDecoder.program pool witness) := by
  obtain ⟨index, same⟩ := payload_root _ position root same
  change WitnessPayloadDecoder.opening witness index = root at same
  subst root
  exact decoder_opening_receipt enough tables pool witness index

/-- Root/tag overlap is tested by the actual public decoder. If it emits
a root, that exact original SHA query was forwarded rather than patched. -/
theorem patched_root (enough : 520 ≤ bound) (patch : Patch) (tables : FullTables bound)
    (output : WitnessBaseReduction.Output) (position : Fin 11) (root : Item)
    (same : (PatchedWitnessDecoder.decode enough patch tables output).2 position = .inl root) :
    receipt enough tables root ∈ rawLog tables (PatchedWitnessDecoder.program enough patch output) := by
  cases overlap : PatchedWitnessDecoder.overlap enough patch output.witness with
  | none =>
    simp only [PatchedWitnessDecoder.decode, PatchedWitnessDecoder.emit, overlap] at same
    obtain ⟨index, same⟩ := payload_root _ position root same
    change WitnessPayloadDecoder.opening output.witness index = root at same
    subst root
    exact patched_opening_receipt enough patch tables output index
      (PatchedWitnessDecoder.overlap_none enough patch output.witness overlap index)
  | some choice =>
    rcases choice with ⟨index, gate⟩
    simp only [PatchedWitnessDecoder.decode, PatchedWitnessDecoder.emit, overlap, Sum.inr_ne_inl] at same

end PQSBImprove.Security.BaseClassifierDecoderReads
