/- Exact coverage of the metadata's 25 message addresses by accepted Script
queries, conditional on proved ALL provenance for the eight opening slots.
The sixteen short-mode addresses retain their arbitrary actual hash types.
Repeated byte addresses and both SHA receipts remain in the original log. -/
import PQSBImprove.Security.WitnessCallProjection

namespace PQSBImprove.Security.WitnessMessageReceipts
open OracleComp OracleSpec Selection Segwit Encoding Transaction ECDSA Sighash
open TypedHashChain ByteOracleDomains ByteDoubleHash WitnessSignatureReceipts ScriptVerifyCalls

variable {bound : Nat}

def Covered (enough : 32 ≤ bound) (tables : FullTables bound) (context : Context)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : CanonicalFields.blockBound pool first pub ≤ bound) (witness : Stack)
    (query : FixedQueries.Query) : Prop :=
  digestReceipts enough tables
    (ofBytes (FixedQueries.queryBytes (OraclePrimitives.algorithms tables).hash256 context pool first pub query)
      (CompletionExecution.query_bounded _ context pool first pub fits query)) ⊆
    tableQueryLog (EffectfulScript.accepts (OracleScript.crypto tables.2 context)
      (fullBytes pool first pub) witness) tables.1

theorem called (large : 4000000 ≤ bound) (tables : FullTables bound) (context : Context)
    (components : OraclePrimitives.ComponentFits (bound := bound) context)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (fits : CanonicalFields.blockBound pool first pub ≤ bound) (witness : Stack)
    (bounded : Resources.ItemsBounded witness) (gate : Fin 9) (signature key : Bytes)
    (call : (actualGateContext pool first pub gate, signature, key) ∈
      scriptCalls (OracleScriptRefinement.reference tables context) (fullBytes pool first pub) witness)
    (verified : (OracleScriptRefinement.reference tables context).verify
      (actualGateContext pool first pub gate) signature key = true) :
    ∃ parsed, parseSignature signature = some parsed ∧
      Covered (by omega) tables context pool first pub fits witness (gate, parsed.hashType) := by
  have scriptFits : 156 + compactWidth (actualGateContext pool first pub gate).length +
      (actualGateContext pool first pub gate).length ≤ bound := by
    simpa only [FixedQueries.queryBytes, actualGatePreimage, preimage_length] using
      CompletionExecution.query_bounded (OraclePrimitives.algorithms tables).hash256 context pool first pub fits (gate, 0)
  rw [WitnessSignatureReceipts.calls_eq large tables context components pool first pub pubFits witness bounded] at call
  have verified' : ((OracleScript.crypto tables.2 context).eval tables.1).verify
      (actualGateContext pool first pub gate) signature key = true := by
    rw [show ((OracleScript.crypto tables.2 context).eval tables.1).verify
        (actualGateContext pool first pub gate) signature key =
        (OracleScriptRefinement.reference tables context).verify
          (actualGateContext pool first pub gate) signature key from
      OracleScript.verify_eval (by omega) tables context components _ scriptFits signature key]
    exact verified
  obtain ⟨parsed, parsedEq, receipts⟩ := script_receipts (by omega) tables context components
    (fullBytes pool first pub) witness (actualGateContext pool first pub gate) signature key scriptFits call verified'
  exact ⟨parsed, parsedEq, receipts⟩

/-- All four gate messages are actual queried cells when that opening has
proved ALL provenance. No restriction is imposed on the short hash type. -/
theorem gate (large : 4000000 ≤ bound) (tables : FullTables bound) (context : Context)
    (components : OraclePrimitives.ComponentFits (bound := bound) context)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (fits : CanonicalFields.blockBound pool first pub ≤ bound) (witness : Stack)
    (bounded : Resources.ItemsBounded witness)
    {frames : List Frame} {ordinary : Bytes} {openings : Fin 8 → Bytes} {tags : Fin 3 → Bytes}
    (projection : WitnessRun (OracleScriptRefinement.reference tables context).hash
      (selectionWitnessActions openings tags) witness (frames.flatMap Frame.stack ++ [ordinary]))
    (all : WitnessCallProjection.OpeningsAll witness) (index : Fin 8) (frame : Frame)
    (present : frames[index.val]? = some frame)
    (checks : GateChecks (OracleScriptRefinement.reference tables context)
      (actualGateContext pool first pub index.castSucc) (actualGateContext pool first pub index.succ)
      (gateLimit first index) frame)
    (calls : gateCalls (actualGateContext pool first pub index.castSucc)
      (actualGateContext pool first pub index.succ) frame ⊆
      scriptCalls (OracleScriptRefinement.reference tables context) (fullBytes pool first pub) witness) :
    Covered (by omega) tables context pool first pub fits witness (index.castSucc, 1) ∧
    Covered (by omega) tables context pool first pub fits witness (index.succ, 1) ∧
    Covered (by omega) tables context pool first pub fits witness (index.castSucc, WitnessTypeExtraction.types witness index) ∧
    Covered (by omega) tables context pool first pub fits witness (index.succ, WitnessTypeExtraction.types witness index) := by
  obtain ⟨openingBefore, parsedOpeningBefore, receiptOpeningBefore⟩ := called large tables context components
    pool first pub pubFits fits witness bounded index.castSucc frame.opening frame.a
    (calls (by simp [gateCalls])) checks.opening_before
  obtain ⟨openingAfter, parsedOpeningAfter, receiptOpeningAfter⟩ := called large tables context components
    pool first pub pubFits fits witness bounded index.succ frame.opening frame.b
    (calls (by simp [gateCalls])) checks.opening_after
  obtain ⟨shortBefore, parsedShortBefore, receiptShortBefore⟩ := called large tables context components
    pool first pub pubFits fits witness bounded index.castSucc frame.short frame.b
    (calls (by simp [gateCalls])) checks.short_before
  obtain ⟨shortAfter, parsedShortAfter, receiptShortAfter⟩ := called large tables context components
    pool first pub pubFits fits witness bounded index.succ frame.short frame.a
    (calls (by simp [gateCalls])) checks.short_after
  rw [WitnessCallProjection.opening_type projection all index frame openingBefore present parsedOpeningBefore] at receiptOpeningBefore
  rw [WitnessCallProjection.opening_type projection all index frame openingAfter present parsedOpeningAfter] at receiptOpeningAfter
  rw [← WitnessCallProjection.short_type projection index frame shortBefore present parsedShortBefore] at receiptShortBefore
  rw [← WitnessCallProjection.short_type projection index frame shortAfter present parsedShortAfter] at receiptShortAfter
  exact ⟨receiptOpeningBefore, receiptOpeningAfter, receiptShortBefore, receiptShortAfter⟩

/-- Every listed completion message, including repeats, has both original
SHA receipts in this very Script execution. The ALL premise is explicit. -/
theorem accepted (large : 4000000 ≤ bound) (tables : FullTables bound) (context : Context)
    (components : OraclePrimitives.ComponentFits (bound := bound) context)
    (pool : Bytecode.CommitmentPool) {first : Nat} (supported : first ∈ [55, 56, 57, 58])
    (pub : Bytes) (pubFits : pub.length ≤ 75)
    (fits : CanonicalFields.blockBound pool first pub ≤ bound) (witness : Stack)
    (bounded : Resources.ItemsBounded witness)
    (success : evalWithAnswerFn (QueryImpl.ofFn tables.1)
      (EffectfulScript.accepts (OracleScript.crypto tables.2 context) (fullBytes pool first pub) witness) = true)
    (all : WitnessCallProjection.OpeningsAll witness) :
    ∀ query ∈ WitnessLocality.queries (WitnessTypeExtraction.types witness),
      Covered (by omega) tables context pool first pub fits witness query := by
  let backend := ((OraclePrimitives.algorithms tables).environment context).backend
  have referenceAccepted := (RawOracleVerifier.accepts_eval (by omega) tables context components
    (fullBytes pool first pub) (Nat.le_of_lt (fullBytes_length_lt pool first pub pubFits)) witness bounded).symm.trans success
  obtain ⟨frames, ordinary, openings, tags, count, projection, checks, calls⟩ :=
    WitnessCallProjection.accepted (OracleScriptRefinement.reference tables context) backend.hash_size
      backend.key_length pool supported pub pubFits witness referenceAccepted
  have gates (index : Fin 8) :
      Covered (by omega) tables context pool first pub fits witness (index.castSucc, 1) ∧
      Covered (by omega) tables context pool first pub fits witness (index.succ, 1) ∧
      Covered (by omega) tables context pool first pub fits witness (index.castSucc, WitnessTypeExtraction.types witness index) ∧
      Covered (by omega) tables context pool first pub fits witness (index.succ, WitnessTypeExtraction.types witness index) := by
    have indexBound : index.val < frames.length := by rw [count]; exact index.isLt
    let frame := frames[index.val]'indexBound
    have present : frames[index.val]? = some frame := List.getElem?_eq_getElem indexBound
    obtain ⟨limit, atLimit, checked, called⟩ := WitnessCallProjection.gate_at checks present
    have same : limit = gateLimit first index := Option.some.inj (atLimit.symm.trans (gateLimit_at first index))
    subst limit
    exact gate large tables context components pool first pub pubFits fits witness bounded projection all index frame present
      checked (fun _ member => calls (called member))
  intro query member
  rcases List.mem_append.mp member with canonical | short
  · obtain ⟨index, _, equal⟩ := List.mem_map.mp canonical
    subst query
    by_cases before : index.val < 8
    · let gateIndex : Fin 8 := ⟨index.val, before⟩
      have same : gateIndex.castSucc = index := Fin.ext rfl
      simpa only [same] using (gates gateIndex).1
    · have same : (7 : Fin 8).succ = index := Fin.ext (by change 8 = index.val; have := index.isLt; omega)
      simpa only [same] using (gates 7).2.1
  · obtain ⟨index, _, present⟩ := List.mem_flatMap.mp short
    simp only [List.mem_cons, List.not_mem_nil, or_false] at present
    rcases present with rfl | rfl
    · exact (gates index).2.2.1
    · exact (gates index).2.2.2

/-- Actual referenced openings discharge the ALL condition. The supplied
trace is tied to the same original witness; its frame representation need
not be identified with the independent operational extraction above. -/
theorem accepted_references (large : 4000000 ≤ bound) (tables : FullTables bound) (context : Context)
    (components : OraclePrimitives.ComponentFits (bound := bound) context)
    (pool : Bytecode.CommitmentPool) {first : Nat} (supported : first ∈ [55, 56, 57, 58])
    (pub : Bytes) (pubFits : pub.length ≤ 75)
    (fits : CanonicalFields.blockBound pool first pub ≤ bound) (witness : Stack)
    (bounded : Resources.ItemsBounded witness)
    (success : evalWithAnswerFn (QueryImpl.ofFn tables.1)
      (EffectfulScript.accepts (OracleScript.crypto tables.2 context) (fullBytes pool first pub) witness) = true)
    (trace : WitnessTrace)
    (valid : trace.Valid ((OraclePrimitives.algorithms tables).environment context) pool first pub witness)
    (references : Fin 113 → ReferenceOpening) (indices : Fin 8 → Fin 113)
    (origins : OpeningReferencesAt references trace.frames indices) :
    ∀ query ∈ WitnessLocality.queries (WitnessTypeExtraction.types witness),
      Covered (by omega) tables context pool first pub fits witness query :=
  accepted large tables context components pool supported pub pubFits fits witness bounded success
    (WitnessCallProjection.openings_all_of_references trace _ pool first pub witness valid references indices origins)

end PQSBImprove.Security.WitnessMessageReceipts
