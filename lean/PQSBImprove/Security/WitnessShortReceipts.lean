/- Every accepted short-signature message was actually queried, independently
of the opening-signature hash types. The exact sixteen before/after slots
retain repeats and arbitrary parsed short modes. Canonical ALL addresses are
not included in this unconditional statement. -/
import PQSBImprove.Security.WitnessMessageReceipts

namespace PQSBImprove.Security.WitnessShortReceipts
open OracleComp OracleSpec Selection Segwit Transaction Sighash
open TypedHashChain ByteOracleDomains ByteDoubleHash ScriptVerifyCalls WitnessMessageReceipts

variable {bound : Nat}

def queries (types : Fin 8 → UInt8) : List FixedQueries.Query :=
  (List.finRange 8).flatMap (fun index => [(index.castSucc, types index), (index.succ, types index)])

@[simp] theorem queries_length (types : Fin 8 → UInt8) : (queries types).length = 16 := by
  simp [queries, List.length_flatMap]

theorem completion_split (types : Fin 8 → UInt8) :
    WitnessLocality.queries types = (List.finRange 9).map (fun index => (index, 1)) ++ queries types := rfl

theorem gate (large : 4000000 ≤ bound) (tables : FullTables bound) (context : Context)
    (components : OraclePrimitives.ComponentFits (bound := bound) context)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (fits : CanonicalFields.blockBound pool first pub ≤ bound) (witness : Stack)
    (bounded : Resources.ItemsBounded witness)
    {frames : List Frame} {ordinary : Bytes} {openings : Fin 8 → Bytes} {tags : Fin 3 → Bytes}
    (projection : WitnessRun (OracleScriptRefinement.reference tables context).hash
      (selectionWitnessActions openings tags) witness (frames.flatMap Frame.stack ++ [ordinary]))
    (index : Fin 8) (frame : Frame) (present : frames[index.val]? = some frame)
    (checks : GateChecks (OracleScriptRefinement.reference tables context)
      (actualGateContext pool first pub index.castSucc) (actualGateContext pool first pub index.succ)
      (gateLimit first index) frame)
    (calls : gateCalls (actualGateContext pool first pub index.castSucc)
      (actualGateContext pool first pub index.succ) frame ⊆
      scriptCalls (OracleScriptRefinement.reference tables context) (fullBytes pool first pub) witness) :
    Covered (by omega) tables context pool first pub fits witness (index.castSucc, WitnessTypeExtraction.types witness index) ∧
    Covered (by omega) tables context pool first pub fits witness (index.succ, WitnessTypeExtraction.types witness index) := by
  obtain ⟨shortBefore, parsedBefore, receiptBefore⟩ := called large tables context components
    pool first pub pubFits fits witness bounded index.castSucc frame.short frame.b
    (calls (by simp [gateCalls])) checks.short_before
  obtain ⟨shortAfter, parsedAfter, receiptAfter⟩ := called large tables context components
    pool first pub pubFits fits witness bounded index.succ frame.short frame.a
    (calls (by simp [gateCalls])) checks.short_after
  rw [← WitnessCallProjection.short_type projection index frame shortBefore present parsedBefore] at receiptBefore
  rw [← WitnessCallProjection.short_type projection index frame shortAfter present parsedAfter] at receiptAfter
  exact ⟨receiptBefore, receiptAfter⟩

/-- No ALL, reference-opening or authentication hypothesis is needed for
these sixteen actual short-signature query slots. -/
theorem accepted (large : 4000000 ≤ bound) (tables : FullTables bound) (context : Context)
    (components : OraclePrimitives.ComponentFits (bound := bound) context)
    (pool : Bytecode.CommitmentPool) {first : Nat} (supported : first ∈ [55, 56, 57, 58])
    (pub : Bytes) (pubFits : pub.length ≤ 75)
    (fits : CanonicalFields.blockBound pool first pub ≤ bound) (witness : Stack)
    (bounded : Resources.ItemsBounded witness)
    (success : evalWithAnswerFn (QueryImpl.ofFn tables.1)
      (EffectfulScript.accepts (OracleScript.crypto tables.2 context) (fullBytes pool first pub) witness) = true) :
    ∀ query ∈ queries (WitnessTypeExtraction.types witness),
      Covered (by omega) tables context pool first pub fits witness query := by
  let backend := ((OraclePrimitives.algorithms tables).environment context).backend
  have referenceAccepted := (RawOracleVerifier.accepts_eval (by omega) tables context components
    (fullBytes pool first pub) (Nat.le_of_lt (fullBytes_length_lt pool first pub pubFits)) witness bounded).symm.trans success
  obtain ⟨frames, ordinary, openings, tags, count, projection, checks, calls⟩ :=
    WitnessCallProjection.accepted (OracleScriptRefinement.reference tables context) backend.hash_size
      backend.key_length pool supported pub pubFits witness referenceAccepted
  intro query member
  obtain ⟨index, _, selected⟩ := List.mem_flatMap.mp member
  have indexBound : index.val < frames.length := by rw [count]; exact index.isLt
  let frame := frames[index.val]'indexBound
  have present : frames[index.val]? = some frame := List.getElem?_eq_getElem indexBound
  obtain ⟨limit, atLimit, checked, called⟩ := WitnessCallProjection.gate_at checks present
  have same : limit = gateLimit first index := Option.some.inj (atLimit.symm.trans (gateLimit_at first index))
  subst limit
  have covered := gate large tables context components pool first pub pubFits fits witness bounded
    projection index frame present checked (fun _ member => calls (called member))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at selected
  rcases selected with rfl | rfl
  · exact covered.1
  · exact covered.2

end PQSBImprove.Security.WitnessShortReceipts
