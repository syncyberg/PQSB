/- A public SHA patch suppresses exactly its selected original reads.
Every non-selected SHA receipt of the modified-table client is a literal
receipt of the public patched program under the original table. -/
import PQSBImprove.Security.WitnessDecoderCache
import PQSBImprove.Security.WitnessVerifierReceipts
import PQSBImprove.Security.SourcePostCompletion

namespace PQSBImprove.Security.PatchReadForwarding
open OracleComp OracleSpec Selection Segwit Transaction
open TypedHashChain ByteOracleDomains PublicWitnessPrograms SourceScanTrace

variable {bound : Nat} {Value : Type}

/-- The ordered typed query log is the original modified-table log with
only the locally answered queries removed. Repeated reads are retained. -/
theorem typed_log (enough : 32 ≤ bound) (patch : Patch) (oracle : FullInput bound → Item)
    (client : OracleComp (SharedBaseQueries.RawSpec bound) Value) :
    tableQueryLog (PublicWitnessPrograms.execute enough patch client) oracle =
      (tableQueryLog client (PublicWitnessPrograms.oracle enough patch oracle)).filter
        (fun entry => (choose enough patch entry.1).isNone) := by
  induction client using OracleComp.inductionOn with
  | pure value => rfl
  | query_bind query next ih =>
    simp only [PublicWitnessPrograms.execute, simulateQ_bind, simulateQ_spec_query]
    rw [tableQueryLog_bind]
    cases selected : choose enough patch query with
    | none =>
      have replyEq : PublicWitnessPrograms.oracle enough patch oracle query = oracle query := by
        simp only [PublicWitnessPrograms.oracle, selected]
      simp only [handler, tableQueryLog_query, evalWithAnswerFn_liftM_query,
        QueryImpl.ofFn_apply, tableQueryLog_query_bind, replyEq, List.filter_cons,
        selected, Option.isNone_none, ite_true, List.singleton_append]
      exact congrArg (List.cons _) (ih (oracle query))
    | some gate =>
      have replyEq : PublicWitnessPrograms.oracle enough patch oracle query = reply patch gate := by
        simp only [PublicWitnessPrograms.oracle, selected]
      simp only [handler, tableQueryLog_pure, evalWithAnswerFn_pure, List.nil_append,
        tableQueryLog_query_bind, replyEq, List.filter_cons, selected,
        Option.isNone_some, Bool.false_eq_true, ite_false]
      exact ih (reply patch gate)

private theorem sha_route (tables : FullTables bound) (input : ByteDoubleHash.Input bound) :
    tableQueryLog (OracleScript.route tables.2 (.inl input)) tables.1 = [⟨input, tables.1 input⟩] := rfl

private theorem terminal_route (tables : FullTables bound) (depth : Fin 1) (input : ByteDoubleHash.Input bound) :
    tableQueryLog (OracleScript.route tables.2 (.inr (depth, input))) tables.1 = [] := rfl

/-- Forwarding preserves the actual response as well as its byte address. -/
theorem receipt (enough : 32 ≤ bound) (patch : Patch) (tables : FullTables bound)
    (client : OracleComp (SharedBaseQueries.RawSpec bound) Value) (entry : Sigma (ByteDoubleHash.byteSpec bound))
    (absent : choose enough patch (.inl entry.1) = none)
    (present : entry ∈ rawLog (PatchedWitnessDecoder.modified enough patch tables) client) :
    entry ∈ rawLog tables (PublicWitnessPrograms.execute enough patch client) := by
  rw [rawLog_expand] at present
  obtain ⟨⟨query, value⟩, member, inside⟩ := List.mem_flatMap.mp present
  cases query with
  | inl input =>
    rw [sha_route] at inside
    have same := List.mem_singleton.mp inside
    subst entry
    have valueEq : (PatchedWitnessDecoder.modified enough patch tables).1 input = tables.1 input := by
      simp only [PatchedWitnessDecoder.modified, absent]
    rw [rawLog_expand, typed_log, ← PatchedWitnessDecoder.lift_modified]
    apply List.mem_flatMap.mpr
    refine ⟨⟨.inl input, value⟩, List.mem_filter.mpr ⟨member, ?_⟩, ?_⟩
    · simp only [absent, Option.isNone_none]
    · rw [sha_route, valueEq]
      exact List.mem_cons_self
  | inr pair =>
    rcases pair with ⟨depth, input⟩
    rw [terminal_route] at inside
    exact False.elim (List.not_mem_nil inside)

/-- The actual completed raw verifier supplies every non-intercepted
opening receipt to the original public patched execution. -/
theorem completed_opening (large : 4000000 ≤ bound) (patch : Patch) (tables : FullTables bound)
    (references : Fin 113 → ReferenceOpening) (pool : Bytecode.CommitmentPool)
    (poolEq : pool = referencePool
      (OraclePrimitives.algorithms (PatchedWitnessDecoder.modified (by omega) patch tables)).scriptHash references)
    {first : Nat} (supported : first ∈ [55, 56, 57, 58]) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (coins : UtxoSet) (raw : Value → Bytes) (index : Value → Nat)
    (client : OracleComp (SharedBaseQueries.RawSpec bound) Value)
    (proof : RawAcceptedPrefix.Evidence (PatchedWitnessDecoder.modified (by omega) patch tables)
      references first pub coins (fun value => ⟨raw value, index value⟩)
      (evalWithAnswerFn (QueryImpl.ofFn (PatchedWitnessDecoder.modified (by omega) patch tables).1)
        (RawAcceptedPrefix.complete large tables.2 pool first pub pubFits coins (fun value => ⟨raw value, index value⟩)
          (OracleScript.compile tables.2 client))))
    (position : Fin 8)
    (absent : choose (by omega : 32 ≤ bound) patch
      (.inl (widen (by omega : 520 ≤ bound) (WitnessPayloadDecoder.opening proof.reported.witness position))) = none) :
    BaseClassifierReads.receipt (by omega : 520 ≤ bound) tables
      (WitnessPayloadDecoder.opening proof.reported.witness position) ∈
      rawLog tables (PublicWitnessPrograms.execute (by omega) patch
        (SourcePostCompletion.checked large tables.2 pool first pub pubFits coins raw index client)) := by
  have source := WitnessVerifierReceipts.completed_opening large
    (PatchedWitnessDecoder.modified (by omega) patch tables) references pool poolEq supported pub pubFits
    coins (fun value => ⟨raw value, index value⟩) (OracleScript.compile tables.2 client) proof position
  have original := receipt (by omega) patch tables
    (SourcePostCompletion.checked large tables.2 pool first pub pubFits coins raw index client)
    (BaseClassifierReads.receipt (by omega) (PatchedWitnessDecoder.modified (by omega) patch tables)
      (WitnessPayloadDecoder.opening proof.reported.witness position)) absent (by
        change _ ∈ tableQueryLog (OracleScript.compile tables.2
          (SourcePostCompletion.checked large tables.2 pool first pub pubFits coins raw index client))
          (PatchedWitnessDecoder.modified (by omega) patch tables).1
        rw [SourcePostCompletion.checked_compile]
        exact source)
  have unchanged : BaseClassifierReads.receipt (by omega : 520 ≤ bound)
      (PatchedWitnessDecoder.modified (by omega) patch tables) (WitnessPayloadDecoder.opening proof.reported.witness position) =
      BaseClassifierReads.receipt (by omega) tables (WitnessPayloadDecoder.opening proof.reported.witness position) := by
    unfold BaseClassifierReads.receipt
    congr 1
    change (match choose (by omega) patch (.inl (widen (by omega : 520 ≤ bound) (WitnessPayloadDecoder.opening proof.reported.witness position))) with
      | none => _ | some gate => _) = _
    rw [absent]
  rw [unchanged] at original
  exact original

end PQSBImprove.Security.PatchReadForwarding
