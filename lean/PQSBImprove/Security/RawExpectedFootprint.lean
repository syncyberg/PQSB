/- Public memoized execution of the exact raw expected-script verifier,
report and completion. Native envelopes add at most two SHA accesses to the
proved 100-cell checked footprint. The byte-only Expected condition remains
explicit; differing scripts retain the original collision/budget split. -/
import PQSBImprove.Security.CheckedMetadataFootprint

namespace PQSBImprove.Security.RawExpectedFootprint
open OracleComp OracleSpec Selection Segwit Transaction Sighash
open TypedHashChain ByteOracleDomains ByteDoubleHash SourceScanTrace WitnessLocality CompletionExecution

variable {bound : Nat}

private theorem complete_bind_log {A B : Type} (enough : 32 ≤ bound) (requested : B → List (Input bound))
    (client : OracleComp (byteSpec bound) A) (next : A → OracleComp (byteSpec bound) B)
    (table : Input bound → Middle) :
    tableQueryLog (shaComplete enough requested (client >>= next)) table =
      tableQueryLog client table ++ tableQueryLog
        (shaComplete enough requested (next (evalWithAnswerFn (QueryImpl.ofFn table) client))) table := by
  simp only [sha_complete_log, tableQueryLog_bind, evalWithAnswerFn_bind, List.append_assoc]

private theorem complete_false (enough : 32 ≤ bound) (table : Input bound → Middle)
    (raw : Bytes) (index : Nat) (coins : UtxoSet) :
    tableQueryLog (shaComplete enough RawCheckedMetadata.requests
      (pure (false, none) : OracleComp (byteSpec bound) (RawCheckedMetadata.Result bound raw index coins))) table = [] := by
  simp [sha_complete_log, RawCheckedMetadata.requests]

attribute [local irreducible] fullBytes EffectfulScript.accepts

/-- Reporting preserves the verification Bool, while completion depends
only on the actual optional metadata. This identity concerns the complete
logical log, not an assumed equivalence of accepted return values. -/
private theorem body_log (large : 4000000 ≤ bound) (tables : FullTables bound)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (raw : Bytes) (index : Nat) (coins : UtxoSet) (prepared : Prepared raw index coins) (witness : Stack) :
    tableQueryLog (shaComplete (by omega) RawCheckedMetadata.requests
      (do
        let accepted ← EffectfulScript.accepts (OracleScript.crypto tables.2 prepared.context) (fullBytes pool first pub) witness
        if accepted then
          (fun metadata => (true, metadata.map (fun value =>
            (⟨prepared, witness, value⟩ : RawCheckedMetadata.Report bound raw index coins)))) <$>
            OracleScript.compile tables.2 (MetadataProgram.witnessProgram prepared.context pool first pub witness
              (RawCheckedMetadata.script_fits large pool first pub pubFits)
              (PreparedComponentBounds.componentFits large prepared))
        else pure (false, none))) tables.1 =
      tableQueryLog (CheckedMetadataFootprint.complete (by omega) tables.2 prepared.context pool first pub witness
        (RawCheckedMetadata.script_fits large pool first pub pubFits)
        (PreparedComponentBounds.componentFits large prepared)) tables.1 := by
  simp only [CheckedMetadataFootprint.complete, sha_complete_log, tableQueryLog_bind,
    evalWithAnswerFn_bind, MetadataProgram.checked, MetadataProgram.guarded]
  cases accepted : evalWithAnswerFn (QueryImpl.ofFn tables.1)
      (EffectfulScript.accepts (OracleScript.crypto tables.2 prepared.context) (fullBytes pool first pub) witness) <;>
    simp only [Bool.false_eq_true, ite_false, ite_true,
      List.append_nil, evalWithAnswerFn_pure, RawCheckedMetadata.requests,
      CheckedMetadataFootprint.requested, Option.toList_none, List.flatMap_nil,
      tableQueryLog, runLog_map, evalWithAnswerFn_map]
  all_goals cases (evalWithAnswerFn (QueryImpl.ofFn tables.1)
      (OracleScript.compile tables.2 (MetadataProgram.witnessProgram prepared.context pool first pub witness
        (RawCheckedMetadata.script_fits large pool first pub pubFits)
        (PreparedComponentBounds.componentFits large prepared)))) <;> rfl

/-- A bounded upper list is derived from the actual parsed expected bytes
and same-table execution, including all envelope/rejection branches. -/
theorem footprint_exists (large : 4000000 ≤ bound) (tables : FullTables bound)
    (pool : Bytecode.CommitmentPool) {first : Nat} (supported : first ∈ [55,56,57,58])
    (pub : Bytes) (pubFits : pub.length ≤ 75) (raw : Bytes) (index : Nat) (coins : UtxoSet)
    (expected : ExpectedScriptCost.Expected pool first pub raw index coins) :
    ∃ receipts : QueryLog (byteSpec bound), receipts.length ≤ 102 ∧
      tableQueryLog (RawCheckedMetadata.complete large tables.2 pool first pub pubFits raw index coins) tables.1 ⊆ receipts := by
  have scriptFits : (fullBytes pool first pub).length ≤ bound := by
    have length := fullBytes_length_lt pool first pub pubFits
    omega
  let envelopeLog := tableQueryLog (RawOracleVerifier.sha tables.2 (fullBytes pool first pub)) tables.1
  have prefixSize : envelopeLog.length = 1 := by
    dsimp only [envelopeLog]
    rw [RawCheckedMetadata.sha_log tables _ scriptFits]
    rfl
  unfold RawCheckedMetadata.complete RawCheckedMetadata.program RawOracleVerifier.generated
  rw [Generator.script_eq_fullBytes pool supported pub pubFits]
  cases found : prepare raw index coins with
  | none =>
    refine ⟨[], by simp, ?_⟩
    simp [sha_complete_log, RawCheckedMetadata.requests]
  | some prepared =>
    simp only [bind_assoc]
    rw [complete_bind_log, RawOracleVerifier.sha_eval tables _ scriptFits]
    dsimp only
    by_cases locking : prepared.output.script = [0, 32] ++ List.ofFn ((OraclePrimitives.algorithms tables).sha256 (fullBytes pool first pub))
    · simp only [locking, ite_true]
      unfold RawOracleVerifier.native
      cases split : splitWitness prepared.wire with
      | none =>
        refine ⟨envelopeLog, by omega, ?_⟩
        simp only [pure_bind, Bool.false_eq_true, ite_false, complete_false, List.append_nil]
        exact List.Subset.refl _
      | some pair =>
        rcases pair with ⟨script, witness⟩
        have same := expected prepared found script witness split
        subst script
        dsimp only
        by_cases envelope : RawOracleVerifier.Envelope prepared.input.scriptSig (fullBytes pool first pub) witness
        · simp only [envelope, ite_true, bind_assoc]
          rw [complete_bind_log, RawOracleVerifier.sha_eval tables _ scriptFits]
          simp only [ite_true]
          have report : RawCheckedMetadata.report large tables.2 pool first pub pubFits raw index coins =
              (fun metadata => metadata.map (fun value => (⟨prepared, witness, value⟩ : RawCheckedMetadata.Report bound raw index coins))) <$>
                OracleScript.compile tables.2 (MetadataProgram.witnessProgram prepared.context pool first pub witness
                  (RawCheckedMetadata.script_fits large pool first pub pubFits)
                  (PreparedComponentBounds.componentFits large prepared)) := by
            simp only [RawCheckedMetadata.report, found, split, ite_true]
          rw [report]
          simp only [Functor.map_map]
          rw [body_log large tables pool first pub pubFits raw index coins prepared witness]
          let body := CheckedMetadataFootprint.footprint (by omega) tables prepared.context pool first pub witness
            (RawCheckedMetadata.script_fits large pool first pub pubFits) (PreparedComponentBounds.componentFits large prepared)
          have bodySize := CheckedMetadataFootprint.length_le (by omega) tables prepared.context pool supported pub pubFits witness
            (RawCheckedMetadata.script_fits large pool first pub pubFits) (PreparedComponentBounds.componentFits large prepared)
          change body.length ≤ 100 at bodySize
          refine ⟨envelopeLog ++ envelopeLog ++ body, by simp only [List.length_append]; omega, ?_⟩
          intro entry member
          rcases List.mem_append.mp member with outer | rest
          · exact List.mem_append_left _ (List.mem_append_left _ outer)
          · rcases List.mem_append.mp rest with inner | checked
            · exact List.mem_append_left _ (List.mem_append_right _ inner)
            · exact List.mem_append_right _ (CheckedMetadataFootprint.coverage large tables prepared.context pool supported pub pubFits
                witness envelope.2.2 _ _ checked)
        · refine ⟨envelopeLog, by omega, ?_⟩
          simp only [envelope, ite_false, pure_bind, Bool.false_eq_true, ite_false, complete_false, List.append_nil]
          exact List.Subset.refl _
    · refine ⟨envelopeLog, by omega, ?_⟩
      simp only [locking, ite_false, pure_bind, Bool.false_eq_true, ite_false, complete_false, List.append_nil]
      exact List.Subset.refl _

/-- The public compiler receives only the original transaction inputs and
fixed terminal table. Its result retains original acceptance, optional report
and every chronological logical SHA receipt. -/
def program (large : 4000000 ≤ bound) (terminal : Input bound → Terminal)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (raw : Bytes) (index : Nat) (coins : UtxoSet) :=
  MemoizedQueries.publicProgram (RawCheckedMetadata.complete large terminal pool first pub pubFits raw index coins)

theorem program_eval (large : 4000000 ≤ bound) (tables : FullTables bound)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (raw : Bytes) (index : Nat) (coins : UtxoSet) :
    (evalWithAnswerFn (QueryImpl.ofFn tables.1) (program large tables.2 pool first pub pubFits raw index coins)).1 =
      (evalWithAnswerFn (QueryImpl.ofFn tables.1) (RawCheckedMetadata.complete large tables.2 pool first pub pubFits raw index coins),
       tableQueryLog (RawCheckedMetadata.complete large tables.2 pool first pub pubFits raw index coins) tables.1) :=
  MemoizedQueries.public_eval _ _

attribute [local irreducible] RawCheckedMetadata.complete

/-- The actual expected-script public program has a literal external 102
budget on all answers. This is not a budget for differing witness scripts. -/
theorem program_bound (large : 4000000 ≤ bound) (terminal : Input bound → Terminal)
    (pool : Bytecode.CommitmentPool) {first : Nat} (supported : first ∈ [55,56,57,58])
    (pub : Bytes) (pubFits : pub.length ≤ 75) (raw : Bytes) (index : Nat) (coins : UtxoSet)
    (expected : ExpectedScriptCost.Expected pool first pub raw index coins) :
    IsTotalQueryBound (program large terminal pool first pub pubFits raw index coins) 102 := by
  classical
  apply MemoizedQueries.program_bound_of_footprint
  intro table _
  obtain ⟨receipts, size, covered⟩ := footprint_exists large (table, terminal) pool supported pub pubFits raw index coins expected
  have included : ((∅ : (byteSpec bound).QueryCache).uncached
      ((tableQueryLog (RawCheckedMetadata.complete large terminal pool first pub pubFits raw index coins) table).map Sigma.fst)) ⊆
      (receipts.map Sigma.fst).toFinset := by
    intro input member
    obtain ⟨entry, present, same⟩ := List.mem_map.mp (QueryCache.mem_uncached.mp member).1
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨entry, covered present, same⟩)
  exact (Finset.card_le_card included).trans
    ((List.toFinset_card_le _).trans (by simpa only [List.length_map] using size))

/-- The same exact public program retains the arbitrary-script bound when
the parsed bytes do not identify the fixed expected script. -/
theorem split_bound (large : 4000000 ≤ bound) (terminal : Input bound → Terminal)
    (pool : Bytecode.CommitmentPool) {first : Nat} (supported : first ∈ [55,56,57,58])
    (pub : Bytes) (pubFits : pub.length ≤ 75) (raw : Bytes) (index : Nat) (coins : UtxoSet) :
    IsTotalQueryBound (program large terminal pool first pub pubFits raw index coins)
      (if ExpectedScriptCost.Expected pool first pub raw index coins then 102 else 80068) := by
  split
  · exact program_bound large terminal pool supported pub pubFits raw index coins ‹_›
  · exact MemoizedQueries.program_bound _ _ _
      (RawCheckedMetadata.complete_budget large terminal pool first pub pubFits raw index coins)

/-- Acceptance justifies the smaller byte branch only alongside the actual
differing-script SHA collision. No target security inequality is assumed. -/
theorem accepted_bound_or_collision (large : 4000000 ≤ bound) (tables : FullTables bound)
    (pool : Bytecode.CommitmentPool) {first : Nat} (supported : first ∈ [55,56,57,58])
    (pub : Bytes) (pubFits : pub.length ≤ 75) (raw : Bytes) (index : Nat) (coins : UtxoSet)
    (accepted : OracleSoundness.verifyGenerated (OraclePrimitives.algorithms tables) pool first pub raw index coins = true) :
    IsTotalQueryBound (program large tables.2 pool first pub pubFits raw index coins) 102 ∨
      ∃ prepared : Prepared raw index coins, prepare raw index coins = some prepared ∧
        ∃ (script : Bytes) (witness : Stack), prepared.wire = witness.reverse ++ [script] ∧
          HashCollision (OraclePrimitives.algorithms tables).sha256 (fullBytes pool first pub) script := by
  rcases ExpectedScriptCost.accepted_expected_or_collision tables pool supported pub pubFits raw index coins accepted with expected | collision
  · exact Or.inl (program_bound large tables.2 pool supported pub pubFits raw index coins expected)
  · exact Or.inr collision

end PQSBImprove.Security.RawExpectedFootprint
