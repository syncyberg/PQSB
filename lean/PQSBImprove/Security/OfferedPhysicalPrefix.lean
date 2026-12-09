/- The actual offered prefix is a public physical SHA program. A good
restored post implies goodness of the original enriched-pre/label-scan
prefix, which identifies every discarded physical scan reply and cache
field. This is a same-run equality; no scan erasure, fresh-table law, or
reconstruction of an unobserved rejected value is assumed. -/
import PQSBImprove.Security.OfferedRestoredExecution
import PQSBImprove.Security.PhysicalDummyScan

namespace PQSBImprove.Security.OfferedPhysicalPrefix
open OracleComp OracleSpec Selection Segwit Sighash CanonicalFields Transaction
open TypedHashChain ByteDoubleHash ByteOracleDomains LazyDoubleHash
open Generator SigningWordFibers

variable {bound count : Nat} {Before After : Type}
    (enough : 520 ≤ bound) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound) (contexts : Before → Context)
    (components : ∀ before, FullChallengeProgram.ComponentFits bound (contexts before))
    (pre : OracleComp (SharedBaseQueries.RawSpec bound) Before)
    (nonces : Fin count → SourceByteBounds.Nonce) (selected : Fin count)

/-- The public program uses only actual preread replies and the independently
offered position. It never tests any discarded candidate for success. -/
def physical : OracleComp (SharedBaseQueries.RawSpec bound) (SourceExecution.Prior bound Before) := do
  let prior ← (SourceSigningPrephase.enrich enough contexts components pre).withQueryLog
  let _ ← DummyPrefix.source enough pool first pub fits (contexts prior.1.1) prior.1.2
    (DummyOfferedWitness.noncePrefix nonces selected)
  pure prior

variable (alpha : Outside32 bound → Middle) (beta : Middle → Middle)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
    (terminal : Input bound → Terminal) (answers : AdaptiveBlocks.Answers Fields)

noncomputable def labeled : OracleComp (splitSpec bound) (SourceExecution.Prior bound Before) := do
  let prior ← SourceExecution.compileTyped enough terminal (SourceSigningPrephase.enrich enough contexts components pre).withQueryLog
  let _ ← RoutingPrefix.scan ((OfferedRetainedAverage.positions selected).flatMap fun index =>
    SourceScanOrder.candidateLabels enough pool first pub fits alpha outside (contexts prior.1.1) prior.1.2 (nonces index))
  pure prior

local notation "flat" => PrefixCounting.flat bound pool first pub fits outside answers
local notation "prior" => OfferedRestoredExecution.before enough pool first pub fits alpha beta outside terminal contexts components pre answers
local notation "scan" => PrefixCounting.observation alpha beta flat
  (RoutingPrefix.scan (OfferedRestoredExecution.labels enough pool first pub fits alpha beta outside terminal contexts components pre nonces answers selected)) prior.2

/-- The prefix retains the original prequery log and every attempted label
through the offered position, including repetitions. -/
theorem labeled_phases : PrefixCounting.observation alpha beta flat
    (labeled enough pool first pub fits contexts components pre nonces selected alpha outside terminal) (empty _ _) =
    ((prior.1.1, prior.1.2 ++ scan.1.2), scan.2) := by
  simp only [labeled, SourceExecution.observation_bind, PrefixCounting.observation_pure,
    List.append_nil, OfferedRestoredExecution.before, OfferedRestoredExecution.labels]

theorem noncePrefix_eq : DummyOfferedWitness.noncePrefix nonces selected =
    (OfferedRetainedAverage.positions selected).map nonces := by
  simp only [DummyOfferedWitness.noncePrefix, OfferedRetainedAverage.positions,
    List.map_take, List.map_ofFn, Function.comp_def, id_eq]

/-- The selected physical candidate is actually executed in this public
prefix, including under an arbitrary static full oracle. -/
theorem candidate_included (tables : FullTables bound) :
    let before := evalWithAnswerFn (QueryImpl.ofFn (liftFull tables))
      (SourceSigningPrephase.enrich enough contexts components pre).withQueryLog
    SourceScanTrace.rawLog tables
      (SourceScan.afterPreread enough pool first pub fits (contexts before.1.1) before.1.2 (nonces selected)) ⊆
      SourceScanTrace.rawLog tables (physical enough pool first pub fits contexts components pre nonces selected) := by
  dsimp only
  simp only [physical, SourceScanTrace.rawLog_bind, SourceScanTrace.rawLog_pure, List.append_nil,
    DummyPrefix.source_rawLog]
  intro entry present
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨nonces selected, PublicPatchPreparation.offered_mem nonces selected, present⟩

/-- Goodness is used only to recover the actually observed physical replies;
the complete prefix return/log/cache then agrees exactly. -/
theorem observation
    (good : (PrefixCounting.observation alpha beta flat
      (labeled enough pool first pub fits contexts components pre nonces selected alpha outside terminal) (empty _ _)).2.failed = false) :
    PrefixCounting.observation alpha beta flat
      (SourceExecution.compileTyped enough terminal
        (physical enough pool first pub fits contexts components pre nonces selected)) (empty _ _) =
    PrefixCounting.observation alpha beta flat
      (labeled enough pool first pub fits contexts components pre nonces selected alpha outside terminal) (empty _ _) := by
  let run := SourceExecution.fullRun alpha beta flat
    (labeled enough pool first pub fits contexts components pre nonces selected alpha outside terminal) good
  have included : scan.1.2 ⊆ run.result.1.2 := by
    change scan.1.2 ⊆ (PrefixCounting.observation alpha beta flat
      (labeled enough pool first pub fits contexts components pre nonces selected alpha outside terminal) (empty _ _)).1.2
    rw [labeled_phases]
    exact fun _ member => List.mem_append_right _ member
  have replaced := PhysicalDummyScan.observation enough pool first pub fits outside
    (contexts prior.1.1.1.1) prior.1.1.1.2 nonces (OfferedRetainedAverage.positions selected)
    run answers rfl terminal prior.2 included
  change PrefixCounting.observation alpha beta flat
    (SourceExecution.compileTyped enough terminal (DummyPrefix.source enough pool first pub fits
      (contexts prior.1.1.1.1) prior.1.1.1.2 ((OfferedRetainedAverage.positions selected).map nonces))) prior.2 = scan at replaced
  rw [labeled_phases]
  simp only [physical, noncePrefix_eq, SourceExecution.compileTyped_bind, SourceExecution.compileTyped_pure,
    SourceExecution.observation_bind, PrefixCounting.observation_pure, List.append_nil]
  change
    (let scanned := PrefixCounting.observation alpha beta flat
      (SourceExecution.compileTyped enough terminal (DummyPrefix.source enough pool first pub fits
        (contexts prior.1.1.1.1) prior.1.1.1.2 ((OfferedRetainedAverage.positions selected).map nonces))) prior.2
     ((prior.1.1, prior.1.2 ++ scanned.1.2), scanned.2)) = _
  rw [replaced]

/-- The offered source view's existing visible-good predicate supplies the
prefix condition. No additional good-cache event is introduced. -/
theorem visible_observation
    (post : SourceExecution.Prior bound Before → SourceExecution.Release count GeneralPayload.Payload →
      OracleComp (SharedBaseQueries.RawSpec bound) After)
    (oracle : UpstreamTable) (payload : GeneralPayload.Payload) (words : WordBlock)
    (good : SourceViewSafety.Good enough pool first pub fits outside alpha contexts nonces
      (OfferedRestoredExecution.view enough pool first pub fits alpha beta outside terminal contexts components pre nonces post oracle answers selected payload words)) :
    PrefixCounting.observation alpha beta flat
      (SourceExecution.compileTyped enough terminal
        (physical enough pool first pub fits contexts components pre nonces selected)) (empty _ _) =
      ((prior.1.1, prior.1.2 ++ scan.1.2), scan.2) := by
  have afterGood := (OfferedRestoredExecution.good_iff enough pool first pub fits alpha beta outside terminal contexts components pre nonces post oracle answers selected payload words).mp good
  have prefixGood := RestoredGeneratedSource.restored_good alpha beta
    (OfferedRestoredExecution.current enough pool first pub fits alpha beta outside terminal contexts components pre nonces answers selected words)
    (SourceExecution.compileTyped enough terminal (post prior.1.1 (some (selected, payload, words))))
    scan.2
    (OfferedRestoredExecution.cache_invariant enough pool first pub fits alpha beta outside terminal contexts components pre nonces answers selected)
    (OfferedRestoredExecution.cache_consistent enough pool first pub fits alpha beta outside terminal contexts components pre nonces answers selected).first
    afterGood
  have wholeGood : (PrefixCounting.observation alpha beta flat
      (labeled enough pool first pub fits contexts components pre nonces selected alpha outside terminal) (empty _ _)).2.failed = false := by
    rw [labeled_phases]
    exact prefixGood
  rw [observation enough pool first pub fits contexts components pre nonces selected alpha beta outside terminal answers wholeGood,
    labeled_phases]

end PQSBImprove.Security.OfferedPhysicalPrefix
