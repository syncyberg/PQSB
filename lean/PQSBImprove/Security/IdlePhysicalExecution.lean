/- The explicit idle source game is realized by a public physical program:
enriched pre, full discarded SHA scan, and ordinary post. On its visible
good event, the proof-only label scan can be replaced without changing any
return, raw receipt or cache field. Dummy erasure is a later static-table
argument and is not performed inside this stateful equality. -/
import PQSBImprove.Security.IdlePhaseAlignment
import PQSBImprove.Security.PhysicalDummyScan

namespace PQSBImprove.Security.IdlePhysicalExecution
open OracleComp OracleSpec Selection Segwit Sighash CanonicalFields Transaction
open TypedHashChain ByteDoubleHash ByteOracleDomains LazyDoubleHash
open Generator SigningWordFibers

variable {bound count : Nat} {Before After : Type}
    (enough : 520 ≤ bound) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound)
    (contexts : Before → Context)
    (components : ∀ before, FullChallengeProgram.ComponentFits bound (contexts before))
    (pre : OracleComp (SharedBaseQueries.RawSpec bound) Before)
    (nonces : Fin count → SourceByteBounds.Nonce)
    (post : SourceExecution.Prior bound Before → SourceExecution.Release count GeneralPayload.Payload →
      OracleComp (SharedBaseQueries.RawSpec bound) After)

/-- Public executable client: its oracle replies, not hidden tables,
determine every actual SHA address. -/
def physical : OracleComp (SharedBaseQueries.RawSpec bound) (SourceExecution.Prior bound Before × After) := do
  let prior ← (SourceSigningPrephase.enrich enough contexts components pre).withQueryLog
  let _ ← DummyPrefix.source enough pool first pub fits (contexts prior.1.1) prior.1.2
    ((List.ofFn (id : Fin count → Fin count)).map nonces)
  let result ← post prior none
  pure (prior, result)

variable (alpha : Outside32 bound → Middle) (beta : Middle → Middle)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
    (terminal : Input bound → Terminal) (answers : AdaptiveBlocks.Answers Fields)

/-- Proof-only label form used to reconstruct the idle cache. -/
noncomputable def labeled : OracleComp (splitSpec bound) (SourceExecution.Prior bound Before × After) := do
  let prior ← SourceExecution.compileTyped enough terminal (SourceSigningPrephase.enrich enough contexts components pre).withQueryLog
  let _ ← RoutingPrefix.scan ((List.ofFn (id : Fin count → Fin count)).flatMap fun index =>
    SourceScanOrder.candidateLabels enough pool first pub fits alpha outside (contexts prior.1.1) prior.1.2 (nonces index))
  let result ← SourceExecution.compileTyped enough terminal (post prior none)
  pure (prior, result)

local notation "flat" => PrefixCounting.flat bound pool first pub fits outside answers
local notation "prior" => IdlePhaseAlignment.before enough pool first pub fits alpha beta outside terminal contexts components pre answers
local notation "scan" => PrefixCounting.observation alpha beta flat
  (RoutingPrefix.scan (IdlePhaseAlignment.labels enough pool first pub fits alpha beta outside terminal contexts components pre nonces answers)) prior.2
local notation "later" => IdlePhaseAlignment.actual enough pool first pub fits alpha beta outside terminal contexts components pre nonces post answers

/-- The labeled program contains exactly the actual three phases. -/
theorem labeled_phases : PrefixCounting.observation alpha beta flat
    (labeled enough pool first pub fits contexts components pre nonces post alpha outside terminal) (empty _ _) =
    (((prior.1.1, later.1.1), prior.1.2 ++ scan.1.2 ++ later.1.2), later.2) := by
  simp only [labeled, SourceExecution.observation_bind, PrefixCounting.observation_pure,
    List.append_nil, List.append_assoc, IdlePhaseAlignment.before, IdlePhaseAlignment.labels,
    IdlePhaseAlignment.actual, IdlePhaseAlignment.cache]

/-- Actual final goodness supplies the same-run receipt agreement needed
to replace the whole scan by its physical source program. -/
theorem observation
    (good : (PrefixCounting.observation alpha beta flat
      (labeled enough pool first pub fits contexts components pre nonces post alpha outside terminal) (empty _ _)).2.failed = false) :
    PrefixCounting.observation alpha beta flat
      (SourceExecution.compileTyped enough terminal (physical enough pool first pub fits contexts components pre nonces post)) (empty _ _) =
    PrefixCounting.observation alpha beta flat
      (labeled enough pool first pub fits contexts components pre nonces post alpha outside terminal) (empty _ _) := by
  let run := SourceExecution.fullRun alpha beta flat
    (labeled enough pool first pub fits contexts components pre nonces post alpha outside terminal) good
  have included : scan.1.2 ⊆ run.result.1.2 := by
    change scan.1.2 ⊆ (PrefixCounting.observation alpha beta flat
      (labeled enough pool first pub fits contexts components pre nonces post alpha outside terminal) (empty _ _)).1.2
    rw [labeled_phases]
    intro entry member
    exact List.mem_append_left _ (List.mem_append_right _ member)
  have replaced := PhysicalDummyScan.observation enough pool first pub fits outside (contexts prior.1.1.1.1) prior.1.1.1.2
    nonces (List.ofFn (id : Fin count → Fin count)) run answers rfl terminal prior.2 included
  change PrefixCounting.observation alpha beta flat
    (SourceExecution.compileTyped enough terminal (DummyPrefix.source enough pool first pub fits
      (contexts prior.1.1.1.1) prior.1.1.1.2 ((List.ofFn (id : Fin count → Fin count)).map nonces))) prior.2 = scan at replaced
  rw [labeled_phases]
  simp only [physical, SourceExecution.compileTyped_bind, SourceExecution.compileTyped_pure,
    SourceExecution.observation_bind, PrefixCounting.observation_pure, List.append_nil, List.append_assoc]
  change
    (let scanned := PrefixCounting.observation alpha beta flat
          (SourceExecution.compileTyped enough terminal (DummyPrefix.source enough pool first pub fits
            (contexts prior.1.1.1.1) prior.1.1.1.2 ((List.ofFn (id : Fin count → Fin count)).map nonces))) prior.2
     let final := PrefixCounting.observation alpha beta flat
          (SourceExecution.compileTyped enough terminal (post prior.1.1 none)) scanned.2
     (((prior.1.1, final.1.1), prior.1.2 ++ (scanned.1.2 ++ final.1.2)), final.2)) = _
  rw [replaced]
  rfl

/-- The source comparison's visible good flag, rather than a new semantic
premise, identifies the same actual physical execution and its final cache. -/
theorem visible_observation (oracle : UpstreamTable)
    (good : SourceViewSafety.Good enough pool first pub fits outside alpha contexts nonces
      (IdlePhaseAlignment.view enough pool first pub fits alpha beta outside terminal contexts components pre nonces post oracle answers)) :
    PrefixCounting.observation alpha beta flat
      (SourceExecution.compileTyped enough terminal (physical enough pool first pub fits contexts components pre nonces post)) (empty _ _) =
    (((prior.1.1, later.1.1), prior.1.2 ++ scan.1.2 ++ later.1.2), later.2) := by
  have afterGood := (IdlePhaseAlignment.good_iff enough pool first pub fits alpha beta outside terminal contexts components pre nonces post oracle answers).mp good
  have wholeGood : (PrefixCounting.observation alpha beta flat
      (labeled enough pool first pub fits contexts components pre nonces post alpha outside terminal) (empty _ _)).2.failed = false := by
    rw [labeled_phases]
    exact afterGood
  rw [observation enough pool first pub fits contexts components pre nonces post alpha beta outside terminal answers wholeGood,
    labeled_phases]

end PQSBImprove.Security.IdlePhysicalExecution
