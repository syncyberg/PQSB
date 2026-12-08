/- Assemble the actual prephase, prepared source scan and postphase in one
shared-oracle execution. Good-cache replay is derived from that complete
execution. The scan uses only its visited candidate receipts, and the post
routing state is reconstructed from the released position without rejected
challenge values. Probability transport and honest-predicate locality are
separate from this deterministic execution refinement. -/
import PQSBImprove.Security.SourceScanOrder
import PQSBImprove.Security.CompletionExecution

set_option maxRecDepth 4096

namespace PQSBImprove.Security.SourceExecution
open OracleComp OracleSpec Introspection.Script Selection Segwit Sighash CanonicalFields
open TypedHashChain ByteOracleDomains ByteDoubleHash Generator SigningWordFibers
open LazyDoubleHash LazyDoubleHashFlat SourceScan SourceScanTrace SourceComponentLocality

section Observation
variable {Outer Middle A B : Type} [DecidableEq Outer] [DecidableEq Middle]

theorem observation_bind (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (client : OracleComp (spec Outer Middle) A) (next : A → OracleComp (spec Outer Middle) B)
    (cache : Cache Outer Middle) :
    PrefixCounting.observation alpha beta flat (client >>= next) cache =
      let before := PrefixCounting.observation alpha beta flat client cache
      let after := PrefixCounting.observation alpha beta flat (next before.1.1) before.2
      ((after.1.1, before.1.2 ++ after.1.2), after.2) := by
  simp only [PrefixCounting.observation, withQueryLog_bind, simulateQ_bind,
    simulateQ_map, StateT.run_bind, StateT.run_map]
  rfl

end Observation

section Run
variable {bound : Nat} {A : Type}

/-- The empty cut is an actual prefix of the same supported execution.
Its suffix-step witness is obtained from the original external execution. -/
noncomputable def fullRun (alpha : Outside32 bound → Middle) (beta : Middle → Middle)
    (flat : Outside32 bound → Middle) (client : OracleComp (splitSpec bound) A)
    (good : (PrefixCounting.observation alpha beta flat client (empty _ _)).2.failed = false) :
    AllModeSelector.Run bound A := by
  let result := PrefixCounting.observation alpha beta flat client (empty _ _)
  have supported := (InnerSelector.table_facts alpha beta flat client).1
  have existsLog := FlatQueryLog.simulated_log_exists _ _ _ supported
  let external := Classical.choose existsLog
  have logged := Classical.choose_spec existsLog
  have steps := ExternalPrefix.execution_steps client (empty _ _) (result, external)
    (support_simulateQ_subset _ _ logged)
  exact { alpha := alpha
          beta := beta
          flat := flat
          client := client
          result := result
          returned := rfl
          good := good
          before := []
          after := result.1.2
          boundary := empty _ _
          left := []
          right := external
          head := ExternalPrefix.Steps.nil _
          tail := steps
          sameRun := rfl }

end Run

section Candidate
variable {bound : Nat} {A Result : Type}

/-- Every completed prepared candidate has its exact nine block words.
The retained component pair is arbitrary: it is neither resampled nor
assumed equal to a separately evaluated preread. -/
theorem afterPreread_words (enough : 520 ≤ bound) (tables : FullTables bound)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound) (context : Context)
    (values : Middle × Middle) (nonce : SourceByteBounds.Nonce)
    (ambient : OracleComp (SharedBaseQueries.RawSpec bound) A)
    (included : rawLog tables (afterPreread enough pool first pub fits context values nonce) ⊆ rawLog tables ambient)
    (run : AllModeSelector.Run bound Result)
    (sameLog : run.result.1.2 = CausalByteHistory.relabel (by omega : 32 ≤ bound) (rawLog tables ambient))
    (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
    (answers : AdaptiveBlocks.Answers Fields)
    (factored : run.flat = PrefixCounting.flat bound pool first pub fits outside answers) :
    evalWithAnswerFn (QueryImpl.ofFn (liftFull tables))
      (afterPreread enough pool first pub fits context values nonce) =
      answers (label bound enough pool first pub fits outside context values nonce) := by
  let sequence := SourceScanOrder.sequenceInput enough nonce.1
  let digest := FullChallengeProgram.digest enough sequence.val
  let actual := preparedFields context values nonce
    (FullChallengeProgram.hash enough (liftFull tables) (littleEndian 4 nonce.1.toNat))
  have logs : rawLog tables (afterPreread enough pool first pub fits context values nonce) =
      rawLog tables digest ++ rawLog tables (FullChallengeProgram.canonical enough pool first pub fits actual) := by
    rw [afterPreread, rawLog_bind, FullChallengeProgram.digest_eval_hash]
    rfl
  have sequenceIncluded : rawLog tables digest ⊆ rawLog tables ambient := by
    intro entry member
    apply included
    rw [logs]
    exact List.mem_append_left _ member
  have sequenceKnown := known_mono (by omega) sequenceIncluded _ (digest_known enough tables sequence.val)
  have sequenceEq := recorded_sequence enough run (rawLog tables ambient) sameLog pool first pub fits
    outside answers factored (FullChallengeProgram.hash enough (liftFull tables))
    (rawLog_consistent enough tables ambient) nonce.1 sequenceKnown
  have fieldsEq : actual = label bound enough pool first pub fits outside context values nonce := by
    dsimp only [actual, preparedFields, label]
    rw [sequenceEq]
  have gatesIncluded : rawLog tables (FullChallengeProgram.canonical enough pool first pub fits actual) ⊆
      rawLog tables ambient := by
    intro entry member
    apply included
    rw [logs]
    exact List.mem_append_right _ member
  simp only [afterPreread, evalWithAnswerFn_bind, FullChallengeProgram.digest_eval_hash]
  change evalWithAnswerFn (QueryImpl.ofFn (liftFull tables))
    (FullChallengeProgram.canonical enough pool first pub fits actual) = _
  rw [FullChallengeProgram.canonical_eval, ← fieldsEq]
  funext gate
  let input := CanonicalBlocks.input bound pool first pub fits (actual, gate)
  obtain ⟨value, known⟩ := known_mono (by omega) gatesIncluded _
    (canonical_known enough tables pool first pub fits actual gate)
  have exactValue := rawLog_consistent enough tables ambient _ known
  change FullChallengeProgram.hash enough (liftFull tables) (bytes input.val) = value at exactValue
  change DoubleHashCandidates.word (FullChallengeProgram.hash enough (liftFull tables) (bytes input.val)) = _
  rw [exactValue, ← run.outer_value (by omega) (rawLog tables ambient) sameLog input value known, factored]
  rw [PrefixCounting.flat_at]
  exact CanonicalBlocks.responseEquiv.apply_symm_apply _

/-- The same actual visited scan yields the literal indexed rounds result.
No assertion is needed about any unvisited candidate or suffix receipt. -/
theorem indexed_table {X V K P N S Payload : Type} {components count : Nat}
    (enough : 520 ≤ bound) (tables : FullTables bound)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound) (context : Context) (values : Middle × Middle)
    (construction : Construction X V K P N S components WordBlock Payload) (oracle : X → V) (key : K)
    (nonces : Fin count → SourceByteBounds.Nonce)
    (ambient : OracleComp (SharedBaseQueries.RawSpec bound) A)
    (included : rawLog tables (scan (construction.search oracle key)
      (fun n => afterPreread enough pool first pub fits context values (nonces n)) (List.ofFn id)) ⊆ rawLog tables ambient)
    (run : AllModeSelector.Run bound Result)
    (sameLog : run.result.1.2 = CausalByteHistory.relabel (by omega : 32 ≤ bound) (rawLog tables ambient))
    (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
    (answers : AdaptiveBlocks.Answers Fields)
    (factored : run.flat = PrefixCounting.flat bound pool first pub fits outside answers) :
    evalWithAnswerFn (QueryImpl.ofFn (liftFull tables)) (scan (construction.search oracle key)
      (fun n => afterPreread enough pool first pub fits context values (nonces n)) (List.ofFn id)) =
      SigningPostGame.outcome construction oracle key
        (fun n => label bound enough pool first pub fits outside context values (nonces n)) answers := by
  have result := scan_rounds_visited construction oracle key (liftFull tables)
    (fun n => afterPreread enough pool first pub fits context values (nonces n))
    (fun n => answers (label bound enough pool first pub fits outside context values (nonces n))) (List.ofFn id)
    (fun n member => afterPreread_words enough tables pool first pub fits context values (nonces n) ambient
      (fun entry present => included (rawLog_mono tables _ _
        (visited_log (construction.search oracle key) _ (liftFull tables) (List.ofFn id) n member) present))
      run sameLog outside answers factored)
  simpa only [SigningPostGame.outcome, List.map_ofFn, Function.comp_def, id_eq] using result

end Candidate

section Segments
variable {bound : Nat} {A B : Type}

def compileTyped (enough : 520 ≤ bound) (terminal : Input bound → Terminal)
    (client : OracleComp (SharedBaseQueries.RawSpec bound) A) : OracleComp (splitSpec bound) A :=
  ByteDoubleHash.compile bound (by omega) (OracleScript.compile terminal client)

theorem compileTyped_bind (enough : 520 ≤ bound) (terminal : Input bound → Terminal)
    (client : OracleComp (SharedBaseQueries.RawSpec bound) A)
    (next : A → OracleComp (SharedBaseQueries.RawSpec bound) B) :
    compileTyped enough terminal (client >>= next) =
      compileTyped enough terminal client >>= fun value => compileTyped enough terminal (next value) := by
  simp only [compileTyped, OracleScript.compile, ByteDoubleHash.compile, simulateQ_bind]

theorem compileTyped_pure (enough : 520 ≤ bound) (terminal : Input bound → Terminal) (value : A) :
    compileTyped enough terminal (pure value) = pure value := rfl

theorem compileTyped_log (enough : 520 ≤ bound) (tables : FullTables bound)
    (client : OracleComp (SharedBaseQueries.RawSpec bound) A) :
    tableQueryLog (compileTyped enough tables.2 client) (splitTable bound (by omega) tables.1) =
      CausalByteHistory.relabel (by omega) (rawLog tables client) := by
  rw [compileTyped, ByteDoubleHash.compile_log]
  exact CausalByteHistory.actual_relabel (by omega) (OracleScript.compile tables.2 client) tables.1

/-- A segment is replayed from its actual initial cache using a source
recovered from the complete final cache. Inclusion is in that same full log. -/
theorem segment_replay (alpha : Outside32 bound → Middle) (beta : Middle → Middle)
    (flat : Outside32 bound → Middle) (whole : OracleComp (splitSpec bound) A)
    (good : (PrefixCounting.observation alpha beta flat whole (empty _ _)).2.failed = false)
    (segment : OracleComp (splitSpec bound) B) (cache : Cache (Outside32 bound) Middle)
    (included : (PrefixCounting.observation alpha beta flat segment cache).1.2 ⊆
      (PrefixCounting.observation alpha beta flat whole (empty _ _)).1.2) :
    let source := CompletionExecution.recovered zeroHash
      (PrefixCounting.observation alpha beta flat whole (empty _ _)).2
    (evalWithAnswerFn (QueryImpl.ofFn source) segment, tableQueryLog segment source) =
      (PrefixCounting.observation alpha beta flat segment cache).1 := by
  apply CompletionExecution.replay
  have execution := (InnerSelector.table_facts alpha beta flat whole).1
  rw [LazyDoubleHashFlat.program, FlatAgreement.fixed_run] at execution
  have cached := FlatAgreement.logged_cached flat whole (empty _ _)
    (empty_invariant _ _) (FlatAgreement.consistent_empty flat) _ execution good
  intro entry member
  unfold CompletionExecution.recovered PrefixCounting.observation
  rw [cached entry (included member)]
  rfl

theorem forget_observation (alpha : Outside32 bound → Middle) (beta : Middle → Middle)
    (flat : Outside32 bound → Middle) (client : OracleComp (splitSpec bound) A)
    (cache : Cache (Outside32 bound) Middle) :
    (simulateQ (DeferredPrivateTables.answer alpha beta flat) client).run cache =
      let actual := PrefixCounting.observation alpha beta flat client cache
      (actual.1.1, actual.2) := by
  have equal := congrArg (fun program =>
      (simulateQ (DeferredPrivateTables.answer alpha beta flat) program).run cache)
    (FlatQueryLog.forget_log client)
  simp only [simulateQ_map, StateT.run_map] at equal
  exact equal.symm

end Segments

section Assembly
variable {bound count : Nat} {Before After Payload K P N S : Type} {componentsCount : Nat}
abbrev Prior (bound : Nat) (Before : Type) :=
  (Before × (Middle × Middle)) × QueryLog (SharedBaseQueries.RawSpec bound)
abbrev Release (count : Nat) (Payload : Type) := SigningPostGame.Outcome count Payload WordBlock

variable (enough : 520 ≤ bound) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound)
    (contexts : Before → Context)
    (components : ∀ before, FullChallengeProgram.ComponentFits bound (contexts before))
    (pre : OracleComp (SharedBaseQueries.RawSpec bound) Before)
    (accept : WordBlock → Option Payload) (nonces : Fin count → SourceByteBounds.Nonce)
    (post : Prior bound Before → Release count Payload → OracleComp (SharedBaseQueries.RawSpec bound) After)

def scanClient (before : Prior bound Before) : OracleComp (SharedBaseQueries.RawSpec bound) (Release count Payload) :=
  scan accept (fun index => afterPreread enough pool first pub fits (contexts before.1.1) before.1.2 (nonces index))
    (List.ofFn id)

/-- The physical client contains the original prephase and its four-call
preread, the actual indexed first-success scan, then the actual post client. -/
def client : OracleComp (SharedBaseQueries.RawSpec bound) (Prior bound Before × Release count Payload × After) := do
  let before ← (SourceSigningPrephase.enrich enough contexts components pre).withQueryLog
  let released ← scanClient enough pool first pub fits contexts accept nonces before
  let after ← post before released
  pure (before, released, after)

variable (alpha : Outside32 bound → Middle) (beta : Middle → Middle)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
    (terminal : Input bound → Terminal) (answers : AdaptiveBlocks.Answers Fields)

noncomputable def beforePhase := PrefixCounting.observation alpha beta
  (PrefixCounting.flat bound pool first pub fits outside answers)
  (compileTyped enough terminal (SourceSigningPrephase.enrich enough contexts components pre).withQueryLog) (empty _ _)

noncomputable def scanPhase :=
  let before := beforePhase enough pool first pub fits contexts components pre alpha beta outside terminal answers
  PrefixCounting.observation alpha beta (PrefixCounting.flat bound pool first pub fits outside answers)
    (compileTyped enough terminal (scanClient enough pool first pub fits contexts accept nonces before.1.1)) before.2

noncomputable def postPhase :=
  let before := beforePhase enough pool first pub fits contexts components pre alpha beta outside terminal answers
  let scanned := scanPhase enough pool first pub fits contexts components pre accept nonces alpha beta outside terminal answers
  PrefixCounting.observation alpha beta (PrefixCounting.flat bound pool first pub fits outside answers)
    (compileTyped enough terminal (post before.1.1 scanned.1.1)) scanned.2

/-- This is one execution, with the complete chronological raw log and
actual final cache. Phase boundaries are derived by monadic execution. -/
theorem client_phases :
    PrefixCounting.observation alpha beta (PrefixCounting.flat bound pool first pub fits outside answers)
      (compileTyped enough terminal (client enough pool first pub fits contexts components pre accept nonces post)) (empty _ _) =
      let before := beforePhase enough pool first pub fits contexts components pre alpha beta outside terminal answers
      let scanned := scanPhase enough pool first pub fits contexts components pre accept nonces alpha beta outside terminal answers
      let after := postPhase enough pool first pub fits contexts components pre accept nonces post alpha beta outside terminal answers
      (((before.1.1, scanned.1.1, after.1.1), before.1.2 ++ scanned.1.2 ++ after.1.2), after.2) := by
  simp only [client, compileTyped_bind, compileTyped_pure, observation_bind, PrefixCounting.observation_pure,
    List.append_nil, List.append_assoc, beforePhase, scanPhase, postPhase]

/-- Both the scan result and its entire ordered raw label list are derived
from the same complete good execution. There is no separate label premise. -/
theorem scan_refinement
    (construction : Construction UpstreamInput Item K P N S componentsCount WordBlock Payload)
    (oracle : UpstreamTable) (key : K) (search : accept = construction.search oracle key)
    (good : (PrefixCounting.observation alpha beta (PrefixCounting.flat bound pool first pub fits outside answers)
      (compileTyped enough terminal (client enough pool first pub fits contexts components pre accept nonces post)) (empty _ _)).2.failed = false) :
    let before := beforePhase enough pool first pub fits contexts components pre alpha beta outside terminal answers
    let scanned := scanPhase enough pool first pub fits contexts components pre accept nonces alpha beta outside terminal answers
    scanned.1.1 = SigningPostGame.outcome construction oracle key
        (fun index => label bound enough pool first pub fits outside (contexts before.1.1.1.1) before.1.1.1.2 (nonces index)) answers ∧
      scanned.1.2.map Sigma.fst = SourcePostRouting.consumed
        (fun index => SourceScanOrder.candidateLabels enough pool first pub fits alpha outside
          (contexts before.1.1.1.1) before.1.1.1.2 (nonces index)) scanned.1.1 := by
  let flat := PrefixCounting.flat bound pool first pub fits outside answers
  let ambient := client enough pool first pub fits contexts components pre accept nonces post
  let whole := compileTyped enough terminal ambient
  let result := PrefixCounting.observation alpha beta flat whole (empty _ _)
  let before := beforePhase enough pool first pub fits contexts components pre alpha beta outside terminal answers
  let scanned := scanPhase enough pool first pub fits contexts components pre accept nonces alpha beta outside terminal answers
  let attempted := scanClient enough pool first pub fits contexts accept nonces before.1.1
  let tables : FullTables bound := (CompletionExecution.byteSource (by omega) result.2, terminal)
  let run := fullRun alpha beta flat whole good
  have phases := client_phases enough pool first pub fits contexts components pre accept nonces post
    alpha beta outside terminal answers
  have beforeIncluded : before.1.2 ⊆ result.1.2 := by
    change _ ⊆ (PrefixCounting.observation alpha beta flat whole (empty _ _)).1.2
    rw [phases]
    exact fun entry member => List.mem_append_left _ (List.mem_append_left _ member)
  have scanIncluded : scanned.1.2 ⊆ result.1.2 := by
    change _ ⊆ (PrefixCounting.observation alpha beta flat whole (empty _ _)).1.2
    rw [phases]
    exact fun entry member => List.mem_append_left _ (List.mem_append_right _ member)
  have beforeReplay := segment_replay alpha beta flat whole good
    (compileTyped enough terminal (SourceSigningPrephase.enrich enough contexts components pre).withQueryLog)
    (empty _ _) beforeIncluded
  have scanReplay := segment_replay alpha beta flat whole good (compileTyped enough terminal attempted) before.2 scanIncluded
  change (evalWithAnswerFn (QueryImpl.ofFn (CompletionExecution.recovered zeroHash result.2)) _, _) = before.1 at beforeReplay
  change (evalWithAnswerFn (QueryImpl.ofFn (CompletionExecution.recovered zeroHash result.2)) _, _) = scanned.1 at scanReplay
  rw [← CompletionExecution.split_byteSource (by omega) result.2] at beforeReplay scanReplay
  have beforeValue : evalWithAnswerFn (QueryImpl.ofFn (liftFull tables))
      (SourceSigningPrephase.enrich enough contexts components pre).withQueryLog = before.1.1 := by
    exact (SourceScanOrder.compiled_eval enough tables _).symm.trans (congrArg Prod.fst beforeReplay)
  have scanValue : evalWithAnswerFn (QueryImpl.ofFn (liftFull tables)) attempted = scanned.1.1 := by
    exact (SourceScanOrder.compiled_eval enough tables _).symm.trans (congrArg Prod.fst scanReplay)
  have included : rawLog tables attempted ⊆ rawLog tables ambient := by
    dsimp only [ambient, client]
    rw [rawLog_bind, beforeValue, rawLog_bind]
    exact fun entry member => List.mem_append_right _ (List.mem_append_left _ member)
  have sameLog : run.result.1.2 = CausalByteHistory.relabel (by omega : 32 ≤ bound) (rawLog tables ambient) := by
    exact (congrArg Prod.snd (CompletionExecution.byte_replay (by omega) alpha beta flat
      (OracleScript.compile terminal ambient) good)).symm
  have words := indexed_table enough tables pool first pub fits (contexts before.1.1.1.1) before.1.1.1.2
    construction oracle key nonces ambient (by simpa only [attempted, scanClient, search] using included)
    run sameLog outside answers rfl
  have labels := SourceScanOrder.indexed_labels enough tables pool first pub fits
    (contexts before.1.1.1.1) before.1.1.1.2 accept nonces ambient included run sameLog outside answers rfl
  have scanLabels : SourceScanOrder.labels enough tables attempted = scanned.1.2.map Sigma.fst := by
    have equal := congrArg (fun pair => pair.2.map Sigma.fst) scanReplay
    exact (SourceScanOrder.compiled_labels enough tables attempted).symm.trans equal
  refine ⟨?_, ?_⟩
  · exact scanValue.symm.trans (by simpa only [attempted, scanClient, search] using words)
  · rw [← scanLabels]
    exact labels.trans (congrArg (SourcePostRouting.consumed _) scanValue)

/-- This post strategy receives only the enriched pre-return and released
index/payload/word. The rejected values and hidden scan cache are absent. -/
noncomputable def postStrategy (before : SourceSigningPrephase.Return bound Before)
    (released : Release count Payload) :
    Strategy UpstreamInput Item Fields WordBlock
      ((After × QueryLog (splitSpec bound)) × PostRouting.State (Outside32 bound) Middle) :=
  SourcePostRouting.strategy pool first pub fits alpha beta outside
    (compileTyped enough terminal (post before.1 released)).withQueryLog
    (SourcePostRouting.releasedRouting alpha (PostRouting.state before.2)
      (fun index => SourceScanOrder.candidateLabels enough pool first pub fits alpha outside
        (contexts before.1.1.1) before.1.1.2 (nonces index)) released)

theorem postStrategy_bound (queries : Nat)
    (bounded : ∀ before released, IsTotalQueryBound (post before released) queries)
    (before : SourceSigningPrephase.Return bound Before) (released : Release count Payload) :
    (postStrategy enough pool first pub fits contexts nonces post alpha beta outside terminal before released).Within
      (fun _ _ => True) queries := by
  apply SourcePostRouting.strategy_bound
  rw [isTotalQueryBound_withQueryLog_iff]
  apply ByteDoubleHash.compile_budget
  exact OracleScript.compile_budget terminal _ queries (bounded before.1 released)

/-- The actual post raw return/log is reproduced from the actual pre-cache
and the derived released-index routing state, with no cached rejected words. -/
theorem post_refinement
    (construction : Construction UpstreamInput Item K P N S componentsCount WordBlock Payload)
    (oracle : UpstreamTable) (key : K) (search : accept = construction.search oracle key)
    (good : (PrefixCounting.observation alpha beta (PrefixCounting.flat bound pool first pub fits outside answers)
      (compileTyped enough terminal (client enough pool first pub fits contexts components pre accept nonces post)) (empty _ _)).2.failed = false) :
    let before := beforePhase enough pool first pub fits contexts components pre alpha beta outside terminal answers
    let scanned := scanPhase enough pool first pub fits contexts components pre accept nonces alpha beta outside terminal answers
    let after := postPhase enough pool first pub fits contexts components pre accept nonces post alpha beta outside terminal answers
    (postStrategy enough pool first pub fits contexts nonces post alpha beta outside terminal
      (before.1.1, before.2) scanned.1.1).run oracle answers = (after.1, PostRouting.state after.2) := by
  let before := beforePhase enough pool first pub fits contexts components pre alpha beta outside terminal answers
  have refinement := scan_refinement enough pool first pub fits contexts components pre accept nonces post
    alpha beta outside terminal answers construction oracle key search good
  have valid : DeferredPrivateTables.Consistent alpha beta
      (PrefixCounting.flat bound pool first pub fits outside answers) before.2 :=
    (InnerSelector.table_facts alpha beta (PrefixCounting.flat bound pool first pub fits outside answers)
      (compileTyped enough terminal (SourceSigningPrephase.enrich enough contexts components pre).withQueryLog)).2
  have after := SourcePostRouting.after_scan pool first pub fits alpha beta outside answers
    (compileTyped enough terminal (scanClient enough pool first pub fits contexts accept nonces before.1.1))
    (fun released => compileTyped enough terminal (post before.1.1 released)) before.2 valid
    (fun index => SourceScanOrder.candidateLabels enough pool first pub fits alpha outside
      (contexts before.1.1.1.1) before.1.1.1.2 (nonces index)) refinement.2
  simpa only [postStrategy, SourcePostRouting.strategy, SourceSigningPrephase.strategy_run,
    postPhase, scanPhase, before] using after

abbrev View (bound count : Nat) (Before After Payload : Type) :=
  SourceSigningPrephase.Return bound Before × Release count Payload ×
    ((After × QueryLog (splitSpec bound)) × PostRouting.State (Outside32 bound) Middle)

/-- Full raw post observations and actual release are retained. The pre
return includes the original typed log and actual enriched pre-cache. -/
noncomputable def physicalView : View bound count Before After Payload :=
  let before := beforePhase enough pool first pub fits contexts components pre alpha beta outside terminal answers
  let scanned := scanPhase enough pool first pub fits contexts components pre accept nonces alpha beta outside terminal answers
  let after := postPhase enough pool first pub fits contexts components pre accept nonces post alpha beta outside terminal answers
  ((before.1.1, before.2), scanned.1.1, (after.1, PostRouting.state after.2))

/-- Pointwise transfer to the literal signing game is derived from the
single original client, not supplied as a cache/scan correspondence premise.
The game's extra block-query accounting logs remain available separately. -/
theorem actual_eq
    (construction : Construction UpstreamInput Item K P N S componentsCount WordBlock Payload)
    (oracle : UpstreamTable) (key : K) (search : accept = construction.search oracle key)
    (good : (PrefixCounting.observation alpha beta (PrefixCounting.flat bound pool first pub fits outside answers)
      (compileTyped enough terminal (client enough pool first pub fits contexts components pre accept nonces post)) (empty _ _)).2.failed = false)
    (event : View bound count Before After Payload → Prop) :
    SigningGame.actual construction oracle key
      (SourceSigningPrephase.preStrategy enough pool first pub fits alpha beta outside terminal contexts components pre)
      (SourceSigningPrephase.indices enough pool first pub fits outside contexts nonces)
      (postStrategy enough pool first pub fits contexts nonces post alpha beta outside terminal)
      (fun observed => event (observed.1.1, observed.2.1, observed.2.2.1)) answers =
      event (physicalView enough pool first pub fits contexts components pre accept nonces post
        alpha beta outside terminal answers) := by
  let before := beforePhase enough pool first pub fits contexts components pre alpha beta outside terminal answers
  let scanned := scanPhase enough pool first pub fits contexts components pre accept nonces alpha beta outside terminal answers
  have preValue : (SourceSigningPrephase.preStrategy enough pool first pub fits alpha beta outside terminal
      contexts components pre).run oracle answers = (before.1.1, before.2) := by
    rw [SourceSigningPrephase.preStrategy, SourceSigningPrephase.strategy_run, SourceSigningPrephase.program_run]
    exact forget_observation alpha beta (PrefixCounting.flat bound pool first pub fits outside answers)
      (compileTyped enough terminal (SourceSigningPrephase.enrich enough contexts components pre).withQueryLog) (empty _ _)
  have scanValue := (scan_refinement enough pool first pub fits contexts components pre accept nonces post
    alpha beta outside terminal answers construction oracle key search good).1
  have postValue := post_refinement enough pool first pub fits contexts components pre accept nonces post
    alpha beta outside terminal answers construction oracle key search good
  have releasedValue : SigningPostGame.outcome construction oracle key
      (SourceSigningPrephase.indices enough pool first pub fits outside contexts nonces (before.1.1, before.2)) answers =
      scanned.1.1 := scanValue.symm
  simp only [SigningGame.actual, CacheRefresh.observed, RejectedQueries.observe, preValue]
  rw [releasedValue, postValue]
  rfl

end Assembly
end PQSBImprove.Security.SourceExecution
