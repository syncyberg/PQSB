/- Discarded physical prefixes for the reverse base-game comparison.
Away from the lazy assignment failure, the independent private/flat model
has exactly the raw model's law. Dropping the good condition therefore gives
a one-sided bound with no query-budget or birthday term. In the static raw
table model, an arbitrary answer-dependent prefix whose result is discarded
can then be erased exactly. Only the erased public adversary needs a query
budget. An explicit source dummy visits a supplied offered prefix; it never
branches on actual signing success or exposes rejected challenge values. -/
import PQSBImprove.Security.RawTableReduction
import PQSBImprove.Security.SourceScanOrder

namespace PQSBImprove.Security.DummyPrefix
open OracleComp OracleSpec TypedHashChain ByteDoubleHash LazyDoubleHash
open Selection Segwit Sighash CanonicalFields
open scoped ENNReal

variable {bound : Nat} {Before Hidden Result : Type}

/-- The reverse useful-branch inequality needs no bound on the client's
number of queries. Full observations remain available to the event. -/
theorem independent_good_le_raw (enough : 32 ≤ bound) (client : OracleComp (byteSpec bound) Result)
    (event : RawTableReduction.Observation bound Result → Prop) :
    Pr{let result ← RawTableReduction.independent enough client}[
      event result.1 ∧ result.2.failed = false] ≤
      Pr{let table ← $ᵗ (Input bound → Middle)}[event (PrivateQueryBound.observe table client)] := by
  let : MeasurableSpace (RawTableReduction.Observation bound Result) := ⊤
  have equality := good_event_eq (compile bound enough client.withQueryLog) (fun result => event result.1)
  have comparison : Pr{let result ← ((simulateQ ideal (compile bound enough client.withQueryLog)).run (empty (Outside32 bound) Middle))}[event result.1 ∧ result.2.failed = false] ≤
      Pr{let result ← ((simulateQ real (compile bound enough client.withQueryLog)).run (empty (Outside32 bound) Middle))}[event result.1] := by
    rw [← equality]
    exact prEvent_and_le_left _ _ _
  rw [(RawTableReduction.independent_law enough client).prEvent_eq] at comparison
  refine comparison.trans_eq ?_
  have observed := (EvalDistEq.of_evalDist_eq
    (evalDist_simulateQ_randomOracle_run'_empty_eq_uniformTable client.withQueryLog)).prEvent_eq event
  simp only [prEvent_norm, evalWithAnswerFn_withQueryLog] at observed
  change Pr{let result ← (simulateQ randomOracle client.withQueryLog).run' ∅}[event result] =
    Pr{let table ← $ᵗ (Input bound → Middle)}[event (PrivateQueryBound.observe table client)] at observed
  rw [← observed, ← random_return_eq bound enough client.withQueryLog]
  have realLaw := real_return_eq (compile bound enough client.withQueryLog) (empty (Outside32 bound) Middle)
  rw [raw_empty] at realLaw
  rw [← realLaw, StateT.run'_eq, prEvent_map]

section Generic
variable {Domain Value : Type}

def insert (pre : OracleComp (Domain →ₒ Value) Before)
    (dummy : Before → OracleComp (Domain →ₒ Value) Hidden)
    (post : Before → OracleComp (Domain →ₒ Value) Result) : OracleComp (Domain →ₒ Value) Result := do
  let before ← pre
  let _ ← dummy before
  post before

/-- The dummy may adapt every internal query to its previous replies.
Only its final result is discarded; the surrounding program is retained. -/
theorem insert_eval (pre : OracleComp (Domain →ₒ Value) Before)
    (dummy : Before → OracleComp (Domain →ₒ Value) Hidden)
    (post : Before → OracleComp (Domain →ₒ Value) Result) (table : Domain → Value) :
    evalWithAnswerFn (QueryImpl.ofFn table) (insert pre dummy post) =
      evalWithAnswerFn (QueryImpl.ofFn table) (pre >>= post) := by
  simp only [insert, evalWithAnswerFn_bind]

/-- Execute an explicit finite list without inspecting candidate success.
The list can be a prefix selected by a public independent offered index. -/
def visit {Label Reply : Type} (candidate : Label → OracleComp (Domain →ₒ Value) Reply) :
    List Label → OracleComp (Domain →ₒ Value) Unit
  | [] => pure ()
  | label :: rest => candidate label >>= fun _ => visit candidate rest

theorem visit_eval {Label Reply : Type} (candidate : Label → OracleComp (Domain →ₒ Value) Reply)
    (labels : List Label) (table : Domain → Value) :
    evalWithAnswerFn (QueryImpl.ofFn table) (visit candidate labels) = () := Subsingleton.elim _ _

/-- Repeated labels and all internal candidate queries retain their exact
order in the proof-only prefix. This is not the erased client's raw log. -/
theorem visit_log {Label Reply : Type} (candidate : Label → OracleComp (Domain →ₒ Value) Reply)
    (labels : List Label) (table : Domain → Value) :
    tableQueryLog (visit candidate labels) table = labels.flatMap (fun label => tableQueryLog (candidate label) table) := by
  induction labels with
  | nil => rfl
  | cons label rest ih => simp only [visit, tableQueryLog_bind, List.flatMap_cons, ih]

end Generic

/-- The comparison retains the entire explicit return. To retain selected
pre/post logs or a signing transcript, put them in Result; the dummy's own
raw log is deliberately not part of the erased event. -/
theorem discarded_prefix_bound (enough : 32 ≤ bound) (pre : OracleComp (byteSpec bound) Before)
    (dummy : Before → OracleComp (byteSpec bound) Hidden)
    (post : Before → OracleComp (byteSpec bound) Result) (event : Result → Prop) :
    Pr{let result ← RawTableReduction.independent enough (insert pre dummy post)}[
      event result.1.1 ∧ result.2.failed = false] ≤
      Pr{let table ← $ᵗ (Input bound → Middle)}[
        event (evalWithAnswerFn (QueryImpl.ofFn table) (pre >>= post))] := by
  have result := independent_good_le_raw enough (insert pre dummy post) (fun result => event result.1)
  simpa only [PrivateQueryBound.observe, insert_eval] using result

/-- The physical source prefix uses actual shared-byte programs and an
explicit offered position, without any private table or rejected word. -/
def source (enough : 520 ≤ bound) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound) (context : Context) (values : Middle × Middle)
    (nonces : List SourceByteBounds.Nonce) : OracleComp (SharedBaseQueries.RawSpec bound) Unit :=
  visit (SourceScan.afterPreread enough pool first pub fits context values) nonces

theorem source_log (enough : 520 ≤ bound) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound) (context : Context) (values : Middle × Middle)
    (nonces : List SourceByteBounds.Nonce) (oracle : ByteOracleDomains.FullInput bound → Item) :
    tableQueryLog (source enough pool first pub fits context values nonces) oracle =
      nonces.flatMap (fun nonce => tableQueryLog (SourceScan.afterPreread enough pool first pub fits context values nonce) oracle) :=
  visit_log _ nonces oracle

theorem source_rawLog (enough : 520 ≤ bound) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound) (context : Context) (values : Middle × Middle)
    (nonces : List SourceByteBounds.Nonce) (tables : ByteOracleDomains.FullTables bound) :
    SourceScanTrace.rawLog tables (source enough pool first pub fits context values nonces) =
      nonces.flatMap (fun nonce => SourceScanTrace.rawLog tables
        (SourceScan.afterPreread enough pool first pub fits context values nonce)) := by
  induction nonces with
  | nil => rfl
  | cons nonce rest ih =>
    simpa only [source, visit, SourceScanTrace.rawLog_bind, List.flatMap_cons] using
      congrArg (SourceScanTrace.rawLog tables (SourceScan.afterPreread enough pool first pub fits context values nonce) ++ ·) ih

/-- The source dummy has exactly the label-only prefix consumed by the
routing reconstruction, justified from its actual good ambient execution. -/
theorem source_labels {Ambient RunResult : Type} (enough : 520 ≤ bound)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound) (context : Context) (values : Middle × Middle)
    (nonces : List SourceByteBounds.Nonce) (tables : ByteOracleDomains.FullTables bound)
    (ambient : OracleComp (SharedBaseQueries.RawSpec bound) Ambient)
    (included : SourceScanTrace.rawLog tables (source enough pool first pub fits context values nonces) ⊆
      SourceScanTrace.rawLog tables ambient)
    (run : AllModeSelector.Run bound RunResult)
    (sameLog : run.result.1.2 = CausalByteHistory.relabel (by omega : 32 ≤ bound) (SourceScanTrace.rawLog tables ambient))
    (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
    (answers : AdaptiveBlocks.Answers Fields)
    (factored : run.flat = PrefixCounting.flat bound pool first pub fits outside answers) :
    SourceScanOrder.labels enough tables (source enough pool first pub fits context values nonces) =
      nonces.flatMap (SourceScanOrder.candidateLabels enough pool first pub fits run.alpha outside context values) := by
  have each (nonce : SourceByteBounds.Nonce) (present : nonce ∈ nonces) :
      SourceScanOrder.labels enough tables (SourceScan.afterPreread enough pool first pub fits context values nonce) =
        SourceScanOrder.candidateLabels enough pool first pub fits run.alpha outside context values nonce := by
    apply SourceScanOrder.afterPreread_labels enough tables pool first pub fits context values nonce ambient _
      run sameLog outside answers factored
    intro entry member
    apply included
    rw [source_rawLog]
    exact List.mem_flatMap.mpr ⟨nonce, present, member⟩
  have concatenate : SourceScanOrder.labels enough tables (source enough pool first pub fits context values nonces) =
      nonces.flatMap (fun nonce => SourceScanOrder.labels enough tables
        (SourceScan.afterPreread enough pool first pub fits context values nonce)) := by
    simp only [SourceScanOrder.labels, source_rawLog, CausalByteHistory.relabel,
      CausalByteHistory.rename, List.map_flatMap]
  rw [concatenate]
  exact List.flatMap_congr each

end PQSBImprove.Security.DummyPrefix
