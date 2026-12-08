/- Absorb the actual generated SHA root loader into the source prephase.
The adaptive public client receives only the public pool. Setup receipts
remain in the internal source log/cache but are removed from the log passed
to the public post client. The exact 113-call budget is retained. -/
import PQSBImprove.Security.GeneratedRawReduction
import PQSBImprove.Security.GeneratedFreshExecution

namespace PQSBImprove.Security.GeneratedSourcePrephase
open OracleComp OracleSpec TypedHashChain ByteDoubleHash ByteOracleDomains
open Selection Segwit Sighash Generator LazyDoubleHash

variable {bound : Nat} {Before : Type}

def load : List (Input bound) → OracleComp (SharedBaseQueries.RawSpec bound) (List Middle)
  | [] => pure []
  | input :: rest => do
      let value ← (SharedBaseQueries.RawSpec bound).query (.inl input)
      let values ← load rest
      pure (FullChallengeProgram.decodeMiddle value :: values)

/-- Fixing RIPEMD leaves precisely the original raw SHA loader. -/
theorem compile_load (terminal : Input bound → Terminal) (inputs : List (Input bound)) :
    OracleScript.compile terminal (load inputs) = GeneratedPool.rawScan inputs := by
  induction inputs with
  | nil => rfl
  | cons input rest ih =>
    simp only [load, OracleScript.compile, simulateQ_bind, simulateQ_spec_query, OracleScript.route,
      simulateQ_pure, bind_map_left, FullChallengeProgram.decodeMiddle_embed]
    change (do let value ← (byteSpec bound).query input
               let values ← OracleScript.compile terminal (load rest)
               pure (value :: values) : OracleComp (byteSpec bound) (List Middle)) = _
    rw [ih]
    rfl

theorem load_bound (inputs : List (Input bound)) : IsTotalQueryBound (load inputs) inputs.length := by
  induction inputs with
  | nil => trivial
  | cons input rest ih =>
    rw [load, isTotalQueryBound_query_bind_iff]
    refine ⟨by simp, ?_⟩
    intro value
    simp only [List.length_cons, Nat.add_sub_cancel, bind_pure_comp]
    exact (isQueryBound_map_iff _ _ _ _ _).mpr ih

theorem load_eval (inputs : List (Input bound)) (tables : FullTables bound) :
    evalWithAnswerFn (QueryImpl.ofFn (liftFull tables)) (load inputs) = inputs.map tables.1 := by
  rw [← OracleScript.compile_eval, compile_load]
  exact GeneratedRawReduction.scan_eval inputs tables.1

theorem load_log_length (inputs : List (Input bound)) (oracle : FullInput bound → Item) :
    (tableQueryLog (load inputs) oracle).length = inputs.length := by
  induction inputs with
  | nil => rfl
  | cons input rest ih =>
    simp only [tableQueryLog] at ih ⊢
    simp only [load, runLog_bind, runLog_query, runLog_pure, List.append_nil,
      List.length_append, List.length_cons, List.length_nil, ih, Nat.add_comm]

/-- The public continuation receives only the pool derived from actual replies. -/
def pre (inputs : List (Input bound)) (commit : List Middle → Bytecode.CommitmentPool)
    (publicClient : Bytecode.CommitmentPool → OracleComp (SharedBaseQueries.RawSpec bound) Before) :
    OracleComp (SharedBaseQueries.RawSpec bound) Before := load inputs >>= fun roots => publicClient (commit roots)

theorem pre_bound (inputs : List (Input bound)) (commit : List Middle → Bytecode.CommitmentPool)
    (publicClient : Bytecode.CommitmentPool → OracleComp (SharedBaseQueries.RawSpec bound) Before)
    (queries : Nat) (bounded : ∀ pool, IsTotalQueryBound (publicClient pool) queries) :
    IsTotalQueryBound (pre inputs commit publicClient) (inputs.length + queries) :=
  isTotalQueryBound_bind (load_bound inputs) (fun roots => bounded (commit roots))

def publicPrior (setupQueries : Nat) (prior : SourceExecution.Prior bound Before) :
    SourceExecution.Prior bound Before := (prior.1, prior.2.drop setupQueries)

/-- Exactly the private setup prefix is removed, including repeated calls. -/
theorem publicPrior_append (inputs : List (Input bound)) (oracle : FullInput bound → Item)
    (value : Before × (Middle × Middle)) (publicLog : QueryLog (SharedBaseQueries.RawSpec bound)) :
    publicPrior inputs.length (value, tableQueryLog (load inputs) oracle ++ publicLog) = (value, publicLog) := by
  unfold publicPrior
  rw [← load_log_length inputs oracle, List.drop_left]

/-- The loader executes once before the public client and its component preread. -/
theorem enriched_eval (enough : 520 ≤ bound) (inputs : List (Input bound))
    (commit : List Middle → Bytecode.CommitmentPool)
    (publicClient : Bytecode.CommitmentPool → OracleComp (SharedBaseQueries.RawSpec bound) Before)
    (contexts : Before → Context) (components : ∀ before, FullChallengeProgram.ComponentFits bound (contexts before))
    (oracle : FullInput bound → Item) :
    let roots := evalWithAnswerFn (QueryImpl.ofFn oracle) (load inputs)
    let visible := evalWithAnswerFn (QueryImpl.ofFn oracle)
      (SourceSigningPrephase.enrich enough contexts components (publicClient (commit roots))).withQueryLog
    evalWithAnswerFn (QueryImpl.ofFn oracle)
      (SourceSigningPrephase.enrich enough contexts components (pre inputs commit publicClient)).withQueryLog =
      (visible.1, tableQueryLog (load inputs) oracle ++ visible.2) := by
  simp only [pre, SourceSigningPrephase.enrich, bind_assoc, evalWithAnswerFn_withQueryLog,
    evalWithAnswerFn_bind, evalWithAnswerFn_pure, tableQueryLog, runLog_bind, runLog_pure,
    List.append_nil]

theorem publicPrior_eval (enough : 520 ≤ bound) (inputs : List (Input bound))
    (commit : List Middle → Bytecode.CommitmentPool)
    (publicClient : Bytecode.CommitmentPool → OracleComp (SharedBaseQueries.RawSpec bound) Before)
    (contexts : Before → Context) (components : ∀ before, FullChallengeProgram.ComponentFits bound (contexts before))
    (oracle : FullInput bound → Item) :
    publicPrior inputs.length (evalWithAnswerFn (QueryImpl.ofFn oracle)
      (SourceSigningPrephase.enrich enough contexts components (pre inputs commit publicClient)).withQueryLog) =
      evalWithAnswerFn (QueryImpl.ofFn oracle)
        (SourceSigningPrephase.enrich enough contexts components
          (publicClient (commit (evalWithAnswerFn (QueryImpl.ofFn oracle) (load inputs))))).withQueryLog := by
  rw [enriched_eval]
  exact publicPrior_append inputs oracle _ _

/-- The absorbed loader returns the queried alpha values and the exact
generated setup cache, including its failure bit. -/
theorem loader_observation (enough : 520 ≤ bound) (inputs : List (Outside32 bound))
    (terminal : Input bound → Terminal) (alpha : Outside32 bound → Middle)
    (beta : Middle → Middle) (flat : Outside32 bound → Middle) :
    let actual := PrefixCounting.observation alpha beta flat
      (SourceExecution.compileTyped enough terminal (load (inputs.map Subtype.val))) (empty _ _)
    (actual.1.1, actual.2) = GeneratedPool.run alpha beta flat inputs (empty _ _) := by
  dsimp only
  rw [SourceExecution.compileTyped, compile_load, GeneratedPool.compile_rawScan]
  exact (SourceExecution.forget_observation alpha beta flat (GeneratedPool.scan inputs) (empty _ _)).symm

theorem loader_values (enough : 520 ≤ bound) (inputs : List (Outside32 bound))
    (terminal : Input bound → Terminal) (alpha : Outside32 bound → Middle)
    (beta : Middle → Middle) (flat : Outside32 bound → Middle) :
    (PrefixCounting.observation alpha beta flat
      (SourceExecution.compileTyped enough terminal (load (inputs.map Subtype.val))) (empty _ _)).1.1 = inputs.map alpha := by
  exact (congrArg Prod.fst (loader_observation enough inputs terminal alpha beta flat)).trans
    (GeneratedPool.values alpha beta flat inputs _ (DeferredPrivateTables.consistent_empty _ _ _))

def rootInputs (enough : 60 ≤ bound) (cells : Equiv.Perm KeyMaterial.Cell)
    (offsets : KeyMaterial.Cell → KeyMaterial.Offset) : List (Input bound) :=
  List.ofFn fun index => (GeneratedPool.root enough cells offsets index).val

theorem rootInputs_length (enough : 60 ≤ bound) (cells : Equiv.Perm KeyMaterial.Cell)
    (offsets : KeyMaterial.Cell → KeyMaterial.Offset) : (rootInputs enough cells offsets).length = 113 :=
  List.length_ofFn

/-- Actual root replies determine the public pool before calling the
public pre-client. No supplied ideal setup pool replaces those replies. -/
def generated (enough : 60 ≤ bound) (cells : Equiv.Perm KeyMaterial.Cell)
    (offsets : KeyMaterial.Cell → KeyMaterial.Offset) (terminal : Input bound → Terminal)
    (publicClient : Bytecode.CommitmentPool → OracleComp (SharedBaseQueries.RawSpec bound) Before) :
    OracleComp (SharedBaseQueries.RawSpec bound) Before :=
  pre (rootInputs enough cells offsets) (GeneratedSetup.publicPool (GeneratedRecovered.terminalBytes terminal)) publicClient

theorem generated_bound (enough : 60 ≤ bound) (cells : Equiv.Perm KeyMaterial.Cell)
    (offsets : KeyMaterial.Cell → KeyMaterial.Offset) (terminal : Input bound → Terminal)
    (publicClient : Bytecode.CommitmentPool → OracleComp (SharedBaseQueries.RawSpec bound) Before)
    (queries : Nat) (bounded : ∀ pool, IsTotalQueryBound (publicClient pool) queries) :
    IsTotalQueryBound (generated enough cells offsets terminal publicClient) (113 + queries) := by
  simpa only [generated, rootInputs_length] using pre_bound (rootInputs enough cells offsets)
    (GeneratedSetup.publicPool (GeneratedRecovered.terminalBytes terminal)) publicClient queries bounded

theorem generated_compile (enough : 60 ≤ bound) (cells : Equiv.Perm KeyMaterial.Cell)
    (offsets : KeyMaterial.Cell → KeyMaterial.Offset) (terminal : Input bound → Terminal)
    (publicClient : Bytecode.CommitmentPool → OracleComp (SharedBaseQueries.RawSpec bound) Before) :
    OracleScript.compile terminal (generated enough cells offsets terminal publicClient) =
      GeneratedRecovered.client enough cells offsets (fun roots => OracleScript.compile terminal
        (publicClient (GeneratedSetup.publicPool (GeneratedRecovered.terminalBytes terminal) roots))) := by
  simp only [generated, pre, OracleScript.compile, simulateQ_bind]
  rw [show simulateQ (OracleScript.route terminal) (load (rootInputs enough cells offsets)) =
      GeneratedPool.rawScan (rootInputs enough cells offsets) from compile_load terminal _]
  rfl

/-- A dynamic continuation is specialized only to the values returned by
the actual loader. The complete log and cache, including failure, agree. -/
theorem continuation_observation {Result : Type} (enough : 520 ≤ bound)
    (inputs : List (Outside32 bound)) (terminal : Input bound → Terminal)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (continuation : List Middle → OracleComp (SharedBaseQueries.RawSpec bound) Result) :
    PrefixCounting.observation alpha beta flat (SourceExecution.compileTyped enough terminal
      (load (inputs.map Subtype.val) >>= continuation)) (empty _ _) =
      PrefixCounting.observation alpha beta flat (SourceExecution.compileTyped enough terminal
        (load (inputs.map Subtype.val) >>= fun _ => continuation (inputs.map alpha))) (empty _ _) := by
  simp only [SourceExecution.compileTyped_bind, SourceExecution.observation_bind]
  rw [loader_values enough inputs terminal alpha beta flat]

/-- The public pool in the independent execution is obtained from the
same queried setup values, before any canonical table is specialized. -/
theorem generated_observation (enough : 520 ≤ bound) (cells : Equiv.Perm KeyMaterial.Cell)
    (offsets : KeyMaterial.Cell → KeyMaterial.Offset) (terminal : Input bound → Terminal)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (publicClient : Bytecode.CommitmentPool → OracleComp (SharedBaseQueries.RawSpec bound) Before) :
    PrefixCounting.observation alpha beta flat
      (SourceExecution.compileTyped enough terminal (generated (by omega) cells offsets terminal publicClient)) (empty _ _) =
      PrefixCounting.observation alpha beta flat (SourceExecution.compileTyped enough terminal
        (load (rootInputs (by omega) cells offsets) >>= fun _ => publicClient
          (GeneratedPool.pool (by omega) cells offsets alpha (GeneratedRecovered.terminalBytes terminal)))) (empty _ _) := by
  have inputsEq : rootInputs (by omega : 60 ≤ bound) cells offsets =
      (List.ofFn (GeneratedPool.root (by omega : 60 ≤ bound) cells offsets)).map Subtype.val := by
    rw [List.map_ofFn]
    rfl
  unfold generated pre
  rw [inputsEq, continuation_observation enough _ terminal alpha beta flat]
  simp only [List.map_ofFn]
  have commitEq : GeneratedSetup.publicPool (GeneratedRecovered.terminalBytes terminal)
      (List.ofFn (alpha ∘ GeneratedPool.root (by omega : 60 ≤ bound) cells offsets)) =
      GeneratedPool.pool (by omega) cells offsets alpha (GeneratedRecovered.terminalBytes terminal) := by
    rw [GeneratedSetup.publicPool_ofFn]
    rfl
  rw [commitEq]

theorem generated_enrich_bound (enough : 520 ≤ bound) (cells : Equiv.Perm KeyMaterial.Cell)
    (offsets : KeyMaterial.Cell → KeyMaterial.Offset) (terminal : Input bound → Terminal)
    (publicClient : Bytecode.CommitmentPool → OracleComp (SharedBaseQueries.RawSpec bound) Before)
    (contexts : Before → Context) (components : ∀ before, FullChallengeProgram.ComponentFits bound (contexts before))
    (queries : Nat) (bounded : ∀ pool, IsTotalQueryBound (publicClient pool) queries) :
    IsTotalQueryBound
      (SourceSigningPrephase.enrich enough contexts components (generated (by omega) cells offsets terminal publicClient))
      (113 + queries + 4) :=
  SourceSigningPrephase.enrich_bound enough contexts components _ (113 + queries)
    (generated_bound (by omega) cells offsets terminal publicClient queries bounded)

/-- Absorbing setup into the source prephase preserves the full execution
and query log. The public continuation sees precisely its own enriched
prior, while the internal comparison retains the setup receipts and cache. -/
theorem client_observations {After Payload : Type} {count : Nat}
    (enough : 520 ≤ bound) (inputs : List (Input bound))
    (commit : List Middle → Bytecode.CommitmentPool)
    (publicClient : Bytecode.CommitmentPool → OracleComp (SharedBaseQueries.RawSpec bound) Before)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : CanonicalFields.blockBound pool first pub ≤ bound)
    (contexts : Before → Context) (components : ∀ before, FullChallengeProgram.ComponentFits bound (contexts before))
    (accept : SigningWordFibers.WordBlock → Option Payload) (nonces : Fin count → SourceByteBounds.Nonce)
    (post : SourceExecution.Prior bound Before → SourceExecution.Release count Payload →
      OracleComp (SharedBaseQueries.RawSpec bound) After) (oracle : FullInput bound → Item) :
    evalWithAnswerFn (QueryImpl.ofFn oracle)
      ((fun result => (publicPrior inputs.length result.1, result.2)) <$>
        SourceExecution.client enough pool first pub fits contexts components (pre inputs commit publicClient)
          accept nonces (fun before release => post (publicPrior inputs.length before) release)).withQueryLog =
      evalWithAnswerFn (QueryImpl.ofFn oracle)
        (load inputs >>= fun roots => SourceExecution.client enough pool first pub fits contexts components
          (publicClient (commit roots)) accept nonces post).withQueryLog := by
  have priorEq := enriched_eval enough inputs commit publicClient contexts components oracle
  dsimp only at priorEq
  have logEq := congrArg Prod.snd priorEq
  have valueEq := congrArg Prod.fst priorEq
  simp only [evalWithAnswerFn_withQueryLog] at logEq valueEq
  simp only [evalWithAnswerFn_withQueryLog, evalWithAnswerFn_map, runLog_map,
    SourceExecution.client, evalWithAnswerFn_bind, evalWithAnswerFn_pure, runLog_bind,
    runLog_pure, runLog_withQueryLog, List.append_nil]
  rw [valueEq, logEq]
  simp only [publicPrior_append, SourceExecution.scanClient]
  simp only [List.append_assoc, tableQueryLog]

end PQSBImprove.Security.GeneratedSourcePrephase
