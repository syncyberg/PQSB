/- Recover the raw SHA history directly from the carried typed query log.
The projection uses only logged inputs and replies. It does not inspect a
terminal table, rejected scan reply, or recovered source. The equality is
proved for arbitrary handler caches, including failed executions. -/
import PQSBImprove.Security.SourceExecution
import PQSBImprove.Security.BytePrivateCompletion

namespace PQSBImprove.Security.SourceTypedHistory
open OracleComp OracleSpec Selection TypedHashChain ByteDoubleHash ByteOracleDomains
open LazyDoubleHash

variable {bound : Nat} {Result Next : Type}

def typedRawLog (enough : 32 ≤ bound) (log : QueryLog (SharedBaseQueries.RawSpec bound)) :
    QueryLog (splitSpec bound) := log.flatMap fun entry => match entry.1 with
  | .inl input => [⟨queryEquiv bound enough input, FullChallengeProgram.decodeMiddle entry.2⟩]
  | .inr _ => []

private theorem compile_sha (enough : 520 ≤ bound) (terminal : Input bound → Terminal)
    (input : Input bound) (next : Item → OracleComp (SharedBaseQueries.RawSpec bound) Result) :
    SourceExecution.compileTyped enough terminal
      (liftM ((SharedBaseQueries.RawSpec bound).query (.inl input)) >>= next) =
      (liftM ((splitSpec bound).query (queryEquiv bound (by omega) input)) >>=
        fun value => SourceExecution.compileTyped enough terminal (next (embedMiddle value))) := by
  simp only [SourceExecution.compileTyped, OracleScript.compile, ByteDoubleHash.compile,
    simulateQ_bind, simulateQ_spec_query, OracleScript.route,
    ByteDoubleHash.route, bind_map_left]

private theorem compile_terminal (enough : 520 ≤ bound) (terminal : Input bound → Terminal)
    (input : Fin 1 × Input bound) (next : Item → OracleComp (SharedBaseQueries.RawSpec bound) Result) :
    SourceExecution.compileTyped enough terminal
      (liftM ((SharedBaseQueries.RawSpec bound).query (.inr input)) >>= next) =
      SourceExecution.compileTyped enough terminal (next (embedTerminal (terminal input.2))) := by
  simp only [SourceExecution.compileTyped, OracleScript.compile, ByteDoubleHash.compile,
    simulateQ_bind, simulateQ_spec_query, OracleScript.route,
    pure_bind]

private theorem observation_map (alpha : Outside32 bound → Middle) (beta : Middle → Middle)
    (flat : Outside32 bound → Middle) (client : OracleComp (splitSpec bound) Result)
    (mapResult : Result → Next) (cache : Cache (Outside32 bound) Middle) :
    PrefixCounting.observation alpha beta flat (mapResult <$> client) cache =
      let result := PrefixCounting.observation alpha beta flat client cache
      ((mapResult result.1.1, result.1.2), result.2) := by
  simp only [PrefixCounting.observation, FlatQueryLog.logged_map, simulateQ_map, StateT.run_map]
  rfl

/-- The returned typed log determines the actual ordered raw log, with no
cache-goodness or table-consistency premise. -/
theorem observed (enough : 520 ≤ bound) (terminal : Input bound → Terminal)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (client : OracleComp (SharedBaseQueries.RawSpec bound) Result)
    (cache : Cache (Outside32 bound) Middle) :
    let result := PrefixCounting.observation alpha beta flat
      (SourceExecution.compileTyped enough terminal client.withQueryLog) cache
    result.1.2 = typedRawLog (by omega) result.1.1.2 := by
  induction client using OracleComp.inductionOn generalizing cache with
  | pure value => rfl
  | query_bind query next ih =>
    rw [BytePrivateCompletion.logged_query]
    cases query with
    | inl input =>
      rw [compile_sha]
      simp only [SourceExecution.compileTyped, OracleScript.compile, ByteDoubleHash.compile, simulateQ_map]
      change (PrefixCounting.observation alpha beta flat
        (liftM ((splitSpec bound).query (queryEquiv bound (by omega) input)) >>= fun value =>
          (fun result => (result.1, (⟨Sum.inl input, embedMiddle value⟩ : Sigma (SharedBaseQueries.RawSpec bound)) :: result.2)) <$>
            SourceExecution.compileTyped enough terminal (next (embedMiddle value)).withQueryLog) cache).1.2 = _
      simp only [PrefixCounting.observation_query]
      simp only [observation_map, typedRawLog, List.flatMap_cons,
        FullChallengeProgram.decodeMiddle_embed, List.singleton_append]
      exact congrArg (List.cons _) (ih _ _)
    | inr input =>
      rw [compile_terminal]
      simp only [SourceExecution.compileTyped, OracleScript.compile, ByteDoubleHash.compile, simulateQ_map]
      change (PrefixCounting.observation alpha beta flat
        ((fun result => (result.1, (⟨Sum.inr input, embedTerminal (terminal input.2)⟩ : Sigma (SharedBaseQueries.RawSpec bound)) :: result.2)) <$>
          SourceExecution.compileTyped enough terminal (next (embedTerminal (terminal input.2))).withQueryLog) cache).1.2 = _
      simp only [observation_map, typedRawLog, List.flatMap_cons, List.nil_append]
      exact ih _ _

/-- In particular, the original enriched prephase exposes its own exact
raw SHA history through the typed log already carried in the source view. -/
theorem before_phase {Before : Type} (enough : 520 ≤ bound)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : Sighash.CanonicalFields.blockBound pool first pub ≤ bound)
    (contexts : Before → Sighash.Context)
    (components : ∀ before, FullChallengeProgram.ComponentFits bound (contexts before))
    (pre : OracleComp (SharedBaseQueries.RawSpec bound) Before)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
    (terminal : Input bound → Terminal) (answers : AdaptiveBlocks.Answers Sighash.CanonicalFields.Fields) :
    let result := SourceExecution.beforePhase enough pool first pub fits contexts components pre
      alpha beta outside terminal answers
    result.1.2 = typedRawLog (by omega) result.1.1.2 :=
  observed enough terminal alpha beta (PrefixCounting.flat bound pool first pub fits outside answers)
    (SourceSigningPrephase.enrich enough contexts components pre) (empty _ _)

end PQSBImprove.Security.SourceTypedHistory
