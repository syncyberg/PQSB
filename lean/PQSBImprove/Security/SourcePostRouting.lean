/- Compile a physical post-strategy from a released-index routing state.
Every original raw call uses at most one canonical block query; cached
rejected words are not replayed or supplied to this compiler. The actual
post return and chronological raw log are preserved.

The generic scan bridge requires the exact scan label sequence. Its source
refinement must derive that sequence from alpha, the outside table, the actual
preread and the released position. This module does not assume those labels
are independent of the canonical table merely because they form a list. -/
import PQSBImprove.Security.PostRouting
import PQSBImprove.Security.SourceSigningPrephase

namespace PQSBImprove.Security.SourcePostRouting
open OracleComp OracleSpec Selection Sighash.CanonicalFields TypedHashChain
open ByteDoubleHash Generator SigningWordFibers
open scoped Classical

variable {bound : Nat} {Result Payload Value : Type} {count : Nat}

variable (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)

noncomputable def route :
    QueryImpl (Outside32 bound →ₒ Middle) (OracleComp (AdaptiveBlocks.spec Fields)) :=
  ⟨fun input => CanonicalBlocks.responseEquiv.symm <$>
    CanonicalBlocks.route bound pool first pub fits outside input⟩

theorem route_eval (answers : AdaptiveBlocks.Answers Fields) (input : Outside32 bound) :
    evalWithAnswerFn (QueryImpl.ofFn answers) (route pool first pub fits outside input) =
      PrefixCounting.flat bound pool first pub fits outside answers input := by
  rw [route, QueryImpl.mk_apply, evalWithAnswerFn_map, CanonicalBlocks.route_answer]
  rfl

theorem route_bound (input : Outside32 bound) :
    IsTotalQueryBound (route pool first pub fits outside input) 1 := by
  cases label : (CanonicalBlocks.labels bound pool first pub fits).symm input <;>
    simp [route, CanonicalBlocks.route, label, IsTotalQueryBound]

noncomputable def program (client : OracleComp (splitSpec bound) Result)
    (routing : PostRouting.State (Outside32 bound) Middle) :
    OracleComp (AdaptiveBlocks.spec Fields) (Result × PostRouting.State (Outside32 bound) Middle) :=
  simulateQ (route pool first pub fits outside) (PostRouting.compile alpha beta client routing)

theorem program_eval (answers : AdaptiveBlocks.Answers Fields)
    (client : OracleComp (splitSpec bound) Result) (routing : PostRouting.State (Outside32 bound) Middle) :
    evalWithAnswerFn (QueryImpl.ofFn answers) (program pool first pub fits alpha beta outside client routing) =
      evalWithAnswerFn (QueryImpl.ofFn (PrefixCounting.flat bound pool first pub fits outside answers))
        (PostRouting.compile alpha beta client routing) := by
  rw [program, evalWithAnswerFn_simulateQ]
  congr 1
  ext input
  exact route_eval pool first pub fits outside answers input

theorem program_run (answers : AdaptiveBlocks.Answers Fields)
    (client : OracleComp (splitSpec bound) Result) (cache : LazyDoubleHash.Cache (Outside32 bound) Middle)
    (valid : DeferredPrivateTables.Consistent alpha beta
      (PrefixCounting.flat bound pool first pub fits outside answers) cache) :
    evalWithAnswerFn (QueryImpl.ofFn answers)
      (program pool first pub fits alpha beta outside client (PostRouting.state cache)) =
      let actual := (simulateQ (DeferredPrivateTables.answer alpha beta
        (PrefixCounting.flat bound pool first pub fits outside answers)) client).run cache
      (actual.1, PostRouting.state actual.2) := by
  rw [program_eval]
  exact PostRouting.run_eq _ _ _ _ _ valid

theorem program_bound (client : OracleComp (splitSpec bound) Result)
    (routing : PostRouting.State (Outside32 bound) Middle) (queries : Nat)
    (bounded : IsTotalQueryBound client queries) :
    IsTotalQueryBound (program pool first pub fits alpha beta outside client routing) queries := by
  apply (PostRouting.query_bound alpha beta client routing queries bounded).simulateQ_of_step
  exact route_bound pool first pub fits outside

/-- This is an ordinary strategy for the existing signing replacement game.
It has no access to a rejected-word array or to the hidden scan cache. -/
noncomputable def strategy (client : OracleComp (splitSpec bound) Result)
    (routing : PostRouting.State (Outside32 bound) Middle) :
    Introspection.Script.Strategy UpstreamInput Item Fields WordBlock
      (Result × PostRouting.State (Outside32 bound) Middle) :=
  SourceSigningPrephase.strategy (program pool first pub fits alpha beta outside client routing)

theorem strategy_bound (client : OracleComp (splitSpec bound) Result)
    (routing : PostRouting.State (Outside32 bound) Middle) (queries : Nat)
    (bounded : IsTotalQueryBound client queries) :
    (strategy pool first pub fits alpha beta outside client routing).Within (fun _ _ => True) queries :=
  SourceSigningPrephase.strategy_bound _ queries
    (program_bound pool first pub fits alpha beta outside client routing queries bounded)

/-- An indexed success includes its successful attempt; exhaustion includes
the entire original schedule. No uniform-nonce assumption is used. -/
def consumed (attempts : Fin count → List (Outside32 bound ⊕ Middle)) :
    SigningPostGame.Outcome count Payload Value → List (Outside32 bound ⊕ Middle)
  | none => (List.ofFn attempts).flatten
  | some (index, _, _) => ((List.ofFn attempts).take (index.val + 1)).flatten

def releasedRouting (initial : PostRouting.State (Outside32 bound) Middle)
    (attempts : Fin count → List (Outside32 bound ⊕ Middle))
    (release : SigningPostGame.Outcome count Payload Value) : PostRouting.State (Outside32 bound) Middle :=
  PostRouting.replay alpha initial (consumed attempts release)

/-- The actual scan label theorem discharges the exact routing-state bridge;
the generic replay uses no cached scan answer values. -/
theorem scan_state (answers : AdaptiveBlocks.Answers Fields)
    (scan : OracleComp (splitSpec bound) (SigningPostGame.Outcome count Payload Value))
    (cache : LazyDoubleHash.Cache (Outside32 bound) Middle)
    (attempts : Fin count → List (Outside32 bound ⊕ Middle))
    (labels :
      let actual := PrefixCounting.observation alpha beta
        (PrefixCounting.flat bound pool first pub fits outside answers) scan cache
      actual.1.2.map Sigma.fst = consumed attempts actual.1.1) :
    let actual := PrefixCounting.observation alpha beta
      (PrefixCounting.flat bound pool first pub fits outside answers) scan cache
    PostRouting.state actual.2 = releasedRouting alpha (PostRouting.state cache) attempts actual.1.1 := by
  have exactState := PostRouting.replay_observation alpha beta
    (PrefixCounting.flat bound pool first pub fits outside answers) scan cache
  dsimp only at labels exactState ⊢
  rw [exactState, labels]
  rfl

/-- Full original post return and raw transcript are reproduced at unchanged
Qpost cost once the source scan supplies its exact attempted-address list.
The proof derives post-cache consistency from the actual scan execution. -/
theorem after_scan (answers : AdaptiveBlocks.Answers Fields)
    (scan : OracleComp (splitSpec bound) (SigningPostGame.Outcome count Payload Value))
    (post : SigningPostGame.Outcome count Payload Value → OracleComp (splitSpec bound) Result)
    (cache : LazyDoubleHash.Cache (Outside32 bound) Middle)
    (valid : DeferredPrivateTables.Consistent alpha beta
      (PrefixCounting.flat bound pool first pub fits outside answers) cache)
    (attempts : Fin count → List (Outside32 bound ⊕ Middle))
    (labels :
      let actual := PrefixCounting.observation alpha beta
        (PrefixCounting.flat bound pool first pub fits outside answers) scan cache
      actual.1.2.map Sigma.fst = consumed attempts actual.1.1) :
    let actual := PrefixCounting.observation alpha beta
      (PrefixCounting.flat bound pool first pub fits outside answers) scan cache
    evalWithAnswerFn (QueryImpl.ofFn answers)
      (program pool first pub fits alpha beta outside (post actual.1.1).withQueryLog
        (releasedRouting alpha (PostRouting.state cache) attempts actual.1.1)) =
      let after := PrefixCounting.observation alpha beta
        (PrefixCounting.flat bound pool first pub fits outside answers) (post actual.1.1) actual.2
      (after.1, PostRouting.state after.2) := by
  dsimp only
  rw [← scan_state pool first pub fits alpha beta outside answers scan cache attempts labels]
  apply program_run
  exact DeferredPrivateTables.run_consistent alpha beta
    (PrefixCounting.flat bound pool first pub fits outside answers) scan.withQueryLog cache valid

end PQSBImprove.Security.SourcePostRouting
