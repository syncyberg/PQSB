/- Make every actual canonical outer request visible to block counting
while preserving the thin post router's complete execution. A discarded
whole-block probe costs at most one call on an outer request; an owned inner
request already costs at most one. The initial routing state can come from
the hidden signing scan, without replaying any rejected challenge values. -/
import PQSBImprove.Security.RoutingPrefix
import PQSBImprove.Security.SourcePostRouting

namespace PQSBImprove.Security.RoutingProbes
open OracleComp OracleSpec Selection Sighash.CanonicalFields TypedHashChain ByteDoubleHash
open Curve.DigestSampling PostRouting

variable (bound : Nat) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Word)

noncomputable def route : QueryImpl (splitSpec bound)
    (StateT (State (Outside32 bound) Middle) (OracleComp (AdaptiveBlocks.spec Fields))) :=
  ⟨fun query routing => match query with
    | .inl outer =>
      match (CanonicalBlocks.labels bound pool first pub fits).symm outer with
      | .inl coordinate => do
        let _ ← (AdaptiveBlocks.spec Fields).query coordinate.1
        pure (alpha outer, advance alpha routing query)
      | .inr _ => pure (alpha outer, advance alpha routing query)
    | .inr middle => match routing.owner middle with
      | none => pure (beta middle, routing)
      | some outer => do
        let word ← CanonicalBlocks.route bound pool first pub fits outside outer
        pure (CanonicalBlocks.responseEquiv.symm word, routing)⟩

noncomputable def program {Result : Type} (client : OracleComp (splitSpec bound) Result)
    (routing : State (Outside32 bound) Middle) :
    OracleComp (AdaptiveBlocks.spec Fields) (Result × State (Outside32 bound) Middle) :=
  (simulateQ (route bound pool first pub fits alpha beta outside) client).run routing

theorem route_eval (answers : AdaptiveBlocks.Answers Fields) (query : (splitSpec bound).Domain)
    (routing : State (Outside32 bound) Middle) :
    evalWithAnswerFn (QueryImpl.ofFn answers)
      ((route bound pool first pub fits alpha beta outside query).run routing) =
      (response alpha beta (PrefixCounting.flat bound pool first pub fits outside answers) routing query,
        advance alpha routing query) := by
  cases query with
  | inl outer =>
    cases label : (CanonicalBlocks.labels bound pool first pub fits).symm outer <;>
      simp [route, StateT.run, label, response]
  | inr middle =>
    cases owned : routing.owner middle with
    | none => simp [route, StateT.run, owned, response, advance]
    | some outer =>
      simp only [route, StateT.run, owned, evalWithAnswerFn_bind,
        CanonicalBlocks.route_answer, evalWithAnswerFn_pure, response, advance]
      rfl

theorem program_query {Result : Type} (query : (splitSpec bound).Domain)
    (next : Middle → OracleComp (splitSpec bound) Result) (routing : State (Outside32 bound) Middle) :
    program bound pool first pub fits alpha beta outside (liftM ((splitSpec bound).query query) >>= next) routing =
      ((route bound pool first pub fits alpha beta outside query).run routing >>= fun replied =>
        program bound pool first pub fits alpha beta outside (next replied.1) replied.2) := by
  simp only [program, simulateQ_bind, simulateQ_spec_query, StateT.run_bind]

/-- Exact original results, including an internally logged raw transcript,
survive the discarded probes for any initial routing state. -/
theorem program_eval {Result : Type} (answers : AdaptiveBlocks.Answers Fields)
    (client : OracleComp (splitSpec bound) Result) (routing : State (Outside32 bound) Middle) :
    evalWithAnswerFn (QueryImpl.ofFn answers) (program bound pool first pub fits alpha beta outside client routing) =
      evalWithAnswerFn (QueryImpl.ofFn (PrefixCounting.flat bound pool first pub fits outside answers))
        (PostRouting.compile alpha beta client routing) := by
  induction client using OracleComp.inductionOn generalizing routing with
  | pure result => rfl
  | query_bind query next ih =>
    rw [program_query, compile_query, evalWithAnswerFn_bind, evalWithAnswerFn_bind,
      route_eval, PostRouting.route_eval]
    exact ih _ _

theorem source_program_eval {Result : Type} (answers : AdaptiveBlocks.Answers Fields)
    (client : OracleComp (splitSpec bound) Result) (routing : State (Outside32 bound) Middle) :
    evalWithAnswerFn (QueryImpl.ofFn answers) (program bound pool first pub fits alpha beta outside client routing) =
      evalWithAnswerFn (QueryImpl.ofFn answers)
        (SourcePostRouting.program pool first pub fits alpha beta outside client routing) := by
  rw [program_eval, SourcePostRouting.program_eval]

theorem route_bound (query : (splitSpec bound).Domain) (routing : State (Outside32 bound) Middle) :
    IsTotalQueryBound ((route bound pool first pub fits alpha beta outside query).run routing) 1 := by
  cases query with
  | inl outer =>
    cases label : (CanonicalBlocks.labels bound pool first pub fits).symm outer <;>
      simp [route, StateT.run, label, IsTotalQueryBound]
  | inr middle =>
    cases owned : routing.owner middle with
    | none => simp [route, StateT.run, owned, IsTotalQueryBound]
    | some outer =>
      cases label : (CanonicalBlocks.labels bound pool first pub fits).symm outer <;>
        simp [route, StateT.run, owned, CanonicalBlocks.route, label, IsTotalQueryBound]

theorem query_bound {Result : Type} (client : OracleComp (splitSpec bound) Result)
    (routing : State (Outside32 bound) Middle) (queries : Nat) (bounded : IsTotalQueryBound client queries) :
    IsTotalQueryBound (program bound pool first pub fits alpha beta outside client routing) queries := by
  apply bounded.simulateQ_run_of_step
  exact route_bound bound pool first pub fits alpha beta outside

theorem route_canonical_log (answers : AdaptiveBlocks.Answers Fields)
    (routing : State (Outside32 bound) Middle) (fields : Fields) (gate : Fin 9) :
    tableQueryLog ((route bound pool first pub fits alpha beta outside
      (.inl (CanonicalBlocks.input bound pool first pub fits (fields, gate)))).run routing) answers =
      [⟨fields, answers fields⟩] := by
  have label := (CanonicalBlocks.labels bound pool first pub fits).symm_apply_apply (.inl (fields, gate))
  change (CanonicalBlocks.labels bound pool first pub fits).symm
    (CanonicalBlocks.input bound pool first pub fits (fields, gate)) = .inl (fields, gate) at label
  simp only [route, StateT.run, label, tableQueryLog_query_bind, tableQueryLog_pure]

/-- Even a target already owned by the hidden scan is probed when its
actual canonical outer request occurs in the later raw execution. -/
theorem canonical_queried {Result : Type} (answers : AdaptiveBlocks.Answers Fields)
    (client : OracleComp (splitSpec bound) Result) (routing : State (Outside32 bound) Middle)
    (fields : Fields) (gate : Fin 9) (value : Middle)
    (present : (⟨.inl (CanonicalBlocks.input bound pool first pub fits (fields, gate)), value⟩ :
      Sigma (splitSpec bound)) ∈
        (RoutingPrefix.observe alpha beta (PrefixCounting.flat bound pool first pub fits outside answers)
          client routing).1.2) :
    (⟨fields, answers fields⟩ : Sigma (AdaptiveBlocks.spec Fields)) ∈
      tableQueryLog (program bound pool first pub fits alpha beta outside client routing) answers := by
  induction client using OracleComp.inductionOn generalizing routing with
  | pure result => simp only [RoutingPrefix.observe_pure, List.not_mem_nil] at present
  | query_bind query next ih =>
    rw [RoutingPrefix.observe_query] at present
    rcases List.mem_cons.mp present with equal | later
    · have sameQuery := (congrArg Sigma.fst equal).symm
      dsimp only at sameQuery
      subst query
      rw [program_query, tableQueryLog_bind]
      apply List.mem_append_left
      rw [route_canonical_log]
      exact List.mem_singleton_self _
    · rw [program_query, tableQueryLog_bind, route_eval]
      exact List.mem_append_right _ (ih _ _ later)

end PQSBImprove.Security.RoutingProbes
