/- A diagnostic block probe at each canonical raw outer request makes the
actual tested block visible to the query-counting theorem. The response is
discarded: the original client receives its original SHA reply and retains
the same complete output/cache. Every raw query costs at most one block
query, including owner-routed inner requests and repeated coordinates. -/
import PQSBImprove.Security.PrefixCounting

namespace PQSBImprove.Security.ProbedBlocks
open OracleComp OracleSpec Selection Sighash.CanonicalFields TypedHashChain ByteDoubleHash
open LazyDoubleHash DeferredPrivateTables Curve.DigestSampling

variable (bound : Nat) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
  (fits : blockBound pool first pub ≤ bound)

noncomputable def route (alpha : Outside32 bound → Middle) (beta : Middle → Middle)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Word) :
    QueryImpl (splitSpec bound)
      (StateT (Cache (Outside32 bound) Middle) (OracleComp (AdaptiveBlocks.spec Fields))) :=
  ⟨fun query cache => match query with
    | .inl outer =>
      let result := match cache.first outer with
        | some value => (value, cache)
        | none => (alpha outer, recordFirst cache outer (alpha outer))
      match (CanonicalBlocks.labels bound pool first pub fits).symm outer with
      | .inl coordinate => do
        let _ ← (AdaptiveBlocks.spec Fields).query coordinate.1
        pure result
      | .inr _ => pure result
    | .inr middle => match cache.owner middle with
      | none => match cache.second middle with
        | some value => pure (value, cache)
        | none => pure (beta middle, recordSecond cache middle (beta middle))
      | some outer => match cache.flat outer with
        | some value => pure (value, cache)
        | none => do
          let word ← CanonicalBlocks.route bound pool first pub fits outside outer
          let value := CanonicalBlocks.responseEquiv.symm word
          pure (value, recordSecond cache middle value)⟩

noncomputable def translate {Result : Type} (alpha : Outside32 bound → Middle) (beta : Middle → Middle)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Word)
    (client : OracleComp (splitSpec bound) Result) (cache : Cache (Outside32 bound) Middle) :
    OracleComp (AdaptiveBlocks.spec Fields) (Result × Cache (Outside32 bound) Middle) :=
  (simulateQ (route bound pool first pub fits alpha beta outside) client).run cache

theorem route_eval (alpha : Outside32 bound → Middle) (beta : Middle → Middle)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Word)
    (answers : AdaptiveBlocks.Answers Fields) (query : (splitSpec bound).Domain)
    (cache : Cache (Outside32 bound) Middle) :
    evalWithAnswerFn (QueryImpl.ofFn answers)
      ((route bound pool first pub fits alpha beta outside query).run cache) =
      (answer alpha beta (PrefixCounting.flat bound pool first pub fits outside answers) query).run cache := by
  cases query with
  | inl outer =>
    cases label : (CanonicalBlocks.labels bound pool first pub fits).symm outer <;>
      cases found : cache.first outer <;>
      simp [route, StateT.run, label, found, DeferredPrivateTables.answer]
  | inr middle =>
    cases owner : cache.owner middle with
    | none =>
      cases found : cache.second middle <;>
        simp [route, StateT.run, owner, found, DeferredPrivateTables.answer]
    | some outer =>
      cases found : cache.flat outer with
      | some value => simp [route, StateT.run, owner, found, DeferredPrivateTables.answer]
      | none =>
        simp only [route, StateT.run, owner, found, evalWithAnswerFn_bind,
          CanonicalBlocks.route_answer, evalWithAnswerFn_pure, DeferredPrivateTables.answer]
        rfl

/-- Exact equality preserves arbitrary original payloads, including a raw
transcript obtained by passing client.withQueryLog to the compiler. -/
theorem run_eq {Result : Type} (alpha : Outside32 bound → Middle) (beta : Middle → Middle)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Word)
    (answers : AdaptiveBlocks.Answers Fields) (client : OracleComp (splitSpec bound) Result)
    (cache : Cache (Outside32 bound) Middle) :
    evalWithAnswerFn (QueryImpl.ofFn answers) (translate bound pool first pub fits alpha beta outside client cache) =
      (simulateQ (answer alpha beta (PrefixCounting.flat bound pool first pub fits outside answers)) client).run cache := by
  unfold translate evalWithAnswerFn
  rw [QueryImpl.simulateQ_mapStateTBase_run]
  congr 1
  congr 1
  apply QueryImpl.ext
  intro query
  exact funext (route_eval bound pool first pub fits alpha beta outside answers query)

theorem route_bound (alpha : Outside32 bound → Middle) (beta : Middle → Middle)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Word)
    (query : (splitSpec bound).Domain) (cache : Cache (Outside32 bound) Middle) :
    IsTotalQueryBound ((route bound pool first pub fits alpha beta outside query).run cache) 1 := by
  cases query with
  | inl outer =>
    cases label : (CanonicalBlocks.labels bound pool first pub fits).symm outer <;>
      simp [route, StateT.run, label, IsTotalQueryBound]
  | inr middle =>
    cases owner : cache.owner middle with
    | none => cases found : cache.second middle <;> simp [route, StateT.run, owner, found, IsTotalQueryBound]
    | some outer =>
      cases found : cache.flat outer with
      | some value => simp [route, StateT.run, owner, found, IsTotalQueryBound]
      | none =>
        cases label : (CanonicalBlocks.labels bound pool first pub fits).symm outer <;>
          simp [route, StateT.run, owner, found, CanonicalBlocks.route, label, IsTotalQueryBound]

theorem query_bound {Result : Type} (alpha : Outside32 bound → Middle) (beta : Middle → Middle)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Word)
    (client : OracleComp (splitSpec bound) Result) (cache : Cache (Outside32 bound) Middle)
    (queries : Nat) (bounded : IsTotalQueryBound client queries) :
    IsTotalQueryBound (translate bound pool first pub fits alpha beta outside client cache) queries := by
  apply bounded.simulateQ_run_of_step
  exact route_bound bound pool first pub fits alpha beta outside

theorem translate_query {Result : Type} (alpha : Outside32 bound → Middle) (beta : Middle → Middle)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Word) (query : (splitSpec bound).Domain)
    (next : Middle → OracleComp (splitSpec bound) Result) (cache : Cache (Outside32 bound) Middle) :
    translate bound pool first pub fits alpha beta outside (liftM ((splitSpec bound).query query) >>= next) cache =
      ((route bound pool first pub fits alpha beta outside query).run cache >>= fun replied =>
        translate bound pool first pub fits alpha beta outside (next replied.1) replied.2) := by
  simp only [translate, simulateQ_bind, simulateQ_spec_query, StateT.run_bind]

theorem route_canonical_log (alpha : Outside32 bound → Middle) (beta : Middle → Middle)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Word)
    (answers : AdaptiveBlocks.Answers Fields) (cache : Cache (Outside32 bound) Middle)
    (fields : Fields) (gate : Fin 9) :
    tableQueryLog ((route bound pool first pub fits alpha beta outside
      (.inl (CanonicalBlocks.input bound pool first pub fits (fields, gate)))).run cache) answers =
      [⟨fields, answers fields⟩] := by
  have label := (CanonicalBlocks.labels bound pool first pub fits).symm_apply_apply (.inl (fields, gate))
  change (CanonicalBlocks.labels bound pool first pub fits).symm
    (CanonicalBlocks.input bound pool first pub fits (fields, gate)) = .inl (fields, gate) at label
  simp only [route, StateT.run, label, tableQueryLog_query_bind, tableQueryLog_pure]

/-- Every actual canonical outer receipt causes a block probe in the same
translated execution, whether or not its eventual digest was requested. -/
theorem canonical_queried {Result : Type} (alpha : Outside32 bound → Middle) (beta : Middle → Middle)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Word)
    (answers : AdaptiveBlocks.Answers Fields) (client : OracleComp (splitSpec bound) Result)
    (cache : Cache (Outside32 bound) Middle) (fields : Fields) (gate : Fin 9) (value : Middle)
    (present : (⟨.inl (CanonicalBlocks.input bound pool first pub fits (fields, gate)), value⟩ :
      Sigma (splitSpec bound)) ∈
      (PrefixCounting.observation alpha beta (PrefixCounting.flat bound pool first pub fits outside answers)
        client cache).1.2) :
    (⟨fields, answers fields⟩ : Sigma (AdaptiveBlocks.spec Fields)) ∈
      tableQueryLog (translate bound pool first pub fits alpha beta outside client cache) answers := by
  induction client using OracleComp.inductionOn generalizing cache with
  | pure result => simp only [PrefixCounting.observation_pure, List.not_mem_nil] at present
  | query_bind query next ih =>
    rw [PrefixCounting.observation_query] at present
    rcases List.mem_cons.mp present with equal | later
    · have sameQuery := (congrArg Sigma.fst equal).symm
      dsimp only at sameQuery
      subst query
      rw [translate_query, tableQueryLog_bind]
      apply List.mem_append_left
      rw [route_canonical_log]
      exact List.mem_singleton_self _
    · rw [translate_query, tableQueryLog_bind, route_eval]
      exact List.mem_append_right _ (ih _ _ later)

noncomputable def TestedHit {Result : Type} {n : Nat} (enough : 32 ≤ bound)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Word)
    (client : OracleComp (splitSpec bound) Result)
    (parameters : Fields → QueryLog (splitSpec bound) → AdaptiveBlocks.Parameters n)
    (answers : AdaptiveBlocks.Answers Fields) : Prop :=
  ∃ fields gate value,
    (⟨.inl (CanonicalBlocks.input bound pool first pub fits (fields, gate)), value⟩ : Sigma (splitSpec bound)) ∈
      (PrefixCounting.observation alpha beta (PrefixCounting.flat bound pool first pub fits outside answers)
        client (empty (Outside32 bound) Middle)).1.2 ∧
    PrefixCounting.Hit bound pool first pub fits enough alpha beta outside client parameters fields answers

open scoped ENNReal

/-- Same-client actual raw block tests obey the derived counting bound.
The numerical charge remains explicit so later adaptive disclosures are
not silently replaced by pre-block disclosure data. -/
theorem tested_bound {Result : Type} {n : Nat} (enough : 32 ≤ bound)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Word)
    (client : OracleComp (splitSpec bound) Result)
    (parameters : Fields → QueryLog (splitSpec bound) → AdaptiveBlocks.Parameters n)
    (queries : Nat) (bounded : IsTotalQueryBound client queries) (error : ℝ≥0∞)
    (chargeBound : ∀ fields answers, AdaptiveBlocks.charge
      (parameters fields (PrefixCounting.blockPrior bound pool first pub fits alpha beta outside client fields answers)) ≤ error) :
    Pr{let answers ← $ᵗ (AdaptiveBlocks.Answers Fields)}[
      TestedHit bound pool first pub fits enough alpha beta outside client parameters answers] ≤ queries * error := by
  let tester := translate bound pool first pub fits alpha beta outside client (empty (Outside32 bound) Middle)
  apply (prEvent_mono ($ᵗ (AdaptiveBlocks.Answers Fields)) _
    (fun answers => ∃ entry ∈ tableQueryLog tester answers,
      PrefixCounting.Hit bound pool first pub fits enough alpha beta outside client parameters entry.1 answers)
    ?_).trans
  · exact PrefixCounting.queried_bound bound pool first pub fits enough alpha beta outside client parameters
      tester queries (query_bound bound pool first pub fits alpha beta outside client _ queries bounded) error chargeBound
  · intro answers hit
    obtain ⟨fields, gate, value, present, accepted⟩ := hit
    exact ⟨⟨fields, answers fields⟩,
      canonical_queried bound pool first pub fits alpha beta outside answers client _ fields gate value present, accepted⟩

end PQSBImprove.Security.ProbedBlocks
