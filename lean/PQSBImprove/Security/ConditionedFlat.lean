/- After alpha and beta are fixed, raw queries can be simulated using only
an independent flat oracle and the original client's private coins. The
state, full returned payload and original query log are preserved, with at
most one flat query per raw query. The canonical partition specialization
requires a fixed pool, or a separately proved setup-locality argument. -/
import PQSBImprove.Security.PrivateBlockPrefix
import PQSBImprove.Security.CanonicalBlocks

namespace PQSBImprove.Security.ConditionedFlat
open OracleComp OracleSpec LazyDoubleHash LazyDoubleHashFlat DeferredPrivateTables

variable {Outer Middle Result : Type} [DecidableEq Outer] [DecidableEq Middle]

/-- Private tables are parameters; the only remaining oracle reads are
actual flat cells selected by the cache's current owner. -/
def rawRoute (alpha : Outer → Middle) (beta : Middle → Middle) :
    QueryImpl (spec Outer Middle) (StateT (Cache Outer Middle) (OracleComp (externalSpec Outer Middle))) :=
  ⟨fun query cache => match query with
    | .inl outer => match cache.first outer with
      | some value => pure (value, cache)
      | none => pure (alpha outer, recordFirst cache outer (alpha outer))
    | .inr middle => match cache.owner middle with
      | none => match cache.second middle with
        | some value => pure (value, cache)
        | none => pure (beta middle, recordSecond cache middle (beta middle))
      | some outer => match cache.flat outer with
        | some value => pure (value, cache)
        | none => (fun value => (value, recordSecond cache middle value)) <$>
            liftM ((externalSpec Outer Middle).query (.inr outer))⟩

def route (alpha : Outer → Middle) (beta : Middle → Middle) :
    QueryImpl (unifSpec + spec Outer Middle)
      (StateT (Cache Outer Middle) (OracleComp (externalSpec Outer Middle))) :=
  (QueryImpl.ofLift unifSpec (OracleComp (externalSpec Outer Middle))).liftTarget
    (StateT (Cache Outer Middle) (OracleComp (externalSpec Outer Middle))) + rawRoute alpha beta

def translate (alpha : Outer → Middle) (beta : Middle → Middle)
    (client : OracleComp (unifSpec + spec Outer Middle) Result) :
    OracleComp (externalSpec Outer Middle) (Result × Cache Outer Middle) :=
  (simulateQ (route alpha beta) client).run (empty Outer Middle)

theorem raw_table_step (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (query : Outer ⊕ Middle) (cache : Cache Outer Middle) :
    simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn flat)) ((rawRoute alpha beta query).run cache) =
      (tableAnswer alpha beta flat query).run cache := by
  cases query with
  | inl outer =>
    cases found : cache.first outer <;>
      simp [rawRoute, tableAnswer, answer, StateT.run, found]
  | inr middle =>
    cases owner : cache.owner middle with
    | none =>
      cases found : cache.second middle <;>
        simp [rawRoute, tableAnswer, answer, StateT.run, owner, found]
    | some outer =>
      cases found : cache.flat outer <;>
        simp [rawRoute, tableAnswer, answer, StateT.run, owner, found, unifFwdAnswerImpl]
      rfl

theorem table_step (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (query : (unifSpec + spec Outer Middle).Domain) (cache : Cache Outer Middle) :
    simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn flat)) ((route alpha beta query).run cache) =
      (withCoins (tableAnswer alpha beta flat) query).run cache := by
  cases query with
  | inr input => exact raw_table_step alpha beta flat input cache
  | inl coin =>
    change simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn flat))
      ((fun value => (value, cache)) <$>
        (liftM ((externalSpec Outer Middle).query (.inl coin)) : OracleComp _ _)) = _
    simp only [simulateQ_map, simulateQ_spec_query]
    rfl

/-- Full original observations survive the routing; use client.withQueryLog
to include both its raw requests and its own private uniform responses. -/
theorem run_eq (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (client : OracleComp (unifSpec + spec Outer Middle) Result) :
    simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn flat)) (translate alpha beta client) =
      (simulateQ (withCoins (tableAnswer alpha beta flat)) client).run (empty Outer Middle) := by
  unfold translate
  rw [QueryImpl.simulateQ_mapStateTBase_run]
  congr 1
  congr 1
  apply QueryImpl.ext
  intro query
  exact funext (table_step alpha beta flat query)

theorem raw_step_bound (alpha : Outer → Middle) (beta : Middle → Middle)
    (query : Outer ⊕ Middle) (cache : Cache Outer Middle) :
    IsQueryBoundP ((rawRoute alpha beta query).run cache) (fun query => query.isRight) 1 := by
  cases query with
  | inl outer => cases found : cache.first outer <;> simp [rawRoute, StateT.run, found]
  | inr middle =>
    cases owner : cache.owner middle with
    | none => cases found : cache.second middle <;> simp [rawRoute, StateT.run, owner, found]
    | some outer => cases found : cache.flat outer <;> simp [rawRoute, StateT.run, owner, found]

theorem query_bound (alpha : Outer → Middle) (beta : Middle → Middle)
    (client : OracleComp (unifSpec + spec Outer Middle) Result) (queries : Nat)
    (bounded : IsQueryBoundP client (fun query => query.isRight) queries) :
    IsQueryBoundP (translate alpha beta client) (fun query => query.isRight) queries := by
  apply bounded.simulateQ_run_of_step (impl := route alpha beta) _ _ (empty Outer Middle)
  · intro query counted cache
    cases query with
    | inl coin => cases counted
    | inr input => exact raw_step_bound alpha beta input cache
  · intro query free cache
    cases query with
    | inl coin =>
      change IsQueryBoundP ((fun value => (value, cache)) <$>
        (liftM ((externalSpec Outer Middle).query (.inl coin)) : OracleComp _ _)) _ 0
      simp
    | inr input => exact False.elim (free rfl)

section Canonical
open Selection Sighash.CanonicalFields TypedHashChain ByteDoubleHash Curve.DigestSampling

variable (bound : Nat) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
  (enough : blockBound pool first pub ≤ bound)

/-- The same fixed-private-table raw client now queries universal actual
BIP143 blocks. Its observations still contain only the requested raw replies. -/
noncomputable def canonical {Result : Type}
    (alpha : Outside32 bound → TypedHashChain.Middle)
    (beta : TypedHashChain.Middle → TypedHashChain.Middle)
    (outside : CanonicalBlocks.Other bound pool first pub enough → Word)
    (client : OracleComp (unifSpec + splitSpec bound) Result) :=
  CanonicalBlocks.middleTranslate bound pool first pub enough outside (translate alpha beta client)

theorem canonical_query_bound {Result : Type}
    (alpha : Outside32 bound → TypedHashChain.Middle)
    (beta : TypedHashChain.Middle → TypedHashChain.Middle)
    (outside : CanonicalBlocks.Other bound pool first pub enough → Word)
    (client : OracleComp (unifSpec + splitSpec bound) Result) (queries : Nat)
    (bounded : IsQueryBoundP client (fun query => query.isRight) queries) :
    IsQueryBoundP (canonical bound pool first pub enough alpha beta outside client)
      (fun query => query.isRight) queries :=
  CanonicalBlocks.middle_query_bound bound pool first pub enough outside (translate alpha beta client)
    queries (query_bound alpha beta client queries bounded)

/-- Exact observations and final cache for every actual flat byte table.
The raw result may itself include the complete original private/raw log. -/
theorem canonical_run {Result : Type}
    (alpha : Outside32 bound → TypedHashChain.Middle)
    (beta : TypedHashChain.Middle → TypedHashChain.Middle)
    (outside : CanonicalBlocks.Other bound pool first pub enough → Word)
    (answers : AdaptiveBlocks.Answers Fields)
    (client : OracleComp (unifSpec + splitSpec bound) Result) :
    simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn answers))
      (canonical bound pool first pub enough alpha beta outside client) =
      (simulateQ (withCoins (tableAnswer alpha beta
        ((CanonicalBlocks.wordTable bound).symm
          ((CanonicalBlocks.splitTable bound pool first pub enough).symm (outside, answers))))) client).run
        (empty (Outside32 bound) TypedHashChain.Middle) := by
  rw [canonical, CanonicalBlocks.middleTranslate, CanonicalBlocks.external_run,
    CanonicalBlocks.word_run, run_eq]

/-- Conditional on independently fixed alpha/beta and a justified fixed
pool, the whole flat table is exactly an outside table and uniform blocks.
No alternative-mode independence or success bound is assumed here. -/
theorem canonical_uniform_law {Result : Type}
    (alpha : Outside32 bound → TypedHashChain.Middle)
    (beta : TypedHashChain.Middle → TypedHashChain.Middle)
    (client : OracleComp (unifSpec + splitSpec bound) Result) :
    (do let flat ← $ᵗ (Outside32 bound → TypedHashChain.Middle)
        (simulateQ (withCoins (tableAnswer alpha beta flat)) client).run
          (empty (Outside32 bound) TypedHashChain.Middle)) =ᵈ
      (do let outside ← $ᵗ (CanonicalBlocks.Other bound pool first pub enough → Word)
          let answers ← $ᵗ (AdaptiveBlocks.Answers Fields)
          simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn answers))
            (canonical bound pool first pub enough alpha beta outside client)) := by
  simpa only [run_eq, canonical] using CanonicalBlocks.middle_uniform_run bound pool first pub enough
    (translate alpha beta client)

end Canonical
end PQSBImprove.Security.ConditionedFlat
