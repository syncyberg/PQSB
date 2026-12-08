/- Retain the actual nonce-invariant component preread in the adaptive
prephase before applying the signing replacement theorem. The whole original
typed query log and raw cache are retained. Fixed private tables and the
outside table compile physical reads to canonical block queries; every such
query, including an owner-routed 32-byte component, enters the actual precache.

The resulting schedule depends only on this returned preread and the fixed
outside table. This is a conditional fixed-table compiler and signing bound,
not a new physical/flat sampling law or a complete signer execution theorem.
The one-input shape is needed only for the separate recorded-fields refinement.
Arbitrary prephase queries and arbitrary forged transaction contexts remain
available. -/
import PQSBImprove.Security.SourceComponentLocality
import PQSBImprove.Security.OracleScript
import PQSBImprove.Security.ProbedBlocks
import PQSBImprove.Security.SigningPatch

namespace PQSBImprove.Security.SourceSigningPrephase
open OracleComp OracleSpec Introspection.Script Selection Segwit Sighash
open TypedHashChain ByteDoubleHash Generator SigningWordFibers
open scoped ENNReal Classical

section Strategy
variable {X V Domain Value Result : Type}

/-- Embed an actual homogeneous query program into the pinned strategy type.
There are no uncharged table reads in this compiler. -/
def strategy (program : OracleComp (Domain →ₒ Value) Result) : Strategy X V Domain Value Result :=
  OracleComp.construct (C := fun _ => Strategy X V Domain Value Result)
    Strategy.done (fun input _ next => Strategy.chal input next) program

@[simp] theorem strategy_pure (value : Result) :
    strategy (X := X) (V := V) (Domain := Domain) (Value := Value) (pure value) = .done value := rfl

@[simp] theorem strategy_query (input : Domain) (next : Value → OracleComp (Domain →ₒ Value) Result) :
    strategy (X := X) (V := V) (liftM ((Domain →ₒ Value).query input) >>= next) =
      .chal input (fun value => strategy (next value)) := rfl

theorem strategy_run (oracle : X → V) (answers : Domain → Value)
    (program : OracleComp (Domain →ₒ Value) Result) :
    (strategy program).run oracle answers = evalWithAnswerFn (QueryImpl.ofFn answers) program := by
  induction program using OracleComp.inductionOn with
  | pure value => rfl
  | query_bind input next ih =>
    simpa only [strategy_query, Strategy.run, evalWithAnswerFn_bind,
      evalWithAnswerFn_liftM_query, QueryImpl.ofFn_apply] using ih (answers input)

theorem strategy_labels (oracle : X → V) (answers : Domain → Value)
    (program : OracleComp (Domain →ₒ Value) Result) :
    (strategy program).labels oracle answers = (tableQueryLog program answers).map Sigma.fst := by
  induction program using OracleComp.inductionOn with
  | pure value => rfl
  | query_bind input next ih =>
    simpa only [strategy_query, Strategy.labels, tableQueryLog_query_bind,
      List.map_cons] using congrArg (List.cons input) (ih (answers input))

theorem strategy_bound (program : OracleComp (Domain →ₒ Value) Result) (queries : Nat)
    (bounded : IsTotalQueryBound program queries) :
    (strategy (X := X) (V := V) program).Within (fun _ _ => True) queries := by
  induction program using OracleComp.inductionOn generalizing queries with
  | pure value => exact .done value queries trivial
  | query_bind input next ih =>
    obtain ⟨positive, remaining⟩ := isTotalQueryBound_query_bind_iff.mp bounded
    have result := Strategy.Within.chal input _ (queries - 1)
      (fun value => ih value (queries - 1) (remaining value))
    simpa only [strategy_query, Nat.sub_add_cancel positive] using result

end Strategy

variable {bound : Nat} {Before After : Type}

def enrich (enough : 520 ≤ bound) (contexts : Before → Context)
    (components : ∀ before, FullChallengeProgram.ComponentFits bound (contexts before))
    (pre : OracleComp (SharedBaseQueries.RawSpec bound) Before) :
    OracleComp (SharedBaseQueries.RawSpec bound) (Before × (Middle × Middle)) := do
  let before ← pre
  let observed ← SourceComponentLocality.preread enough (contexts before) (components before)
  pure (before, observed)

theorem enrich_eval (enough : 520 ≤ bound) (contexts : Before → Context)
    (components : ∀ before, FullChallengeProgram.ComponentFits bound (contexts before))
    (pre : OracleComp (SharedBaseQueries.RawSpec bound) Before)
    (oracle : ByteOracleDomains.FullInput bound → Item) :
    evalWithAnswerFn (QueryImpl.ofFn oracle) (enrich enough contexts components pre) =
      let before := evalWithAnswerFn (QueryImpl.ofFn oracle) pre
      (before, FullChallengeProgram.hash enough oracle (ContextBinding.prevoutBytes (contexts before).tx),
        FullChallengeProgram.hash enough oracle (ContextBinding.outputBytes (contexts before).tx)) := by
  simp only [enrich, evalWithAnswerFn_bind, SourceComponentLocality.preread_eval,
    evalWithAnswerFn_pure]

theorem enrich_bound (enough : 520 ≤ bound) (contexts : Before → Context)
    (components : ∀ before, FullChallengeProgram.ComponentFits bound (contexts before))
    (pre : OracleComp (SharedBaseQueries.RawSpec bound) Before) (queries : Nat)
    (bounded : IsTotalQueryBound pre queries) :
    IsTotalQueryBound (enrich enough contexts components pre) (queries + 4) := by
  apply isTotalQueryBound_bind bounded (n₂ := 4)
  intro before
  simpa only [Nat.add_zero] using
    isTotalQueryBound_bind (SourceComponentLocality.preread_bound enough (contexts before) (components before))
      (n₂ := 0) (fun observed => (show IsTotalQueryBound (pure (before, observed) :
        OracleComp (SharedBaseQueries.RawSpec bound) _) 0 from trivial))

abbrev Return (bound : Nat) (Before : Type) :=
  ((Before × (Middle × Middle)) × QueryLog (SharedBaseQueries.RawSpec bound)) ×
    LazyDoubleHash.Cache (Outside32 bound) Middle

variable (enough : 520 ≤ bound) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : CanonicalFields.blockBound pool first pub ≤ bound)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
    (terminal : ByteDoubleHash.Input bound → Terminal)
    (contexts : Before → Context)
    (components : ∀ before, FullChallengeProgram.ComponentFits bound (contexts before))
    (pre : OracleComp (SharedBaseQueries.RawSpec bound) Before)

/-- Logging precedes both raw relabeling and stateful block compilation.
The returned cache is the actual cache after both the adaptive prephase and
the four-query component preread, not a fresh empty cache. -/
noncomputable def program : OracleComp (AdaptiveBlocks.spec CanonicalFields.Fields) (Return bound Before) :=
  ProbedBlocks.translate bound pool first pub fits alpha beta outside
    (ByteDoubleHash.compile bound (by omega)
      (OracleScript.compile terminal (enrich enough contexts components pre).withQueryLog))
    (LazyDoubleHash.empty (Outside32 bound) Middle)

theorem program_run (answers : AdaptiveBlocks.Answers CanonicalFields.Fields) :
    evalWithAnswerFn (QueryImpl.ofFn answers)
      (program enough pool first pub fits alpha beta outside terminal contexts components pre) =
      (simulateQ (DeferredPrivateTables.answer alpha beta
        (PrefixCounting.flat bound pool first pub fits outside answers))
        (ByteDoubleHash.compile bound (by omega)
          (OracleScript.compile terminal (enrich enough contexts components pre).withQueryLog))).run
        (LazyDoubleHash.empty (Outside32 bound) Middle) :=
  ProbedBlocks.run_eq _ _ _ _ _ _ _ _ _ _ _

theorem program_bound (queries : Nat) (bounded : IsTotalQueryBound pre queries) :
    IsTotalQueryBound
      (program enough pool first pub fits alpha beta outside terminal contexts components pre) (queries + 4) := by
  apply ProbedBlocks.query_bound
  apply ByteDoubleHash.compile_budget
  apply OracleScript.compile_budget
  rw [isTotalQueryBound_withQueryLog_iff]
  exact enrich_bound enough contexts components pre queries bounded

noncomputable def preStrategy :
    Strategy UpstreamInput Item CanonicalFields.Fields WordBlock (Return bound Before) :=
  strategy (program enough pool first pub fits alpha beta outside terminal contexts components pre)

theorem preStrategy_bound (queries : Nat) (bounded : IsTotalQueryBound pre queries) :
    (preStrategy enough pool first pub fits alpha beta outside terminal contexts components pre).Within
      (fun _ _ => True) (queries + 4) :=
  strategy_bound _ _ (program_bound enough pool first pub fits alpha beta outside terminal contexts components pre queries bounded)

/-- Address selection reads only the enriched returned value. In particular,
the original precache may already contain successful or rejected candidates;
the signing replacement theorem, rather than an independence assertion,
handles that adaptive observation. -/
noncomputable def indices {count : Nat} (schedule : Fin count → SourceByteBounds.Nonce)
    (before : Return bound Before) : Fin count → CanonicalFields.Fields :=
  fun index => SourceComponentLocality.label bound enough pool first pub fits outside
    (contexts before.1.1.1) before.1.1.2 (schedule index)

theorem indices_injective {count : Nat} (schedule : Fin count → SourceByteBounds.Nonce)
    (injective : Function.Injective schedule) (before : Return bound Before) :
    Function.Injective (indices enough pool first pub fits outside contexts schedule before) :=
  (SourceComponentLocality.label_injective bound enough pool first pub fits outside
    (contexts before.1.1.1) before.1.1.2).comp injective

/-- The existing full-observation replacement bound applies to the concrete
compiled preread, at a cost of four additional prephase queries. The accepted
cell overwrites the original precache in the independent comparison table. -/
theorem source_bound {count : Nat} (schedule : Fin count → SourceByteBounds.Nonce)
    (secrets : ProbComp (Fin 113 → Item)) (level : SourceSimulation.Level)
    (checker : (Fin 113 → Item) → WordBlock → GeneralPayload.Payload → Bool)
    (oracle : UpstreamTable) (key : ConstructionRequests.Key)
    (post : Return bound Before → SigningPostGame.Outcome count GeneralPayload.Payload WordBlock →
      Strategy UpstreamInput Item CanonicalFields.Fields WordBlock After)
    (preQueries postQueries : Nat) (preBound : IsTotalQueryBound pre preQueries)
    (postBound : ∀ before released, (post before released).Within (fun _ _ => True) postQueries)
    (event : SigningGame.Observation (Return bound Before) After CanonicalFields.Fields WordBlock GeneralPayload.Payload count → Prop) :
    Pr{let table ← $ᵗ (CanonicalFields.Fields → WordBlock)}[
      SigningGame.actual (SourceSimulation.construction secrets level checker) oracle key
        (preStrategy enough pool first pub fits alpha beta outside terminal contexts components pre)
        (indices enough pool first pub fits outside contexts schedule) post event table] ≤
      prEvent (SigningPatch.ideal (SourceSimulation.construction secrets level checker) oracle key
        (preStrategy enough pool first pub fits alpha beta outside terminal contexts components pre)
        (indices enough pool first pub fits outside contexts schedule) post event) +
        (2 * ((preQueries + 4 : Nat) : ℝ≥0∞) + postQueries) *
          SigningRate.upperRate (SourceSimulation.lengths level) :=
  SigningPatch.source_bound secrets level checker oracle key _ _ post (preQueries + 4) postQueries
    (preStrategy_bound enough pool first pub fits alpha beta outside terminal contexts components pre preQueries preBound)
    postBound event

end PQSBImprove.Security.SourceSigningPrephase
