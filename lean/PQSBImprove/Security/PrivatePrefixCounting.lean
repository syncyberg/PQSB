/- Stateful private-tree compilation retains the complete original result,
ordered raw transcript and final cache. The same actual transcript drives
the first-block counting event. Private uniform draws are independently
pre-sampled by the proved compiler, never identified as repeated oracle
cells or charged as raw SHA queries. -/
import PQSBImprove.Security.ProbedBlocks

namespace PQSBImprove.Security.PrivatePrefixCounting
open OracleComp OracleSpec LazyDoubleHash DeferredPrivateTables PrivateBlockPrefix

section Logs
variable {Outer Middle Result : Type} [DecidableEq Outer] [DecidableEq Middle]

abbrev RawObservation (Outer Middle Result : Type) :=
  (Result × QueryLog (spec Outer Middle)) × Cache Outer Middle

def project (result : Observation Outer Middle Result) : RawObservation Outer Middle Result :=
  ((result.1.1, PrivateQueryBound.flatLog result.1.2), result.2)

def push (entry : Sigma (spec Outer Middle)) (result : RawObservation Outer Middle Result) :
    RawObservation Outer Middle Result := ((result.1.1, entry :: result.1.2), result.2)

def run (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (client : Client Outer Middle Result) (cache : Cache Outer Middle) :
    ProbComp (RawObservation Outer Middle Result) :=
  project <$> fullRun alpha beta flat client cache

@[simp] theorem run_pure (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (result : Result) (cache : Cache Outer Middle) :
    run alpha beta flat (pure result) cache = pure ((result, []), cache) := rfl

theorem run_coin (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (coin : unifSpec.Domain) (next : unifSpec coin → Client Outer Middle Result)
    (cache : Cache Outer Middle) :
    run alpha beta flat (liftM ((clientSpec Outer Middle).query (.inl coin)) >>= next) cache =
      (do let value ← unifSpec.query coin; run alpha beta flat (next value) cache) := by
  simp only [run, fullRun_coin, map_bind, Functor.map_map]
  rfl

theorem run_raw (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (query : Outer ⊕ Middle) (next : Middle → Client Outer Middle Result) (cache : Cache Outer Middle) :
    run alpha beta flat (liftM ((clientSpec Outer Middle).query (.inr query)) >>= next) cache =
      let replied := (answer alpha beta flat query).run cache
      push ⟨query, replied.1⟩ <$> run alpha beta flat (next replied.1) replied.2 := by
  simp only [run, fullRun_raw, Functor.map_map]
  rfl

variable [Fintype Middle]

/-- Exact equality of the full raw observation distribution, not merely an
output-only or stateless oracle law. The fixed raw table may be arbitrary. -/
theorem trees_logged_law (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (client : Client Outer Middle Result) (cache : Cache Outer Middle) :
    (PrefixCounting.observation alpha beta flat · cache) <$> PrivateQueryBound.trees client =ᵈ
      run alpha beta flat client cache := by
  induction client using OracleComp.inductionOn generalizing cache with
  | pure result => simp
  | query_bind query next ih =>
    cases query with
    | inl coin =>
      simp only [PrivateQueryBound.trees_coin, map_bind, run_coin]
      apply EvalDistEq.bind_right
      intro value
      exact ih value cache
    | inr input =>
      simp only [PrivateQueryBound.trees_flat, map_bind, map_pure, run_raw]
      let replied := (answer alpha beta flat input).run cache
      have selected := (PrivateQueryBound.family_read
        (fun value : Middle => PrivateQueryBound.trees (next value)) replied.1).map
          (fun tree => push ⟨input, replied.1⟩ (PrefixCounting.observation alpha beta flat tree replied.2))
      have continued := (ih replied.1 replied.2).map (push ⟨input, replied.1⟩)
      simp only [Functor.map_map] at continued
      simpa only [PrefixCounting.observation_query, push, replied, Functor.map_map, Function.comp_def,
        map_eq_bind_pure_comp, bind_assoc, pure_bind] using selected.trans continued

end Logs

section Bound
open Selection Sighash.CanonicalFields TypedHashChain ByteDoubleHash Curve.DigestSampling FixedQueries
open scoped ENNReal

variable (bound : Nat) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
  (fits : blockBound pool first pub ≤ bound)

/-- The event reads only the actual complete raw transcript, the same
sampled table, and fixed private/setup parameters. It does not name a
particular compiled tree or invent an independently chosen prefix. -/
noncomputable def RecordedHit {n : Nat} (enough : 32 ≤ bound) (beta : Middle → Middle)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Word)
    (parameters : Fields → QueryLog (splitSpec bound) → AdaptiveBlocks.Parameters n)
    (answers : AdaptiveBlocks.Answers Fields) (log : QueryLog (splitSpec bound)) : Prop :=
  ∃ fields gate value,
    (⟨.inl (CanonicalBlocks.input bound pool first pub fits (fields, gate)), value⟩ : Sigma (splitSpec bound)) ∈ log ∧
    let before := PrefixCounting.before (nineMask (AlternativeSelector.targets pool first pub fits fields)) log
    reduceVector (answers fields) ∈ AdaptiveBlocks.event (parameters fields before)
      (AlternativeSelector.alternatives enough pool first pub fits beta
        (PrefixCounting.flat bound pool first pub fits outside answers) before fields)

theorem recorded_tested {Result : Type} {n : Nat} (enough : 32 ≤ bound)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Word)
    (parameters : Fields → QueryLog (splitSpec bound) → AdaptiveBlocks.Parameters n)
    (answers : AdaptiveBlocks.Answers Fields) (client : OracleComp (splitSpec bound) Result) :
    RecordedHit bound pool first pub fits enough beta outside parameters answers
      (PrefixCounting.observation alpha beta (PrefixCounting.flat bound pool first pub fits outside answers)
        client (empty (Outside32 bound) Middle)).1.2 ↔
      ProbedBlocks.TestedHit bound pool first pub fits enough alpha beta outside client parameters answers := Iff.rfl

/-- Original randomized raw clients obey the same Q-charge bound. The
stateful log law retains their full result and final cache, while the bound
charges only raw queries and includes tests whose digest was never read.
The explicit charge premise concerns the finite curve-count expression. -/
theorem private_bound {Result : Type} {n : Nat} (enough : 32 ≤ bound)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Word)
    (client : Client (Outside32 bound) Middle Result)
    (parameters : Fields → QueryLog (splitSpec bound) → AdaptiveBlocks.Parameters n)
    (queries : Nat) (bounded : IsQueryBoundP client (fun query => query.isRight) queries)
    (error : ℝ≥0∞)
    (chargeBound : ∀ fields log, AdaptiveBlocks.charge (parameters fields log) ≤ error) :
    Pr{let answers ← $ᵗ (AdaptiveBlocks.Answers Fields)
       let result ← run alpha beta (PrefixCounting.flat bound pool first pub fits outside answers)
         client (empty (Outside32 bound) Middle)}[
      RecordedHit bound pool first pub fits enough beta outside parameters answers result.1.2] ≤
      queries * error := by
  let event := fun (answers : AdaptiveBlocks.Answers Fields)
      (result : RawObservation (Outside32 bound) Middle Result) =>
    RecordedHit bound pool first pub fits enough beta outside parameters answers result.1.2
  have replaced :
      (do let answers ← $ᵗ (AdaptiveBlocks.Answers Fields)
          let result ← run alpha beta (PrefixCounting.flat bound pool first pub fits outside answers)
            client (empty (Outside32 bound) Middle)
          pure (event answers result)) =ᵈ
      (do let answers ← $ᵗ (AdaptiveBlocks.Answers Fields)
          let tree ← PrivateQueryBound.trees client
          pure (event answers (PrefixCounting.observation alpha beta
            (PrefixCounting.flat bound pool first pub fits outside answers) tree
            (empty (Outside32 bound) Middle)))) := by
    apply EvalDistEq.bind_right
    intro answers
    have law := (trees_logged_law alpha beta (PrefixCounting.flat bound pool first pub fits outside answers)
      client (empty (Outside32 bound) Middle)).symm.map (event answers)
    simpa only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind] using law
  have swapped := OracleComp.EvalDistEq.bind_bind_swap ($ᵗ (AdaptiveBlocks.Answers Fields))
    (PrivateQueryBound.trees client)
    (fun answers tree => pure (event answers (PrefixCounting.observation alpha beta
      (PrefixCounting.flat bound pool first pub fits outside answers) tree (empty (Outside32 bound) Middle))))
  have equality := (replaced.trans swapped).prEvent_eq id
  simp only [prEvent_norm, id_eq] at equality
  simp only [map_eq_bind_pure_comp, Function.comp_def]
  change prEvent (do let answers ← $ᵗ (AdaptiveBlocks.Answers Fields)
                     let result ← run alpha beta (PrefixCounting.flat bound pool first pub fits outside answers)
                       client (empty (Outside32 bound) Middle)
                     pure (event answers result)) ≤ queries * error
  simp only [map_eq_bind_pure_comp, Function.comp_def] at equality
  rw [equality]
  have estimate := prEvent_bind_le_of_forall_le_of_support (PrivateQueryBound.trees client)
    (fun tree => (fun answers => event answers (PrefixCounting.observation alpha beta
      (PrefixCounting.flat bound pool first pub fits outside answers) tree (empty (Outside32 bound) Middle))) <$>
      ($ᵗ (AdaptiveBlocks.Answers Fields))) id (ε := queries * error)
    (fun tree member => by
      simpa only [prEvent_norm, id_eq, event, recorded_tested] using
        ProbedBlocks.tested_bound bound pool first pub fits enough alpha beta outside tree parameters queries
          (PrivateQueryBound.trees_bound client queries bounded tree member) error
          (fun fields _ => chargeBound fields _))
  simpa only [prEvent_norm, id_eq] using estimate

end Bound

end PQSBImprove.Security.PrivatePrefixCounting
