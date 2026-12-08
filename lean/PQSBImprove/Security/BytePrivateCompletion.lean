/- Move only the original client's private coins before a deterministic
stateful byte handler, then append its verification/completion once. Equality
retains the complete result, chronological raw log and final handler state.
The intermediate private run is defined by the original query tree, not by
an independently sampled oracle table. -/
import PQSBImprove.Security.RawAcceptedPrefix
import PQSBImprove.Security.PrivateRawSpend

set_option maxRecDepth 4096

namespace PQSBImprove.Security.BytePrivateCompletion
open OracleComp OracleSpec

section Generic
variable {Input Value State Result Final : Type}

abbrev Spec (Input Value : Type) := Input →ₒ Value
abbrev Mixed (Input Value : Type) := unifSpec + Spec Input Value
abbrev Observation (Input Value State Result : Type) :=
  (Result × QueryLog (Spec Input Value)) × State

def push (entry : Sigma (Spec Input Value)) (result : Observation Input Value State Result) :
    Observation Input Value State Result := ((result.1.1, entry :: result.1.2), result.2)

def handler (step : Input → State → Value × State) : QueryImpl (Spec Input Value) (StateT State Id) :=
  ⟨fun input state => step input state⟩

def observe (step : Input → State → Value × State) (client : OracleComp (Spec Input Value) Result) (state : State) :
    Observation Input Value State Result := (simulateQ (handler step) client.withQueryLog).run state

@[simp] theorem observe_pure (step : Input → State → Value × State) (result : Result) (state : State) :
    observe step (pure result) state = ((result, []), state) := rfl

theorem logged_query (input : Input) (next : Value → OracleComp (Spec Input Value) Result) :
    (liftM ((Spec Input Value).query input) >>= next).withQueryLog =
      (do let value ← (Spec Input Value).query input
          (fun result => (result.1, ⟨input, value⟩ :: result.2)) <$> (next value).withQueryLog) := by
  simp only [withQueryLog_bind, withQueryLog_query, bind_assoc, pure_bind]
  rfl

theorem observe_query (step : Input → State → Value × State) (input : Input)
    (next : Value → OracleComp (Spec Input Value) Result) (state : State) :
    observe step (liftM ((Spec Input Value).query input) >>= next) state =
      push ⟨input, (step input state).1⟩ (observe step (next (step input state).1) (step input state).2) := by
  simp only [observe, logged_query, simulateQ_bind, simulateQ_spec_query,
    simulateQ_map, StateT.run_bind, StateT.run_map]
  rfl

/-- Each private draw is sampled at its actual original syntax node. -/
def run (step : Input → State → Value × State) (client : OracleComp (Mixed Input Value) Result) :
    State → ProbComp (Observation Input Value State Result) :=
  OracleComp.construct (C := fun _ => State → ProbComp (Observation Input Value State Result))
    (fun result state => pure ((result, []), state))
    (fun query _ next state => match query with
      | .inl coin => do let value ← unifSpec.query coin; next value state
      | .inr input => push ⟨input, (step input state).1⟩ <$> next (step input state).1 (step input state).2) client

@[simp] theorem run_pure (step : Input → State → Value × State) (result : Result) (state : State) :
    run step (pure result) state = pure ((result, []), state) := rfl

theorem run_coin (step : Input → State → Value × State) (coin : unifSpec.Domain)
    (next : unifSpec coin → OracleComp (Mixed Input Value) Result) (state : State) :
    run step (liftM ((Mixed Input Value).query (.inl coin)) >>= next) state =
      (do let value ← unifSpec.query coin; run step (next value) state) := rfl

theorem run_raw (step : Input → State → Value × State) (input : Input)
    (next : Value → OracleComp (Mixed Input Value) Result) (state : State) :
    run step (liftM ((Mixed Input Value).query (.inr input)) >>= next) state =
      push ⟨input, (step input state).1⟩ <$> run step (next (step input state).1) (step input state).2 := rfl

def route : QueryImpl (Spec Input Value) (OracleComp (Mixed Input Value)) :=
  ⟨fun input => (Mixed Input Value).query (.inr input)⟩

def lift (client : OracleComp (Spec Input Value) Result) : OracleComp (Mixed Input Value) Result :=
  simulateQ route client

@[simp] theorem lift_pure (result : Result) : lift (Input := Input) (Value := Value) (pure result) = pure result := rfl

theorem lift_query (input : Input) (next : Value → OracleComp (Spec Input Value) Result) :
    lift (liftM ((Spec Input Value).query input) >>= next) =
      (liftM ((Mixed Input Value).query (.inr input)) >>= fun value => lift (next value)) := by
  simp only [lift, simulateQ_bind, simulateQ_spec_query, route]
  rfl

theorem run_lift (step : Input → State → Value × State) (client : OracleComp (Spec Input Value) Result) (state : State) :
    run step (lift client) state = pure (observe step client state) := by
  induction client using OracleComp.inductionOn generalizing state with
  | pure result => rfl
  | query_bind input next ih =>
    simp only [lift_query, run_raw, ih, map_pure, observe_query]

variable [Fintype Value]

/-- Stateful observation law for the independently sampled original trees. -/
theorem trees_law (step : Input → State → Value × State)
    (client : OracleComp (Mixed Input Value) Result) (state : State) :
    (fun tree => observe step tree state) <$> PrivateQueryBound.trees client =ᵈ run step client state := by
  induction client using OracleComp.inductionOn generalizing state with
  | pure result => simp
  | query_bind query next ih =>
    cases query with
    | inl coin =>
      simp only [PrivateQueryBound.trees_coin, map_bind, run_coin]
      apply EvalDistEq.bind_right
      intro value
      exact ih value state
    | inr input =>
      simp only [PrivateQueryBound.trees_flat, map_bind, map_pure, run_raw]
      have selected := (PrivateQueryBound.family_read
        (fun value : Value => PrivateQueryBound.trees (next value)) (step input state).1).map
          (fun tree => push ⟨input, (step input state).1⟩ (observe step tree (step input state).2))
      have continued := (ih (step input state).1 (step input state).2).map (push ⟨input, (step input state).1⟩)
      simp only [Functor.map_map] at continued
      simpa only [observe_query, Functor.map_map, Function.comp_def,
        map_eq_bind_pure_comp, bind_assoc, pure_bind] using selected.trans continued

/-- The post-program uses the actual original return and contains no new
private sampling; every state transition and raw receipt is retained. -/
theorem post_law (step : Input → State → Value × State)
    (client : OracleComp (Mixed Input Value) Result) (post : Result → OracleComp (Spec Input Value) Final)
    (state : State) :
    (fun tree => observe step (tree >>= post) state) <$> PrivateQueryBound.trees client =ᵈ
      run step (client >>= fun value => lift (post value)) state := by
  induction client using OracleComp.inductionOn generalizing state with
  | pure result => simp only [PrivateQueryBound.trees_pure, map_pure, pure_bind, run_lift]; rfl
  | query_bind query next ih =>
    cases query with
    | inl coin =>
      simp only [PrivateQueryBound.trees_coin, map_bind, bind_assoc, run_coin]
      apply EvalDistEq.bind_right
      intro value
      exact ih value state
    | inr input =>
      simp only [PrivateQueryBound.trees_flat, map_bind, map_pure, bind_assoc, run_raw]
      have selected := (PrivateQueryBound.family_read
        (fun value : Value => PrivateQueryBound.trees (next value)) (step input state).1).map
          (fun tree => push ⟨input, (step input state).1⟩ (observe step (tree >>= post) (step input state).2))
      have continued := (ih (step input state).1 (step input state).2).map (push ⟨input, (step input state).1⟩)
      simp only [Functor.map_map] at continued
      simpa only [observe_query, Functor.map_map, Function.comp_def,
        map_eq_bind_pure_comp, bind_assoc, pure_bind] using selected.trans continued

/-- No equality of unobserved sampled tree syntax is asserted. The entire
stateful observation distributions agree for every deterministic handler. -/
theorem completed_trees (step : Input → State → Value × State)
    (client : OracleComp (Mixed Input Value) Result) (post : Result → OracleComp (Spec Input Value) Final)
    (state : State) :
    (fun tree => observe step tree state) <$> PrivateQueryBound.trees (client >>= fun value => lift (post value)) =ᵈ
      (fun tree => observe step (tree >>= post) state) <$> PrivateQueryBound.trees client :=
  (trees_law step _ state).trans (post_law step client post state).symm

theorem draw_last {Tree A B C Output : Type} (trees : ProbComp Tree)
    (first : ProbComp A) (second : ProbComp B) (third : ProbComp C) (result : Tree → A → B → C → Output) :
    (do let tree ← trees; let a ← first; let b ← second; let c ← third; pure (result tree a b c)) =ᵈ
      (do let a ← first; let b ← second; let c ← third; let tree ← trees; pure (result tree a b c)) := by
  refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
  apply EvalDistEq.bind_right
  intro a
  refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
  apply EvalDistEq.bind_right
  intro b
  exact EvalDistEq.bind_bind_swap _ _ _

end Generic

section Bytes
open Selection Segwit Transaction TypedHashChain ByteDoubleHash LazyDoubleHash
open ByteOracleDomains CausalByteHistory

variable {bound : Nat} {Original : Type}

noncomputable local instance innerSampler : SampleableType (Middle → Middle) := instSampleableTypePiFintype

def byteStep (enough : 32 ≤ bound) (alpha : Outside32 bound → Middle) (beta : Middle → Middle)
    (flat : Outside32 bound → Middle) (input : Input bound) (cache : Cache (Outside32 bound) Middle) :
    Middle × Cache (Outside32 bound) Middle :=
  (DeferredPrivateTables.answer alpha beta flat (queryEquiv bound enough input)).run cache

/-- The generic observation is the actual raw-byte compiler and stateful
SHA handler, including the complete original byte log and final cache. -/
theorem byte_observe {Result : Type} (enough : 32 ≤ bound) (alpha : Outside32 bound → Middle)
    (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (client : OracleComp (byteSpec bound) Result) (cache : Cache (Outside32 bound) Middle) :
    observe (byteStep enough alpha beta flat) client cache =
      (simulateQ (DeferredPrivateTables.answer alpha beta flat)
        (compile bound enough client.withQueryLog)).run cache := by
  have same : simulateQ (DeferredPrivateTables.answer alpha beta flat)
      (compile bound enough client.withQueryLog) =
      simulateQ (handler (byteStep enough alpha beta flat)) client.withQueryLog := by
    apply QueryImpl.simulateQ_simulateQ_eq_of_apply
    intro input
    simp only [ByteDoubleHash.route, QueryImpl.mk_apply, simulateQ_spec_query]
    rfl
  exact (congrArg (fun computation => computation.run cache) same).symm

/-- Relabeling the same byte log gives the precise observation used by the
accepted-prefix theorem, not a separately generated transcript. -/
theorem split_observe {Result : Type} (enough : 32 ≤ bound) (alpha : Outside32 bound → Middle)
    (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (client : OracleComp (byteSpec bound) Result) (cache : Cache (Outside32 bound) Middle) :
    let result := observe (byteStep enough alpha beta flat) client cache
    ((result.1.1, relabel enough result.1.2), result.2) =
      PrefixCounting.observation alpha beta flat (compile bound enough client) cache := by
  induction client using OracleComp.inductionOn generalizing cache with
  | pure result => rfl
  | query_bind input next ih =>
    simp only [compile, simulateQ_bind, simulateQ_spec_query, ByteDoubleHash.route]
    rw [PrefixCounting.observation_query, observe_query]
    exact congrArg (fun result => ((result.1.1,
      (⟨queryEquiv bound enough input, (byteStep enough alpha beta flat input cache).1⟩ : Sigma (splitSpec bound)) :: result.1.2), result.2))
      (ih (byteStep enough alpha beta flat input cache).1 (byteStep enough alpha beta flat input cache).2)

def post (large : 4000000 ≤ bound) (terminal : Input bound → Terminal)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (coins : UtxoSet) (raw : Original → Bytes) (index : Original → Nat) (value : Original) :
    OracleComp (byteSpec bound) (PrivateRawSpend.Outcome bound raw index coins) :=
  (fun checked => ⟨value, checked⟩) <$>
    RawCheckedMetadata.complete large terminal pool first pub pubFits (raw value) (index value) coins

attribute [local irreducible] RawCheckedMetadata.complete

/-- The deterministic wrapper has exactly one appended completion. -/
theorem complete_suffix (large : 4000000 ≤ bound) (terminal : Input bound → Terminal)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (coins : UtxoSet) (raw : Original → Bytes) (index : Original → Nat)
    (client : OracleComp (byteSpec bound) Original) :
    RawAcceptedPrefix.complete large terminal pool first pub pubFits coins (fun value => ⟨raw value, index value⟩) client =
      (client >>= post large terminal pool first pub pubFits coins raw index) := by
  simp only [RawAcceptedPrefix.complete, WitnessLocality.shaComplete, RawAcceptedPrefix.program,
    bind_assoc, pure_bind, RawAcceptedPrefix.requests]
  apply bind_congr
  intro value
  simp only [post, RawCheckedMetadata.complete, WitnessLocality.shaComplete, map_bind, map_pure]

theorem private_complete (large : 4000000 ≤ bound) (terminal : Input bound → Terminal)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (coins : UtxoSet) (raw : Original → Bytes) (index : Original → Nat)
    (client : OracleComp (unifSpec + byteSpec bound) Original) :
    PrivateRawSpend.complete large terminal pool first pub pubFits coins raw index client =
      (client >>= fun value => lift (post large terminal pool first pub pubFits coins raw index value)) := by
  unfold PrivateRawSpend.complete
  apply bind_congr
  intro value
  simp only [post, lift, PrivateRawSpend.lift, map_eq_bind_pure_comp, Function.comp_def,
    simulateQ_bind, simulateQ_pure]
  rfl

/-- All original client randomness is sampled before the verifier suffix.
The completed result, literal raw transcript and final cache have the same
joint law at every fixed alpha/beta/flat, including failed executions. -/
theorem completed_law (large : 4000000 ≤ bound) (terminal : Input bound → Terminal)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (coins : UtxoSet) (raw : Original → Bytes) (index : Original → Nat)
    (client : OracleComp (unifSpec + byteSpec bound) Original)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (cache : Cache (Outside32 bound) Middle) :
    (fun tree => observe (byteStep (by omega) alpha beta flat) tree cache) <$>
      PrivateQueryBound.trees (PrivateRawSpend.complete large terminal pool first pub pubFits coins raw index client) =ᵈ
    (fun tree => observe (byteStep (by omega) alpha beta flat)
      (RawAcceptedPrefix.complete large terminal pool first pub pubFits coins
        (fun value => ⟨raw value, index value⟩) tree) cache) <$> PrivateQueryBound.trees client := by
  rw [private_complete]
  simpa only [complete_suffix] using completed_trees (byteStep (by omega) alpha beta flat) client
    (post large terminal pool first pub pubFits coins raw index) cache

theorem completed_tree_budget (large : 4000000 ≤ bound) (terminal : Input bound → Terminal)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (coins : UtxoSet) (raw : Original → Bytes) (index : Original → Nat)
    (client : OracleComp (unifSpec + byteSpec bound) Original) (queries : Nat)
    (bounded : IsQueryBoundP client (fun query => query.isRight) queries)
    (tree : OracleComp (byteSpec bound) Original) (sampled : tree ∈ support (PrivateQueryBound.trees client)) :
    IsTotalQueryBound (RawAcceptedPrefix.complete large terminal pool first pub pubFits coins
      (fun value => ⟨raw value, index value⟩) tree) (queries + 80068) :=
  RawAcceptedPrefix.complete_budget large terminal pool first pub pubFits coins _ tree queries
    (PrivateQueryBound.trees_bound client queries bounded tree sampled)

/-- The probability reduction's independent-table game can sample only the
original private trees, then append the exact deterministic raw-spend suffix.
This law preserves full outputs, actual raw logs and failed/good cache flags. -/
theorem independent_law (large : 4000000 ≤ bound) (terminal : Input bound → Terminal)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (coins : UtxoSet) (raw : Original → Bytes) (index : Original → Nat)
    (client : OracleComp (unifSpec + byteSpec bound) Original) :
    PrivateRawReduction.independent (by omega)
      (PrivateRawSpend.complete large terminal pool first pub pubFits coins raw index client) =ᵈ
      (do let tree ← PrivateQueryBound.trees client
          RawTableReduction.independent (by omega)
            (RawAcceptedPrefix.complete large terminal pool first pub pubFits coins
              (fun value => ⟨raw value, index value⟩) tree)) := by
  let original := PrivateQueryBound.trees client
  let completed := PrivateQueryBound.trees
    (PrivateRawSpend.complete large terminal pool first pub pubFits coins raw index client)
  let suffix := RawAcceptedPrefix.complete large terminal pool first pub pubFits coins
    (fun value => ⟨raw value, index value⟩)
  let observed := fun (tree : OracleComp (byteSpec bound) (PrivateRawSpend.Outcome bound raw index coins))
      (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (flat : Outside32 bound → Middle) =>
    (simulateQ (DeferredPrivateTables.answer alpha beta flat)
      (compile bound (by omega) tree.withQueryLog)).run (empty _ _)
  have point (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (flat : Outside32 bound → Middle) :
      (fun tree => observed tree alpha beta flat) <$> completed =ᵈ
        (fun tree => observed (suffix tree) alpha beta flat) <$> original := by
    simpa only [byte_observe] using completed_law large terminal pool first pub pubFits coins raw index client
      alpha beta flat (empty _ _)
  have left := draw_last completed (uniformSample (Outside32 bound → Middle))
    (uniformSample (Middle → Middle)) (uniformSample (Outside32 bound → Middle)) observed
  have right := draw_last original (uniformSample (Outside32 bound → Middle))
    (uniformSample (Middle → Middle)) (uniformSample (Outside32 bound → Middle))
    (fun tree => observed (suffix tree))
  change (do let tree ← completed; let alpha ← uniformSample (Outside32 bound → Middle)
             let beta ← uniformSample (Middle → Middle); let flat ← uniformSample (Outside32 bound → Middle)
             pure (observed tree alpha beta flat)) =ᵈ
    (do let tree ← original; let alpha ← uniformSample (Outside32 bound → Middle)
        let beta ← uniformSample (Middle → Middle); let flat ← uniformSample (Outside32 bound → Middle)
        pure (observed (suffix tree) alpha beta flat))
  refine left.trans (EvalDistEq.trans ?_ right.symm)
  apply EvalDistEq.bind_right
  intro alpha
  apply EvalDistEq.bind_right
  intro beta
  apply EvalDistEq.bind_right
  intro flat
  simpa only [map_eq_bind_pure_comp, Function.comp_def] using point alpha beta flat

end Bytes

end PQSBImprove.Security.BytePrivateCompletion
