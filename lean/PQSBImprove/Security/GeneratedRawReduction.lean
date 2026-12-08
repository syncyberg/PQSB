/- The public pool is computed by the original 113-query root loader, before
changing the raw SHA distribution. Its actual reply list is retained in the
original return. Sampling original private trees preserves that literal
prefix, and only then may its pool be identified with the alpha-derived
pool. The verifier and one completion are charged in the same experiment.
The internal continuation can serve an honest signer; a public adversary
interface must separately restrict disclosure of its setup arguments. -/
import PQSBImprove.Security.DynamicRawSpend
import PQSBImprove.Security.GeneratedPrivateTrees
import PQSBImprove.Security.GeneratedAcceptedPrefix

namespace PQSBImprove.Security.GeneratedRawReduction
open OracleComp OracleSpec Selection Segwit Transaction Generator
open TypedHashChain ByteDoubleHash ByteOracleDomains LazyDoubleHash DeferredPrivateTables
open BytePrivateCompletion

section Observation
variable {Input Value State Result Final : Type}

theorem observe_bind (step : Input → State → Value × State)
    (client : OracleComp (Spec Input Value) Result) (next : Result → OracleComp (Spec Input Value) Final)
    (state : State) :
    observe step (client >>= next) state =
      let first := observe step client state
      let second := observe step (next first.1.1) first.2
      ((second.1.1, first.1.2 ++ second.1.2), second.2) := by
  induction client using OracleComp.inductionOn generalizing state with
  | pure result => simp only [pure_bind, observe_pure, List.nil_append]
  | query_bind input cont ih =>
    rw [bind_assoc, observe_query, observe_query]
    dsimp only [push]
    rw [ih]
    simp only [List.cons_append]

theorem observe_map (step : Input → State → Value × State) (encode : Result → Final)
    (client : OracleComp (Spec Input Value) Result) (state : State) :
    observe step (encode <$> client) state =
      let result := observe step client state
      ((encode result.1.1, result.1.2), result.2) := by
  rw [map_eq_bind_pure_comp, observe_bind]
  simp only [Function.comp_def, observe_pure, List.append_nil]

theorem tagged_value (step : Input → State → Value × State)
    (initial : OracleComp (Spec Input Value) Result) (next : Result → OracleComp (Spec Input Value) Final)
    (state : State) :
    (observe step (initial >>= fun value => (fun result => (value, result)) <$> next value) state).1.1.1 =
      (observe step initial state).1.1 := by
  rw [observe_bind]
  dsimp only
  rw [observe_map]

theorem observe_bind_congr (step : Input → State → Value × State)
    (client : OracleComp (Spec Input Value) Result) (left right : Result → OracleComp (Spec Input Value) Final)
    (state : State) (same : left (observe step client state).1.1 = right (observe step client state).1.1) :
    observe step (client >>= left) state = observe step (client >>= right) state := by
  rw [observe_bind, observe_bind]
  dsimp only
  rw [same]

theorem observe_erase (step : Input → State → Value × State)
    (client : OracleComp (Spec Input Value) Result) (state : State) :
    ((observe step client state).1.1, (observe step client state).2) =
      (simulateQ (handler step) client).run state := by
  induction client using OracleComp.inductionOn generalizing state with
  | pure result => rfl
  | query_bind input next ih =>
    rw [observe_query]
    simp only [push, simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    exact ih _ _

end Observation

variable {bound : Nat} {Value : Type}

/-- Exactly the original ordered root SHA calls, with no ideal setup input. -/
def client (enough : 60 ≤ bound) (cells : Equiv.Perm KeyMaterial.Cell)
    (offsets : KeyMaterial.Cell → KeyMaterial.Offset)
    (continuation : List Middle → OracleComp (unifSpec + byteSpec bound) Value) :
    OracleComp (unifSpec + byteSpec bound) (List Middle × Value) :=
  lift (GeneratedPool.rawScan (List.ofFn fun i => (GeneratedPool.root enough cells offsets i).val)) >>=
    fun roots => (fun value => (roots, value)) <$> continuation roots

def publicPool (terminal : Input bound → Terminal) (result : List Middle × Value) : Bytecode.CommitmentPool :=
  GeneratedSetup.publicPool (GeneratedRecovered.terminalBytes terminal) result.1

theorem scan_budget (inputs : List (Input bound)) :
    IsTotalQueryBound (GeneratedPool.rawScan inputs) inputs.length := by
  induction inputs with
  | nil => trivial
  | cons input rest ih =>
    rw [GeneratedPool.rawScan, isTotalQueryBound_query_bind_iff]
    refine ⟨by simp, ?_⟩
    intro value
    simp only [List.length_cons, Nat.add_sub_cancel, bind_pure_comp]
    exact (isQueryBound_map_iff _ _ _ _ _).mpr ih

theorem client_budget (enough : 60 ≤ bound) (cells : Equiv.Perm KeyMaterial.Cell)
    (offsets : KeyMaterial.Cell → KeyMaterial.Offset)
    (continuation : List Middle → OracleComp (unifSpec + byteSpec bound) Value)
    (queries : Nat) (bounded : ∀ roots, IsQueryBoundP (continuation roots) (fun query => query.isRight) queries) :
    IsQueryBoundP (client enough cells offsets continuation) (fun query => query.isRight) (113 + queries) := by
  apply isQueryBoundP_bind
    (PrivateRawSpend.lift_budget _ 113 (by
      simpa only [List.length_ofFn] using scan_budget
        (List.ofFn fun i => (GeneratedPool.root enough cells offsets i).val)))
  intro roots _
  exact (isQueryBoundP_map_iff _ _ _).mpr (bounded roots)

theorem scan_eval (inputs : List (Input bound)) (source : Input bound → Middle) :
    evalWithAnswerFn (QueryImpl.ofFn source) (GeneratedPool.rawScan inputs) = inputs.map source := by
  induction inputs with
  | nil => rfl
  | cons input rest ih =>
    simp only [GeneratedPool.rawScan, evalWithAnswerFn_bind, evalWithAnswerFn_liftM_query,
      QueryImpl.ofFn_apply, evalWithAnswerFn_pure, ih, List.map_cons]

/-- On the original raw table the generated pool is the reference pool for
that very table. This statement precedes independent alpha/beta/flat sampling. -/
theorem source_pool (enough : 60 ≤ bound) (cells : Equiv.Perm KeyMaterial.Cell)
    (offsets : KeyMaterial.Cell → KeyMaterial.Offset) (source : Input bound → Middle)
    (terminal : Input bound → Terminal) :
    GeneratedSetup.publicPool (GeneratedRecovered.terminalBytes terminal)
      ((List.ofFn fun i => (GeneratedPool.root enough cells offsets i).val).map source) =
    referencePool (OraclePrimitives.algorithms (source, terminal)).scriptHash (ReferenceKeys.references cells offsets) := by
  rw [List.map_ofFn, GeneratedSetup.publicPool_ofFn, GeneratedRecovered.algorithms_eq]
  funext index
  change GeneratedRecovered.terminalBytes terminal (List.ofFn (source (GeneratedPool.root enough cells offsets index).val)) =
    GeneratedRecovered.terminalBytes terminal
      (List.ofFn ((CompletionExecution.algorithms source _).sha256 (ReferenceKeys.references cells offsets index).bytes))
  rw [← GeneratedPool.root_bytes enough cells offsets index, ← CompletionExecution.algorithms_source]

/-- The full original private run retains the actual loaded answer list. -/
theorem client_eval (enough : 60 ≤ bound) (cells : Equiv.Perm KeyMaterial.Cell)
    (offsets : KeyMaterial.Cell → KeyMaterial.Offset) (source : Input bound → Middle)
    (continuation : List Middle → OracleComp (unifSpec + byteSpec bound) Value) :
    simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn source)) (client enough cells offsets continuation) =
      let roots := (List.ofFn fun i => (GeneratedPool.root enough cells offsets i).val).map source
      (fun value => (roots, value)) <$> simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn source)) (continuation roots) := by
  unfold client
  have lifted (program : OracleComp (byteSpec bound) (List Middle)) :
      simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn source)) (lift program) =
        pure (evalWithAnswerFn (QueryImpl.ofFn source) program) := PrivateRawSpend.lift_eval source program
  rw [simulateQ_bind, lifted, scan_eval, pure_bind, simulateQ_map]

/-- The original acceptance law uses the pool obtained from its actual setup
queries. No alpha-conditioned fixed-pool security statement is substituted. -/
theorem original_acceptance (large : 4000000 ≤ bound) (cells : Equiv.Perm KeyMaterial.Cell)
    (offsets : KeyMaterial.Cell → KeyMaterial.Offset) (terminal : Input bound → Terminal)
    {first : Nat} (supported : first ∈ [55, 56, 57, 58]) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (coins : UtxoSet) (raw : Value → Bytes) (index : Value → Nat)
    (continuation : List Middle → OracleComp (unifSpec + byteSpec bound) Value) :
    (fun result : RawTableReduction.Observation bound
      (DynamicRawSpend.Outcome bound (fun value : List Middle × Value => raw value.2) (fun value => index value.2) coins) =>
        result.1.2.1) <$>
      PrivateRawReduction.original (DynamicRawSpend.complete large terminal (publicPool terminal) first pub pubFits coins
        (fun value => raw value.2) (fun value => index value.2) (client (by omega) cells offsets continuation)) =
      (do let source ← $ᵗ (Input bound → Middle)
          let roots := (List.ofFn fun i => (GeneratedPool.root (by omega : 60 ≤ bound) cells offsets i).val).map source
          (fun value => OracleSoundness.verifyGenerated (OraclePrimitives.algorithms (source, terminal))
            (referencePool (OraclePrimitives.algorithms (source, terminal)).scriptHash
              (ReferenceKeys.references cells offsets)) first pub (raw value) (index value) coins) <$>
                simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn source)) (continuation roots)) := by
  rw [DynamicRawSpend.observed_acceptance large terminal _ supported]
  apply bind_congr
  intro source
  rw [client_eval, Functor.map_map]
  simp only [publicPool, source_pool]


/-- The actual first-layer scan returns alpha at precisely its queried
addresses, even if a collision later marks the execution as failed. -/
theorem scan_values (enough : 32 ≤ bound) (inputs : List (Outside32 bound))
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (flat : Outside32 bound → Middle) :
    (observe (byteStep enough alpha beta flat) (GeneratedPool.rawScan (inputs.map Subtype.val)) (empty _ _)).1.1 =
      inputs.map alpha := by
  have erased := congrArg Prod.fst (observe_erase (byteStep enough alpha beta flat)
    (GeneratedPool.rawScan (inputs.map Subtype.val)) (empty _ _))
  have route (program : OracleComp (byteSpec bound) (List Middle)) :
      simulateQ (handler (byteStep enough alpha beta flat)) program =
        simulateQ (answer alpha beta flat) (compile bound enough program) := by
    symm
    apply QueryImpl.simulateQ_simulateQ_eq_of_apply
    intro input
    simp only [ByteDoubleHash.route, QueryImpl.mk_apply, simulateQ_spec_query]
    rfl
  rw [route, GeneratedPool.compile_rawScan] at erased
  exact erased.trans (GeneratedPool.values alpha beta flat inputs _ (consistent_empty alpha beta flat))

/-- Every supported original private tree retains the actual generated
prefix and the exact returned root list used by its dynamic verifier. -/
theorem tree_factor (enough : 60 ≤ bound) (cells : Equiv.Perm KeyMaterial.Cell)
    (offsets : KeyMaterial.Cell → KeyMaterial.Offset)
    (continuation : List Middle → OracleComp (unifSpec + byteSpec bound) Value)
    (tree : OracleComp (byteSpec bound) (List Middle × Value))
    (sampled : tree ∈ support (PrivateQueryBound.trees (client enough cells offsets continuation))) :
    ∃ next : List Middle → OracleComp (byteSpec bound) Value,
      tree = GeneratedRecovered.client enough cells offsets
        (fun roots => (fun value => (roots, value)) <$> next roots) :=
  GeneratedPrivateTrees.generated_tagged enough cells offsets continuation tree sampled

attribute [local irreducible] GeneratedPool.rawScan GeneratedPool.root observe

/-- Root provenance is derived from the whole generated tree's actual
execution, not from independently supplied setup metadata. -/
theorem returned_roots (enough : 60 ≤ bound) (cells : Equiv.Perm KeyMaterial.Cell)
    (offsets : KeyMaterial.Cell → KeyMaterial.Offset)
    (next : List Middle → OracleComp (byteSpec bound) Value)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (flat : Outside32 bound → Middle) :
    (observe (byteStep (by omega) alpha beta flat)
      (GeneratedRecovered.client enough cells offsets (fun roots => (fun value => (roots, value)) <$> next roots))
      (empty _ _)).1.1.1 = List.ofFn (GeneratedPool.tags enough cells offsets alpha) := by
  have tagged := tagged_value (byteStep (by omega : 32 ≤ bound) alpha beta flat)
    (GeneratedPool.rawScan (List.ofFn fun i => (GeneratedPool.root enough cells offsets i).val)) next (empty _ _)
  have scanned := scan_values (by omega : 32 ≤ bound) (List.ofFn (GeneratedPool.root enough cells offsets)) alpha beta flat
  simp only [List.map_ofFn, Function.comp_def] at scanned
  exact tagged.trans scanned

attribute [local irreducible] RawCheckedMetadata.complete GeneratedRecovered.client
  RawAcceptedPrefix.complete RawAcceptedPrefix.observation

/-- Only after executing the same original root prefix may its dynamic
suffix be replaced by the alpha-derived fixed pool. This is equality of the
full result, literal byte log and final cache, including failed runs. -/
theorem dynamic_fixed (large : 4000000 ≤ bound) (terminal : Input bound → Terminal)
    (cells : Equiv.Perm KeyMaterial.Cell) (offsets : KeyMaterial.Cell → KeyMaterial.Offset)
    (first : Nat) (pub : Bytes) (pubFits : pub.length ≤ 75) (coins : UtxoSet)
    (raw : Value → Bytes) (index : Value → Nat)
    (next : List Middle → OracleComp (byteSpec bound) Value)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (flat : Outside32 bound → Middle) :
    let tree := GeneratedRecovered.client (by omega) cells offsets (fun roots => (fun value => (roots, value)) <$> next roots)
    observe (byteStep (by omega) alpha beta flat)
      (tree >>= DynamicRawSpend.post large terminal (publicPool terminal) first pub pubFits coins
        (fun value => raw value.2) (fun value => index value.2)) (empty _ _) =
    observe (byteStep (by omega) alpha beta flat)
      (RawAcceptedPrefix.complete large terminal
        (GeneratedPool.pool (by omega) cells offsets alpha (GeneratedRecovered.terminalBytes terminal))
        first pub pubFits coins (fun value : List Middle × Value => ⟨raw value.2, index value.2⟩) tree) (empty _ _) := by
  dsimp only
  rw [BytePrivateCompletion.complete_suffix]
  apply observe_bind_congr
  have roots := returned_roots (by omega : 60 ≤ bound) cells offsets next alpha beta flat
  have poolSame : publicPool terminal
      (observe (byteStep (by omega) alpha beta flat)
        (GeneratedRecovered.client (by omega) cells offsets (fun roots => (fun value => (roots, value)) <$> next roots))
        (empty _ _)).1.1 =
      GeneratedPool.pool (by omega) cells offsets alpha (GeneratedRecovered.terminalBytes terminal) := by
    unfold publicPool
    rw [roots, GeneratedSetup.publicPool_ofFn]
    rfl
  simp only [DynamicRawSpend.post, BytePrivateCompletion.post, poolSame]


noncomputable local instance innerSampler : SampleableType (Middle → Middle) :=
  instSampleableTypePiFintype

/-- This experiment is introduced only by the joint dynamic-program law.
Original private trees precede independently sampled oracle tables; the
alpha-derived pool is justified by their actual generated setup prefix. -/
noncomputable def independent (large : 4000000 ≤ bound) (terminal : Input bound → Terminal)
    (cells : Equiv.Perm KeyMaterial.Cell) (offsets : KeyMaterial.Cell → KeyMaterial.Offset)
    (first : Nat) (pub : Bytes) (pubFits : pub.length ≤ 75) (coins : UtxoSet)
    (raw : Value → Bytes) (index : Value → Nat)
    (continuation : List Middle → OracleComp (unifSpec + byteSpec bound) Value) := do
  let tree ← PrivateQueryBound.trees (client (by omega : 60 ≤ bound) cells offsets continuation)
  let alpha ← $ᵗ (Outside32 bound → Middle)
  let beta ← $ᵗ (Middle → Middle)
  let flat ← $ᵗ (Outside32 bound → Middle)
  pure (observe (byteStep (by omega) alpha beta flat)
    (RawAcceptedPrefix.complete large terminal
      (GeneratedPool.pool (by omega) cells offsets alpha (GeneratedRecovered.terminalBytes terminal))
      first pub pubFits coins (fun value : List Middle × Value => ⟨raw value.2, index value.2⟩) tree) (empty _ _))

/-- Exact joint law for the dynamically generated original pool. No setup,
source-interpretation, accepted trace or good-run hypothesis is supplied. -/
theorem independent_law (large : 4000000 ≤ bound) (terminal : Input bound → Terminal)
    (cells : Equiv.Perm KeyMaterial.Cell) (offsets : KeyMaterial.Cell → KeyMaterial.Offset)
    (first : Nat) (pub : Bytes) (pubFits : pub.length ≤ 75) (coins : UtxoSet)
    (raw : Value → Bytes) (index : Value → Nat)
    (continuation : List Middle → OracleComp (unifSpec + byteSpec bound) Value) :
    PrivateRawReduction.independent (by omega)
      (DynamicRawSpend.complete large terminal (publicPool terminal) first pub pubFits coins
        (fun value => raw value.2) (fun value => index value.2) (client (by omega) cells offsets continuation)) =ᵈ
      independent large terminal cells offsets first pub pubFits coins raw index continuation := by
  refine (DynamicRawSpend.independent_law large terminal (publicPool terminal) first pub pubFits coins
    (fun value => raw value.2) (fun value => index value.2) (client (by omega) cells offsets continuation)).trans ?_
  unfold independent
  apply EvalDistEq.bind_congr_of_support
  intro tree sampled
  obtain ⟨next, treeEq⟩ := tree_factor (by omega) cells offsets continuation tree sampled
  unfold RawTableReduction.independent
  apply EvalDistEq.bind_right
  intro alpha
  apply EvalDistEq.bind_right
  intro beta
  apply EvalDistEq.bind_right
  intro flat
  rw [treeEq]
  have same := dynamic_fixed large terminal cells offsets first pub pubFits coins raw index next alpha beta flat
  rw [← byte_observe, same]

/-- The complete original generated/private raw event transfers with the
actual 113 setup calls, original client budget and one 80068-call suffix.
Causal exceptions and simulator failure are charged before conditioning on
any generated public pool. Full original results and raw logs remain. -/
theorem causal_bound (large : 4000000 ≤ bound) (terminal : Input bound → Terminal)
    (cells : Equiv.Perm KeyMaterial.Cell) (offsets : KeyMaterial.Cell → KeyMaterial.Offset)
    (first : Nat) (pub : Bytes) (pubFits : pub.length ≤ 75) (coins : UtxoSet)
    (raw : Value → Bytes) (index : Value → Nat)
    (continuation : List Middle → OracleComp (unifSpec + byteSpec bound) Value)
    (queries : Nat) (bounded : ∀ roots, IsQueryBoundP (continuation roots) (fun query => query.isRight) queries)
    (event : RawTableReduction.Observation bound
      (DynamicRawSpend.Outcome bound (fun value : List Middle × Value => raw value.2) (fun value => index value.2) coins) → Prop) :
    Pr{let result ← (PrivateRawReduction.original
      (DynamicRawSpend.complete large terminal (publicPool terminal) first pub pubFits coins
        (fun value => raw value.2) (fun value => index value.2) (client (by omega) cells offsets continuation)))}[event result] ≤
      Pr{let result ← independent large terminal cells offsets first pub pubFits coins raw index continuation}[
        event result.1 ∧ ¬ CausalBadBound.Bad result.1.2 ∧ result.2.failed = false] +
      RawTableReduction.birthday (113 + queries + 80068) + CausalBadBound.charge bound (113 + queries + 80068) := by
  have reduced := DynamicRawSpend.causal_bound large terminal (publicPool terminal) first pub pubFits coins
    (fun value => raw value.2) (fun value => index value.2) (client (by omega) cells offsets continuation)
    (113 + queries) (client_budget (by omega) cells offsets continuation queries bounded) event
  have law := (independent_law large terminal cells offsets first pub pubFits coins raw index continuation).prEvent_eq
    (fun result => event result.1 ∧ ¬ CausalBadBound.Bad result.1.2 ∧ result.2.failed = false)
  rw [law] at reduced
  exact reduced


/-- The same supported original private tree discharges generated setup,
recovered reference-pool equality, valid trace, metadata interpretation and
completion existence. All raw/commitment collision branches remain explicit. -/
theorem recovered (large : 4000000 ≤ bound) (terminal : Input bound → Terminal)
    (cells : Equiv.Perm KeyMaterial.Cell) (offsets : KeyMaterial.Cell → KeyMaterial.Offset)
    {first : Nat} (supported : first ∈ [55, 56, 57, 58]) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (coins : UtxoSet) (raw : Value → Bytes) (index : Value → Nat)
    (continuation : List Middle → OracleComp (unifSpec + byteSpec bound) Value)
    (tree : OracleComp (byteSpec bound) (List Middle × Value))
    (sampled : tree ∈ support (PrivateQueryBound.trees (client (by omega) cells offsets continuation)))
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (flat : Outside32 bound → Middle) :
    let pool := GeneratedPool.pool (by omega) cells offsets alpha (GeneratedRecovered.terminalBytes terminal)
    let candidate := fun value : List Middle × Value => (⟨raw value.2, index value.2⟩ : RawAcceptedPrefix.Candidate)
    let result := RawAcceptedPrefix.observation large terminal pool first pub pubFits coins candidate tree alpha beta flat
    let tables : FullTables bound := (CompletionExecution.byteSource (by omega) result.2, terminal)
    result.2.failed = false → result.1.1.2.1 = true →
      RawCollisionBound.Collision (CausalByteHistory.unlabel (by omega) result.1.2) ∨
        ∃ proof : RawAcceptedPrefix.Evidence tables (ReferenceKeys.references cells offsets) first pub coins candidate result.1.1,
          proof.Outcome large tables (ReferenceKeys.references cells offsets) pool supported pub pubFits coins candidate tree
            alpha beta flat result.1.1 := by
  obtain ⟨next, treeEq⟩ := tree_factor (by omega) cells offsets continuation tree sampled
  rw [treeEq]
  exact GeneratedAcceptedPrefix.recovered large terminal cells offsets supported pub pubFits coins
    (fun value => ⟨raw value.2, index value.2⟩) (fun roots => (fun value => (roots, value)) <$> next roots) alpha beta flat

/-- The independent experiment's literal byte log is the same log used by
accepted-prefix recovery. This version needs no separately supplied complete
execution, recovered table, public-pool equality, trace or metadata. -/
theorem byte_recovered (large : 4000000 ≤ bound) (terminal : Input bound → Terminal)
    (cells : Equiv.Perm KeyMaterial.Cell) (offsets : KeyMaterial.Cell → KeyMaterial.Offset)
    {first : Nat} (supported : first ∈ [55, 56, 57, 58]) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (coins : UtxoSet) (raw : Value → Bytes) (index : Value → Nat)
    (continuation : List Middle → OracleComp (unifSpec + byteSpec bound) Value)
    (tree : OracleComp (byteSpec bound) (List Middle × Value))
    (sampled : tree ∈ support (PrivateQueryBound.trees (client (by omega) cells offsets continuation)))
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (flat : Outside32 bound → Middle) :
    let pool := GeneratedPool.pool (by omega) cells offsets alpha (GeneratedRecovered.terminalBytes terminal)
    let candidate := fun value : List Middle × Value => (⟨raw value.2, index value.2⟩ : RawAcceptedPrefix.Candidate)
    let result := observe (byteStep (by omega) alpha beta flat)
      (RawAcceptedPrefix.complete large terminal pool first pub pubFits coins candidate tree) (empty _ _)
    let tables : FullTables bound := (CompletionExecution.byteSource (by omega) result.2, terminal)
    result.2.failed = false → result.1.1.2.1 = true →
      RawCollisionBound.Collision result.1.2 ∨
        ∃ proof : RawAcceptedPrefix.Evidence tables (ReferenceKeys.references cells offsets) first pub coins candidate result.1.1,
          proof.Outcome large tables (ReferenceKeys.references cells offsets) pool supported pub pubFits coins candidate tree
            alpha beta flat result.1.1 := by
  have transfer := recovered large terminal cells offsets supported pub pubFits coins raw index continuation tree sampled alpha beta flat
  dsimp only at transfer ⊢
  have same := split_observe (by omega : 32 ≤ bound) alpha beta flat
    (RawAcceptedPrefix.complete large terminal
      (GeneratedPool.pool (by omega) cells offsets alpha (GeneratedRecovered.terminalBytes terminal))
      first pub pubFits coins (fun value : List Middle × Value => ⟨raw value.2, index value.2⟩) tree) (empty _ _)
  rw [RawAcceptedPrefix.observation] at transfer
  rw [← same] at transfer
  simpa only [CausalByteHistory.unlabel_relabel] using transfer

end PQSBImprove.Security.GeneratedRawReduction
