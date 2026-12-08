/- The verifier pool may be computed from the original client's actual
returned setup data. It is not fixed before sampling the original SHA table.
The same private client, selected transaction/index, output and raw transcript
are retained; the dynamic verifier suffix still costs at most 80068 raw calls. -/
import PQSBImprove.Security.BytePrivateCompletion

namespace PQSBImprove.Security.DynamicRawSpend
open OracleComp OracleSpec Selection Segwit Transaction TypedHashChain ByteDoubleHash ByteOracleDomains
open scoped ENNReal

variable {bound : Nat} {Value : Type}

abbrev Outcome (bound : Nat) {Value : Type} (raw : Value → Bytes) (index : Value → Nat) (coins : UtxoSet) :=
  PrivateRawSpend.Outcome bound raw index coins

def post (large : 4000000 ≤ bound) (terminal : Input bound → Terminal)
    (pool : Value → Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (coins : UtxoSet) (raw : Value → Bytes) (index : Value → Nat) (value : Value) :
    OracleComp (byteSpec bound) (Outcome bound raw index coins) :=
  (fun checked => ⟨value, checked⟩) <$>
    RawCheckedMetadata.complete large terminal (pool value) first pub pubFits (raw value) (index value) coins

def complete (large : 4000000 ≤ bound) (terminal : Input bound → Terminal)
    (pool : Value → Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (coins : UtxoSet) (raw : Value → Bytes) (index : Value → Nat)
    (client : OracleComp (unifSpec + byteSpec bound) Value) :
    OracleComp (unifSpec + byteSpec bound) (Outcome bound raw index coins) :=
  client >>= fun value => BytePrivateCompletion.lift (post large terminal pool first pub pubFits coins raw index value)

attribute [local irreducible] RawCheckedMetadata.complete

theorem post_budget (large : 4000000 ≤ bound) (terminal : Input bound → Terminal)
    (pool : Value → Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (coins : UtxoSet) (raw : Value → Bytes) (index : Value → Nat) (value : Value) :
    IsTotalQueryBound (post large terminal pool first pub pubFits coins raw index value) 80068 :=
  (isQueryBound_map_iff _ _ _ _ _).mpr
    (RawCheckedMetadata.complete_budget large terminal (pool value) first pub pubFits (raw value) (index value) coins)

theorem complete_budget (large : 4000000 ≤ bound) (terminal : Input bound → Terminal)
    (pool : Value → Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (coins : UtxoSet) (raw : Value → Bytes) (index : Value → Nat)
    (client : OracleComp (unifSpec + byteSpec bound) Value) (queries : Nat)
    (bounded : IsQueryBoundP client (fun query => query.isRight) queries) :
    IsQueryBoundP (complete large terminal pool first pub pubFits coins raw index client)
      (fun query => query.isRight) (queries + 80068) := by
  apply isQueryBoundP_bind bounded
  intro value _
  exact PrivateRawSpend.lift_budget _ 80068 (post_budget large terminal pool first pub pubFits coins raw index value)

theorem complete_eval (large : 4000000 ≤ bound) (tables : FullTables bound)
    (pool : Value → Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (coins : UtxoSet) (raw : Value → Bytes) (index : Value → Nat)
    (client : OracleComp (unifSpec + byteSpec bound) Value) :
    simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn tables.1))
      (complete large tables.2 pool first pub pubFits coins raw index client) =
      (fun value => (⟨value, evalWithAnswerFn (QueryImpl.ofFn tables.1)
        (RawCheckedMetadata.complete large tables.2 (pool value) first pub pubFits (raw value) (index value) coins)⟩ :
          Outcome bound raw index coins)) <$>
        simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn tables.1)) client := by
  unfold complete
  simp only [simulateQ_bind]
  have lifted (value : Value) :
      simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn tables.1))
        (BytePrivateCompletion.lift (post large tables.2 pool first pub pubFits coins raw index value)) =
      pure (evalWithAnswerFn (QueryImpl.ofFn tables.1)
        (post large tables.2 pool first pub pubFits coins raw index value)) :=
    PrivateRawSpend.lift_eval tables.1 _
  rw [map_eq_bind_pure_comp]
  apply bind_congr
  intro value
  rw [lifted]
  simp only [post, evalWithAnswerFn_map, Function.comp_def]

theorem acceptance_law (large : 4000000 ≤ bound) (tables : FullTables bound)
    (pool : Value → Bytecode.CommitmentPool) {first : Nat} (supported : first ∈ [55, 56, 57, 58])
    (pub : Bytes) (pubFits : pub.length ≤ 75) (coins : UtxoSet)
    (raw : Value → Bytes) (index : Value → Nat) (client : OracleComp (unifSpec + byteSpec bound) Value) :
    (fun result : Outcome bound raw index coins => result.2.1) <$>
      simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn tables.1))
        (complete large tables.2 pool first pub pubFits coins raw index client) =
      (fun value => OracleSoundness.verifyGenerated (OraclePrimitives.algorithms tables) (pool value) first pub
        (raw value) (index value) coins) <$>
          simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn tables.1)) client := by
  rw [complete_eval, Functor.map_map]
  apply congrArg (fun test : Value → Bool => test <$> simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn tables.1)) client)
  funext value
  exact (congrArg Prod.fst (RawCheckedMetadata.complete_eval large tables (pool value) first pub pubFits
    (raw value) (index value) coins)).trans
      (RawCheckedMetadata.acceptance_preserved large tables (pool value) supported pub pubFits (raw value) (index value) coins)

/-- The original-table acceptance law computes the pool from the same
original client's returned data, before changing any oracle distribution. -/
theorem observed_acceptance (large : 4000000 ≤ bound) (terminal : Input bound → Terminal)
    (pool : Value → Bytecode.CommitmentPool) {first : Nat} (supported : first ∈ [55, 56, 57, 58])
    (pub : Bytes) (pubFits : pub.length ≤ 75) (coins : UtxoSet)
    (raw : Value → Bytes) (index : Value → Nat) (client : OracleComp (unifSpec + byteSpec bound) Value) :
    (fun result : RawTableReduction.Observation bound (Outcome bound raw index coins) => result.1.2.1) <$>
      PrivateRawReduction.original (complete large terminal pool first pub pubFits coins raw index client) =
      (do let source ← $ᵗ (Input bound → Middle)
          (fun value => OracleSoundness.verifyGenerated (OraclePrimitives.algorithms (source, terminal))
            (pool value) first pub (raw value) (index value) coins) <$>
              simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn source)) client) := by
  have erased := congrArg (Functor.map (fun result : Outcome bound raw index coins => result.2.1))
    (PrivateRawSpend.original_return (complete large terminal pool first pub pubFits coins raw index client))
  simp only [Functor.map_map, map_bind] at erased
  rw [erased]
  apply bind_congr
  intro source
  exact acceptance_law large (source, terminal) pool supported pub pubFits coins raw index client

/-- The generic raw-oracle coupling applies to the dynamic-pool program
itself; it is never invoked after conditioning on an alpha-derived pool. -/
theorem causal_bound (large : 4000000 ≤ bound) (terminal : Input bound → Terminal)
    (pool : Value → Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (coins : UtxoSet) (raw : Value → Bytes) (index : Value → Nat)
    (client : OracleComp (unifSpec + byteSpec bound) Value) (queries : Nat)
    (bounded : IsQueryBoundP client (fun query => query.isRight) queries)
    (event : RawTableReduction.Observation bound (Outcome bound raw index coins) → Prop) :
    Pr{let result ← (PrivateRawReduction.original
      (complete large terminal pool first pub pubFits coins raw index client))}[event result] ≤
      Pr{let result ← (PrivateRawReduction.independent (by omega)
        (complete large terminal pool first pub pubFits coins raw index client))}[
          event result.1 ∧ ¬ CausalBadBound.Bad result.1.2 ∧ result.2.failed = false] +
        RawTableReduction.birthday (queries + 80068) + CausalBadBound.charge bound (queries + 80068) :=
  PrivateRawReduction.causal_bound (by omega) _ (queries + 80068)
    (complete_budget large terminal pool first pub pubFits coins raw index client queries bounded) event

open LazyDoubleHash

noncomputable local instance innerSampler : SampleableType (Middle → Middle) :=
  instSampleableTypePiFintype

/-- The same original private trees are sampled before appending exactly one
result-dependent verifier suffix. The entire byte log and cache are retained. -/
theorem completed_law (large : 4000000 ≤ bound) (terminal : Input bound → Terminal)
    (pool : Value → Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (coins : UtxoSet) (raw : Value → Bytes) (index : Value → Nat)
    (client : OracleComp (unifSpec + byteSpec bound) Value)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (cache : Cache (Outside32 bound) Middle) :
    (fun tree => BytePrivateCompletion.observe (BytePrivateCompletion.byteStep (by omega) alpha beta flat) tree cache) <$>
      PrivateQueryBound.trees (complete large terminal pool first pub pubFits coins raw index client) =ᵈ
    (fun tree => BytePrivateCompletion.observe (BytePrivateCompletion.byteStep (by omega) alpha beta flat)
      (tree >>= post large terminal pool first pub pubFits coins raw index) cache) <$> PrivateQueryBound.trees client :=
  BytePrivateCompletion.completed_trees _ client (post large terminal pool first pub pubFits coins raw index) cache

theorem completed_tree_budget (large : 4000000 ≤ bound) (terminal : Input bound → Terminal)
    (pool : Value → Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (coins : UtxoSet) (raw : Value → Bytes) (index : Value → Nat)
    (client : OracleComp (unifSpec + byteSpec bound) Value) (queries : Nat)
    (bounded : IsQueryBoundP client (fun query => query.isRight) queries)
    (tree : OracleComp (byteSpec bound) Value) (sampled : tree ∈ support (PrivateQueryBound.trees client)) :
    IsTotalQueryBound (tree >>= post large terminal pool first pub pubFits coins raw index) (queries + 80068) := by
  apply isTotalQueryBound_bind (PrivateQueryBound.trees_bound client queries bounded tree sampled)
  intro value
  exact post_budget large terminal pool first pub pubFits coins raw index value

/-- Dynamic setup selection is already part of the original program when
independent alpha/beta/flat sampling is introduced. -/

theorem independent_law (large : 4000000 ≤ bound) (terminal : Input bound → Terminal)
    (pool : Value → Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (coins : UtxoSet) (raw : Value → Bytes) (index : Value → Nat)
    (client : OracleComp (unifSpec + byteSpec bound) Value) :
    PrivateRawReduction.independent (by omega)
      (complete large terminal pool first pub pubFits coins raw index client) =ᵈ
      (do let tree ← PrivateQueryBound.trees client
          RawTableReduction.independent (by omega)
            (tree >>= post large terminal pool first pub pubFits coins raw index)) := by
  let original := PrivateQueryBound.trees client
  let completed := PrivateQueryBound.trees
    (complete large terminal pool first pub pubFits coins raw index client)
  let suffix := fun tree => tree >>= post large terminal pool first pub pubFits coins raw index
  let observed := fun (tree : OracleComp (byteSpec bound) (PrivateRawSpend.Outcome bound raw index coins))
      (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (flat : Outside32 bound → Middle) =>
    (simulateQ (DeferredPrivateTables.answer alpha beta flat)
      (compile bound (by omega) tree.withQueryLog)).run (empty _ _)
  have point (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (flat : Outside32 bound → Middle) :
      (fun tree => observed tree alpha beta flat) <$> completed =ᵈ
        (fun tree => observed (suffix tree) alpha beta flat) <$> original := by
    simpa only [BytePrivateCompletion.byte_observe] using completed_law large terminal pool first pub pubFits coins raw index client
      alpha beta flat (empty _ _)
  have left := BytePrivateCompletion.draw_last completed (uniformSample (Outside32 bound → Middle))
    (uniformSample (Middle → Middle)) (uniformSample (Outside32 bound → Middle)) observed
  have right := BytePrivateCompletion.draw_last original (uniformSample (Outside32 bound → Middle))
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

end PQSBImprove.Security.DynamicRawSpend
