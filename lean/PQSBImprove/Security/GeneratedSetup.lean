/- The honest key-loading prefix and the adaptive continuation share one
raw SHA execution. Independent private tables are sampled before deriving
the public pool; a later canonical partition may therefore depend on that
pool without conditioning the flat challenge table. Original private coins,
raw observations, final cache, and failed runs remain in the experiment.
This is an ideal-oracle law, not a claim about native SHA or key randomness. -/
import PQSBImprove.Security.GeneratedPool
import PQSBImprove.Security.ConditionedFlat

set_option maxRecDepth 4096

namespace PQSBImprove.Security.GeneratedSetup
open OracleComp OracleSpec LazyDoubleHash LazyDoubleHashFlat DeferredPrivateTables

section Factor
variable {Outer Middle Result : Type} [DecidableEq Outer] [DecidableEq Middle]
  [Fintype Outer] [Fintype Middle] [SampleableType Middle]

/-- The actual mixed execution factors into independent alpha, beta and
flat tables. Result may include the original complete coin/raw transcript. -/
theorem mixed_all_tables_law (client : OracleComp (unifSpec + spec Outer Middle) Result) :
    (simulateQ (withCoins ideal) client).run (empty Outer Middle) =ᵈ
      (do let alpha ← $ᵗ (Outer → Middle)
          let beta ← $ᵗ (Middle → Middle)
          let flat ← $ᵗ (Outer → Middle)
          (simulateQ (withCoins (tableAnswer alpha beta flat)) client).run (empty Outer Middle)) := by
  have deterministic (tree : OracleComp (spec Outer Middle) Result) :
      (simulateQ ideal tree).run (empty Outer Middle) =ᵈ
        (do let flat ← $ᵗ (Outer → Middle)
            let alpha ← $ᵗ (Outer → Middle)
            let beta ← $ᵗ (Middle → Middle)
            (simulateQ (tableAnswer alpha beta flat) tree).run (empty Outer Middle)) := by
    refine (uniform_flat_law tree).trans ?_
    apply EvalDistEq.bind_right
    intro flat
    rw [LazyDoubleHashFlat.program, FlatAgreement.fixed_run]
    simpa only [tableAnswer_run] using tables_law flat tree
  have all := (trees_state_law ideal client (empty Outer Middle)).symm.trans
    (EvalDistEq.bind_right (PrivateQueryBound.trees client) deterministic)
  have flatFirst : (simulateQ (withCoins ideal) client).run (empty Outer Middle) =ᵈ
      (do let flat ← $ᵗ (Outer → Middle)
          let alpha ← $ᵗ (Outer → Middle)
          let beta ← $ᵗ (Middle → Middle)
          (simulateQ (withCoins (tableAnswer alpha beta flat)) client).run (empty Outer Middle)) := by
    refine all.trans ?_
    refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
    apply EvalDistEq.bind_right
    intro flat
    refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
    apply EvalDistEq.bind_right
    intro alpha
    refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
    apply EvalDistEq.bind_right
    intro beta
    exact trees_state_law (tableAnswer alpha beta flat) client (empty Outer Middle)
  refine flatFirst.trans ?_
  refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
  apply EvalDistEq.bind_right
  intro alpha
  exact EvalDistEq.bind_bind_swap _ _ _

end Factor

section Loading
variable {Outer Middle Result : Type} [DecidableEq Outer] [DecidableEq Middle]

def load : List Outer → OracleComp (unifSpec + spec Outer Middle) (List Middle)
  | [] => pure []
  | input :: rest => do
      let value ← (unifSpec + spec Outer Middle).query (.inr (.inl input))
      let values ← load rest
      pure (value :: values)

/-- The source key loader executes precisely the ordered first-layer
queries, with repeated accesses preserved by the same cache. -/
theorem load_run (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (inputs : List Outer) (cache : Cache Outer Middle) :
    (simulateQ (withCoins (tableAnswer alpha beta flat)) (load inputs)).run cache =
      pure (GeneratedPool.run alpha beta flat inputs cache) := by
  induction inputs generalizing cache with
  | nil => rfl
  | cons input rest ih =>
    rw [GeneratedPool.run_cons]
    simp only [load, simulateQ_bind, simulateQ_spec_query, simulateQ_pure, StateT.run_bind,
      StateT.run_pure]
    change (do
      let step ← pure ((answer alpha beta flat (.inl input)).run cache)
      let tail ← (simulateQ (withCoins (tableAnswer alpha beta flat)) (load rest)).run step.2
      pure (step.1 :: tail.1, tail.2)) = _
    rw [pure_bind, ih, pure_bind]

def setup (inputs : List Outer)
    (continuation : List Middle → OracleComp (unifSpec + spec Outer Middle) Result) :
    OracleComp (unifSpec + spec Outer Middle) (List Middle × Result) := do
  let values ← load inputs
  let result ← continuation values
  pure (values, result)

/-- Setup-derived values and the cache from their actual reads feed the
same adaptive continuation. The continuation cannot see alpha directly. -/
theorem setup_run (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (inputs : List Outer)
    (continuation : List Middle → OracleComp (unifSpec + spec Outer Middle) Result) :
    (simulateQ (withCoins (tableAnswer alpha beta flat)) (setup inputs continuation)).run
        (empty Outer Middle) =
      (fun result => ((inputs.map alpha, result.1), result.2)) <$>
        (simulateQ (withCoins (tableAnswer alpha beta flat)) (continuation (inputs.map alpha))).run
          (GeneratedPool.run alpha beta flat inputs (empty Outer Middle)).2 := by
  simp only [setup, simulateQ_bind, StateT.run_bind, load_run, pure_bind, simulateQ_pure,
    StateT.run_pure]
  rw [GeneratedPool.values alpha beta flat inputs _ (consistent_empty alpha beta flat)]
  rw [map_eq_bind_pure_comp]
  rfl

def initialCache [Inhabited Middle] (alpha : Outer → Middle) (inputs : List Outer) :
    Cache Outer Middle :=
  (GeneratedPool.run alpha (fun _ => default) (fun _ => default) inputs (empty _ _)).2

/-- Decode the actual loaded list before entering a continuation. All
rewrites are proved at abstract list and state types, without evaluating
the concrete generated-root byte serializer during kernel conversion. -/
theorem setup_decoded_run [Inhabited Middle] {Tags Pool : Type}
    (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (inputs : List Outer) (values : List Middle) (valuesEq : inputs.map alpha = values)
    (decode : List Middle → Tags) (tags : Tags) (decoded : decode values = tags)
    (commit : Tags → Pool)
    (continuation : Tags → Pool → OracleComp (unifSpec + spec Outer Middle) Result) :
    (simulateQ (withCoins (tableAnswer alpha beta flat))
      (setup inputs (fun values => continuation (decode values) (commit (decode values))))).run
        (empty _ _) =
      (fun result => ((values, result.1), result.2)) <$>
        (simulateQ (withCoins (tableAnswer alpha beta flat)) (continuation tags (commit tags))).run
          (initialCache alpha inputs) := by
  rw [setup_run, valuesEq, decoded]
  have cacheEq : (GeneratedPool.run alpha beta flat inputs (empty _ _)).2 = initialCache alpha inputs :=
    congrArg Prod.snd (GeneratedPool.independent alpha beta (fun _ => default) flat (fun _ => default)
      inputs (empty _ _))
  rw [cacheEq]

end Loading

section Concrete
open Selection Segwit TypedHashChain ByteDoubleHash Generator Sighash.CanonicalFields
open Curve.DigestSampling

attribute [local irreducible] GeneratedPool.run GeneratedPool.root ReferenceKeys.references setup load

noncomputable local instance innerTableSampler : SampleableType (Middle → Middle) :=
  instSampleableTypePiFintype

def tagValues (values : List Middle) : Fin 113 → Middle :=
  fun index => values[index.val]?.getD default

theorem list_ofFn_getD {Value : Type} [Inhabited Value] {count : Nat}
    (values : Fin count → Value) (index : Fin count) :
    (List.ofFn values)[index.val]?.getD default = values index := by
  simp [index.isLt]

@[simp] theorem tagValues_ofFn (values : Fin 113 → Middle) :
    tagValues (List.ofFn values) = values :=
  funext (list_ofFn_getD values)

def publicPool (ripemd : Bytes → Fin 20 → UInt8) (values : List Middle) : Bytecode.CommitmentPool :=
  fun index => ripemd (List.ofFn (tagValues values index))

theorem publicPool_ofFn (ripemd : Bytes → Fin 20 → UInt8) (values : Fin 113 → Middle) :
    publicPool ripemd (List.ofFn values) = fun index => ripemd (List.ofFn (values index)) := by
  unfold publicPool
  rw [tagValues_ofFn]

/-- The complete internal client begins with the actual generated-root
reads and receives their tags and public commitments. A protocol game must
restrict its adversary subcontinuation to the public pool and legal replies;
this internal interface is also used by the honest signer. -/
def generated {bound : Nat} {Result : Type} (enough : 60 ≤ bound)
    (cells : Equiv.Perm KeyMaterial.Cell) (offsets : KeyMaterial.Cell → KeyMaterial.Offset)
    (ripemd : Bytes → Fin 20 → UInt8)
    (continuation : (Fin 113 → Middle) → Bytecode.CommitmentPool →
      OracleComp (unifSpec + splitSpec bound) Result) :=
  setup (List.ofFn (GeneratedPool.root enough cells offsets))
    (fun values => continuation (tagValues values) (publicPool ripemd values))

def keyCache {bound : Nat} (enough : 60 ≤ bound)
    (cells : Equiv.Perm KeyMaterial.Cell) (offsets : KeyMaterial.Cell → KeyMaterial.Offset)
    (alpha : Outside32 bound → Middle) : Cache (Outside32 bound) Middle :=
  initialCache alpha (List.ofFn (GeneratedPool.root enough cells offsets))

/-- Neither beta nor any flat cell enters the setup values or boundary
cache. Subsequent queries continue from that actual, possibly failed cache. -/
theorem generated_run {bound : Nat} {Result : Type} (enough : 60 ≤ bound)
    (cells : Equiv.Perm KeyMaterial.Cell) (offsets : KeyMaterial.Cell → KeyMaterial.Offset)
    (ripemd : Bytes → Fin 20 → UInt8)
    (continuation : (Fin 113 → Middle) → Bytecode.CommitmentPool →
      OracleComp (unifSpec + splitSpec bound) Result)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (flat : Outside32 bound → Middle) :
    (simulateQ (withCoins (tableAnswer alpha beta flat))
      (generated enough cells offsets ripemd continuation)).run (empty _ _) =
      (fun result => ((List.ofFn (GeneratedPool.tags enough cells offsets alpha), result.1), result.2)) <$>
        (simulateQ (withCoins (tableAnswer alpha beta flat))
          (continuation (GeneratedPool.tags enough cells offsets alpha)
            (GeneratedPool.pool enough cells offsets alpha ripemd))).run
          (keyCache enough cells offsets alpha) := by
  have valuesEq : (List.ofFn (GeneratedPool.root enough cells offsets)).map alpha =
      List.ofFn (GeneratedPool.tags enough cells offsets alpha) := by
    rw [List.map_ofFn]
    rfl
  exact setup_decoded_run alpha beta flat (List.ofFn (GeneratedPool.root enough cells offsets))
    (List.ofFn (GeneratedPool.tags enough cells offsets alpha)) valuesEq tagValues
    (GeneratedPool.tags enough cells offsets alpha) (tagValues_ofFn _)
    (fun tags index => ripemd (List.ofFn (tags index))) continuation

/-- Deriving the partition from actual alpha-derived public commitments
preserves the entire experiment. The flat table is still uniform after
alpha/beta and the generated pool are fixed; no full physical SHA table is
fixed independently of the canonical challenge. The client may be fully
instrumented with its original private-coin and raw-query log. -/
theorem partition_law {bound : Nat} {Result : Type} (enough : 60 ≤ bound)
    (cells : Equiv.Perm KeyMaterial.Cell) (offsets : KeyMaterial.Cell → KeyMaterial.Offset)
    (ripemd : Bytes → Fin 20 → UInt8) (first : Nat) (pub : Bytes)
    (fits : ∀ alpha, blockBound (GeneratedPool.pool enough cells offsets alpha ripemd) first pub ≤ bound)
    (client : OracleComp (unifSpec + splitSpec bound) Result) :
    (simulateQ (withCoins ideal) client).run
      (empty (Outside32 bound) Middle) =ᵈ
      (do let alpha ← $ᵗ (Outside32 bound → Middle)
          let beta ← $ᵗ (Middle → Middle)
          let outside ← $ᵗ (CanonicalBlocks.Other bound
            (GeneratedPool.pool enough cells offsets alpha ripemd) first pub (fits alpha) → Word)
          let answers ← $ᵗ (AdaptiveBlocks.Answers Fields)
          simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn answers))
            (ConditionedFlat.canonical bound (GeneratedPool.pool enough cells offsets alpha ripemd)
              first pub (fits alpha) alpha beta outside
              client)) := by
  refine (mixed_all_tables_law client).trans ?_
  exact EvalDistEq.bind_right ($ᵗ (Outside32 bound → Middle)) fun alpha =>
    EvalDistEq.bind_right ($ᵗ (Middle → Middle)) fun beta =>
      ConditionedFlat.canonical_uniform_law bound (GeneratedPool.pool enough cells offsets alpha ripemd)
        first pub (fits alpha) alpha beta client

/-- The concrete generated loader and its continuation have this same
pool-dependent partition law. Its actual tags, pool and cache are supplied
by generated_run; no secret tag is thereby made public to an adversary. -/
theorem generated_partition_law {bound : Nat} {Result : Type} (enough : 60 ≤ bound)
    (cells : Equiv.Perm KeyMaterial.Cell) (offsets : KeyMaterial.Cell → KeyMaterial.Offset)
    (ripemd : Bytes → Fin 20 → UInt8) (first : Nat) (pub : Bytes)
    (fits : ∀ alpha, blockBound (GeneratedPool.pool enough cells offsets alpha ripemd) first pub ≤ bound)
    (continuation : (Fin 113 → Middle) → Bytecode.CommitmentPool →
      OracleComp (unifSpec + splitSpec bound) Result) :
    (simulateQ (withCoins ideal) (generated enough cells offsets ripemd continuation)).run
      (empty (Outside32 bound) Middle) =ᵈ
      (do let alpha ← $ᵗ (Outside32 bound → Middle)
          let beta ← $ᵗ (Middle → Middle)
          let outside ← $ᵗ (CanonicalBlocks.Other bound
            (GeneratedPool.pool enough cells offsets alpha ripemd) first pub (fits alpha) → Word)
          let answers ← $ᵗ (AdaptiveBlocks.Answers Fields)
          simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn answers))
            (ConditionedFlat.canonical bound (GeneratedPool.pool enough cells offsets alpha ripemd)
              first pub (fits alpha) alpha beta outside
              (generated enough cells offsets ripemd continuation))) :=
  partition_law enough cells offsets ripemd first pub fits
    (generated enough cells offsets ripemd continuation)

end Concrete
end PQSBImprove.Security.GeneratedSetup
