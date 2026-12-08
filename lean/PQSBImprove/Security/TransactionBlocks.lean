/- Actual BIP143 byte queries represented by disjoint canonical blocks.
A finite context family, component-hash function, pool and public key are
fixed before sampling any ideal response table. Equal canonical blocks are
merged by taking their actual image; no input-freshness premise is used.

Alternative queries descend to a representative only with the explicit
ContextBinding conditions, or an actual component-collision/duplicate-input
witness is retained. This does not model adaptively generated component
hashes using the same SHA256d oracle, adaptive prior disclosures, or concrete
SHA256d as a random oracle. The finite family is fixed independently of the
response table, although a client may select its members adaptively. -/
module
public import PQSBImprove.Security.BlockSimulation
public import PQSBImprove.Sighash.ContextBinding

@[expose] public section
namespace PQSBImprove.Security.TransactionBlocks
open Selection Sighash Sighash.ContextBinding OracleComp OracleSpec
open Curve.DigestSampling AdaptiveBlocks
open scoped ENNReal

structure Family (Index : Type) where
  hash : Hash256
  contexts : Index → Context
  pool : Bytecode.CommitmentPool
  first : Nat
  pub : Bytes

def Family.block {Index : Type} (family : Family Index) (index : Index) : Fin 9 → Bytes :=
  canonicalGatePreimages family.hash (family.contexts index) family.pool family.first family.pub

def Family.query {Index : Type} (family : Family Index) (index : Index)
    (gate : Fin 9) (hashType : UInt8) : Bytes :=
  actualGatePreimage family.hash (family.contexts index) family.pool family.first family.pub gate hashType

/-- Quotient by equality of actual nine-preimage blocks, represented as the
image rather than by an arbitrary injectivity condition on context labels. -/
abbrev BlockKey {Index : Type} (family : Family Index) := Set.range family.block

def keyOf {Index : Type} (family : Family Index) (index : Index) : BlockKey family :=
  ⟨family.block index, ⟨index, rfl⟩⟩

noncomputable def representative {Index : Type} {family : Family Index}
    (key : BlockKey family) : Index := Classical.choose key.property

theorem representative_block {Index : Type} {family : Family Index} (key : BlockKey family) :
    family.block (representative key) = key.val := Classical.choose_spec key.property

theorem keyOf_representative {Index : Type} (family : Family Index) (key : BlockKey family) :
    keyOf family (representative key) = key := Subtype.ext (representative_block key)

noncomputable instance blockKeyFintype {Index : Type} [Fintype Index] (family : Family Index) :
    Fintype (BlockKey family) := (Set.finite_range family.block).fintype

noncomputable instance blockKeyDecidableEq {Index : Type} (family : Family Index) :
    DecidableEq (BlockKey family) := Classical.decEq _

def coordinateBytes {Index : Type} (family : Family Index)
    (coordinate : BlockSimulation.Coordinate (BlockKey family)) : Bytes :=
  coordinate.1.val coordinate.2

/-- Different block/gate coordinates are genuinely different byte inputs.
Overlapping contexts are merged, not assumed fresh or independently hashed. -/
theorem coordinateBytes_injective {Index : Type} (family : Family Index) :
    Function.Injective (coordinateBytes family) := by
  intro left right same
  have original : family.block (representative left.1) left.2 =
      family.block (representative right.1) right.2 := by
    simpa only [representative_block, coordinateBytes] using same
  have indices := (actualGatePreimage_eq_indices original).1
  have blocks := canonical_block_eq_of_overlap family.pool family.first family.pub original
  apply Prod.ext
  · apply Subtype.ext
    exact (representative_block left.1).symm.trans
      (blocks.trans (representative_block right.1))
  · exact indices

abbrev CanonicalInput {Index : Type} (family : Family Index) :=
  Set.range (coordinateBytes family)

noncomputable def coordinateEquiv {Index : Type} (family : Family Index) :
    BlockSimulation.Coordinate (BlockKey family) ≃ CanonicalInput family :=
  Equiv.ofInjective (coordinateBytes family) (coordinateBytes_injective family)

noncomputable instance canonicalInputFintype {Index : Type} [Fintype Index]
    (family : Family Index) : Fintype (CanonicalInput family) :=
  Fintype.ofEquiv _ (coordinateEquiv family)

/-- The actual ALL query made by any family member, with its membership
witness. Duplicate context labels select the same key automatically. -/
def canonicalInput {Index : Type} (family : Family Index) (index : Index) (gate : Fin 9) :
    CanonicalInput family := ⟨family.query index gate 1, ⟨(keyOf family index, gate), rfl⟩⟩

theorem canonicalInput_decode {Index : Type} (family : Family Index) (index : Index) (gate : Fin 9) :
    (coordinateEquiv family).symm (canonicalInput family index gate) = (keyOf family index, gate) :=
  (coordinateEquiv family).symm_apply_apply (keyOf family index, gate)

/-- All alternatives are preserved, unless the equality of ALL blocks hides
one of ContextBinding's concrete ambiguity witnesses. -/
theorem queries_preserved_or_bad {Index : Type} (family : Family Index)
    (serializable : ∀ index, (family.contexts index).tx.Serializable) (index : Index) :
    (∀ gate hashType, family.query index gate hashType =
      family.query (representative (keyOf family index)) gate hashType) ∨
      ComponentCollision family.hash (family.contexts index).tx
        (family.contexts (representative (keyOf family index))).tx ∨
      DuplicateInputs (family.contexts index).tx := by
  have same : family.block index 0 = family.block (representative (keyOf family index)) 0 := by
    rw [representative_block]
    rfl
  rcases context_eq_or_collision_or_duplicate same (serializable index)
      (serializable (representative (keyOf family index))) with equal | collision | duplicate
  · left
    intro gate hashType
    exact congrArg (fun context => actualGatePreimage family.hash context family.pool
      family.first family.pub gate hashType) equal
  · exact Or.inr (Or.inl collision)
  · exact Or.inr (Or.inr duplicate)

/-- Conditions on the actual finite family, not an assumed security bound.
Component collisions and duplicate outpoints are still separately measurable
bad events in any application that cannot discharge these conditions. -/
structure Regular {Index : Type} (family : Family Index) : Prop where
  serializable : ∀ index, (family.contexts index).tx.Serializable
  noCollision : ∀ left right,
    ¬ ComponentCollision family.hash (family.contexts left).tx (family.contexts right).tx
  noDuplicates : ∀ index, ¬ DuplicateInputs (family.contexts index).tx

theorem queries_preserved {Index : Type} (family : Family Index) (regular : Regular family)
    (index : Index) (gate : Fin 9) (hashType : UInt8) :
    family.query index gate hashType =
      family.query (representative (keyOf family index)) gate hashType := by
  rcases queries_preserved_or_bad family regular.serializable index with equal | collision | duplicate
  · exact equal gate hashType
  · exact (regular.noCollision _ _ collision).elim
  · exact (regular.noDuplicates _ duplicate).elim

/-- The exact bounded sequence/locktime schedule from the pinned source,
viewed as one fixed finite family with a fixed component-hash function. -/
def nonceFamily (hash : Hash256) (base : Context) (pool : Bytecode.CommitmentPool)
    (first : Nat) (pub : Bytes) : Family NonceSchedule.Attempt :=
  ⟨hash, NonceSchedule.context base, pool, first, pub⟩

/-- Nonce fields themselves separate the actual blocks. No collision-free
hash premise and no duplicate-input premise is needed for this schedule. -/
theorem nonce_key_injective (hash : Hash256) (base : Context) (pool : Bytecode.CommitmentPool)
    (first : Nat) (pub : Bytes) : Function.Injective (keyOf (nonceFamily hash base pool first pub)) := by
  intro left right same
  have preimages := congrArg (fun key : BlockKey (nonceFamily hash base pool first pub) => key.val 0) same
  have encoded : NonceSchedule.query (fun _ => hash) base pool first pub (left, (0, 1)) =
      NonceSchedule.query (fun _ => hash) base pool first pub (right, (0, 1)) := by
    simpa only [NonceSchedule.query, keyOf, nonceFamily, Family.block, canonicalGatePreimages]
      using preimages
  have requests : (left, ((0 : Fin 9), (1 : UInt8))) = (right, (0, 1)) :=
    NonceSchedule.query_injective (fun _ => hash) base pool first pub
      (a₁ := (left, (0, 1))) (a₂ := (right, (0, 1))) encoded
  exact congrArg Prod.fst requests

theorem nonce_representative (hash : Hash256) (base : Context) (pool : Bytecode.CommitmentPool)
    (first : Nat) (pub : Bytes) (attempt : NonceSchedule.Attempt) :
    representative (keyOf (nonceFamily hash base pool first pub) attempt) = attempt :=
  nonce_key_injective hash base pool first pub
    (keyOf_representative (nonceFamily hash base pool first pub) _)

theorem nonce_queries_preserved (hash : Hash256) (base : Context) (pool : Bytecode.CommitmentPool)
    (first : Nat) (pub : Bytes) (attempt : NonceSchedule.Attempt) (gate : Fin 9) (hashType : UInt8) :
    (nonceFamily hash base pool first pub).query attempt gate hashType =
      (nonceFamily hash base pool first pub).query
        (representative (keyOf (nonceFamily hash base pool first pub) attempt)) gate hashType := by
  rw [nonce_representative]

noncomputable def alternativeBytes {Index : Type} {family : Family Index}
    (key : BlockKey family) (query : FixedQueries.Alternative) : Bytes :=
  family.query (representative key) query.val.1 query.val.2

/-- ALL and non-ALL byte domains are disjoint without any hash-injectivity
assumption, even when the two contexts or gates differ. -/
theorem alternative_ne_canonical {Index : Type} (family : Family Index)
    (key : BlockKey family) (query : FixedQueries.Alternative) (input : CanonicalInput family) :
    alternativeBytes key query ≠ input.val := by
  intro same
  obtain ⟨coordinate, encoded⟩ := input.property
  have original : family.query (representative key) query.val.1 query.val.2 =
      family.block (representative coordinate.1) coordinate.2 := by
    simpa only [representative_block, alternativeBytes, coordinateBytes] using same.trans encoded.symm
  exact query.property (hashType_of_preimage_eq original)

/-- A single fixed byte oracle preserves all correlations between alternative
queries, including repeated non-ALL inputs across different blocks. -/
noncomputable def alternatives {Index : Type} (family : Family Index) (oracle : Bytes → Word) :
    Alternatives (BlockKey family) := fun key query => oracle (alternativeBytes key query)

def allAnswers {Index : Type} (family : Family Index) (oracle : Bytes → Word) :
    Answers (BlockKey family) := fun key gate => oracle (key.val gate)

theorem combine_actual_query {Index : Type} (family : Family Index) (regular : Regular family)
    (oracle : Bytes → Word) (index : Index) (gate : Fin 9) (hashType : UInt8) :
    FixedQueries.combine (alternatives family oracle (keyOf family index))
      (allAnswers family oracle (keyOf family index)) (gate, hashType) =
      oracle (family.query index gate hashType) := by
  classical
  by_cases one : hashType = 1
  · subst hashType
    rfl
  · simp only [FixedQueries.combine, one, ↓reduceDIte, alternatives, alternativeBytes]
    rw [queries_preserved family regular index gate hashType]

abbrev actualSpec {Index : Type} (family : Family Index) : OracleSpec (CanonicalInput family) :=
  OracleSpec.ofFn (fun _ => Word)

/-- Exact response-table equivalence on the actual canonical byte domain. -/
noncomputable def tableEquiv {Index : Type} (family : Family Index) :
    (CanonicalInput family → Word) ≃ Answers (BlockKey family) where
  toFun table key gate := table (coordinateEquiv family (key, gate))
  invFun table input := let coordinate := (coordinateEquiv family).symm input
                       table coordinate.1 coordinate.2
  left_inv table := by funext input; simp
  right_inv table := by funext key gate; simp

abbrev AlternativeInput {Index : Type} (family : Family Index) :=
  Set.range (fun request : Index × FixedQueries.Alternative =>
    family.query request.1 request.2.val.1 request.2.val.2)

abbrev FullInput {Index : Type} (family : Family Index) :=
  Set.range (fun request : Index × FixedQueries.Query =>
    family.query request.1 request.2.1 request.2.2)

noncomputable instance alternativeInputFintype {Index : Type} [Fintype Index]
    (family : Family Index) : Fintype (AlternativeInput family) :=
  (Set.finite_range _).fintype

noncomputable instance fullInputFintype {Index : Type} [Fintype Index]
    (family : Family Index) : Fintype (FullInput family) :=
  (Set.finite_range _).fintype

theorem alternativeInput_ne_canonical {Index : Type} (family : Family Index)
    (alternative : AlternativeInput family) (canonical : CanonicalInput family) :
    alternative.val ≠ canonical.val := by
  intro same
  obtain ⟨⟨index, query⟩, encodedAlternative⟩ := alternative.property
  obtain ⟨coordinate, encodedCanonical⟩ := canonical.property
  have original : family.query index query.val.1 query.val.2 =
      family.block (representative coordinate.1) coordinate.2 := by
    simpa only [representative_block, coordinateBytes] using
      encodedAlternative.trans (same.trans encodedCanonical.symm)
  exact query.property (hashType_of_preimage_eq original)

def canonicalToFull {Index : Type} {family : Family Index}
    (input : CanonicalInput family) : FullInput family :=
  ⟨input.val, by
    obtain ⟨coordinate, encoded⟩ := input.property
    refine ⟨(representative coordinate.1, (coordinate.2, 1)), ?_⟩
    exact (congrFun (representative_block coordinate.1) coordinate.2).trans encoded⟩

def alternativeToFull {Index : Type} {family : Family Index}
    (input : AlternativeInput family) : FullInput family :=
  ⟨input.val, by
    obtain ⟨⟨index, query⟩, encoded⟩ := input.property
    exact ⟨(index, query.val), encoded⟩⟩

def fullSum {Index : Type} (family : Family Index) :
    CanonicalInput family ⊕ AlternativeInput family → FullInput family :=
  Sum.elim canonicalToFull alternativeToFull

theorem fullSum_bijective {Index : Type} (family : Family Index) :
    Function.Bijective (fullSum family) := by
  constructor
  · intro left right same
    have values := congrArg Subtype.val same
    cases left with
    | inl canonical =>
      cases right with
      | inl other => exact congrArg Sum.inl (Subtype.ext values)
      | inr alternative => exact (alternativeInput_ne_canonical family alternative canonical values.symm).elim
    | inr alternative =>
      cases right with
      | inl canonical => exact (alternativeInput_ne_canonical family alternative canonical values).elim
      | inr other => exact congrArg Sum.inr (Subtype.ext values)
  · rintro ⟨bytes, ⟨⟨index, gate, hashType⟩, rfl⟩⟩
    by_cases one : hashType = 1
    · subst hashType
      exact ⟨.inl (canonicalInput family index gate), Subtype.ext rfl⟩
    · exact ⟨.inr ⟨family.query index gate hashType,
        ⟨(index, ⟨(gate, hashType), one⟩), rfl⟩⟩, Subtype.ext rfl⟩

/-- A bijection of actual byte domains, with all repeated alternative inputs
represented once by their byte value. No independence across alternatives is
invented by this split. -/
noncomputable def fullInputEquiv {Index : Type} (family : Family Index) :
    CanonicalInput family ⊕ AlternativeInput family ≃ FullInput family :=
  Equiv.ofBijective (fullSum family) (fullSum_bijective family)

abbrev AlternativeTable {Index : Type} (family : Family Index) := AlternativeInput family → Word

/-- The entire non-ALL byte table comes first; the remaining coordinates are
exactly the disjoint nine-word ALL blocks. -/
noncomputable def fullTableEquiv {Index : Type} (family : Family Index) :
    (FullInput family → Word) ≃ (AlternativeTable family × Answers (BlockKey family)) :=
  (Equiv.arrowCongr (fullInputEquiv family).symm (Equiv.refl Word)).trans
    ((Equiv.sumArrowEquivProdArrow _ _ _).trans
      ((Equiv.prodCongr (tableEquiv family) (Equiv.refl _)).trans (Equiv.prodComm _ _)))

noncomputable def alternativesFromTable {Index : Type} (family : Family Index)
    (table : AlternativeTable family) : Alternatives (BlockKey family) :=
  fun key query => table ⟨alternativeBytes key query, ⟨(representative key, query), rfl⟩⟩

def fullInput {Index : Type} (family : Family Index) (index : Index)
    (gate : Fin 9) (hashType : UInt8) : FullInput family :=
  ⟨family.query index gate hashType, ⟨(index, (gate, hashType)), rfl⟩⟩

theorem combine_full_table_of_preserved {Index : Type} (family : Family Index)
    (preserved : ∀ index gate hashType, family.query index gate hashType =
      family.query (representative (keyOf family index)) gate hashType)
    (table : FullInput family → Word) (index : Index) (gate : Fin 9) (hashType : UInt8) :
    FixedQueries.combine
      (alternativesFromTable family (fullTableEquiv family table).1 (keyOf family index))
      ((fullTableEquiv family table).2 (keyOf family index)) (gate, hashType) =
      table (fullInput family index gate hashType) := by
  classical
  by_cases one : hashType = 1
  · subst hashType
    rfl
  · simp only [FixedQueries.combine, one, ↓reduceDIte]
    apply congrArg table
    apply Subtype.ext
    exact (preserved index gate hashType).symm

/-- Reassembling the two actual byte tables recovers every query of every
original context, under the explicit collision/duplicate-input conditions. -/
theorem combine_full_table {Index : Type} (family : Family Index) (regular : Regular family)
    (table : FullInput family → Word) (index : Index) (gate : Fin 9) (hashType : UInt8) :
    FixedQueries.combine
      (alternativesFromTable family (fullTableEquiv family table).1 (keyOf family index))
      ((fullTableEquiv family table).2 (keyOf family index)) (gate, hashType) =
      table (fullInput family index gate hashType) :=
  combine_full_table_of_preserved family (queries_preserved family regular) table index gate hashType

/-- The bounded production nonce family preserves every alternative without
the general-family collision/duplicate exclusions: each block has one label. -/
theorem combine_nonce_full_table (hash : Hash256) (base : Context) (pool : Bytecode.CommitmentPool)
    (first : Nat) (pub : Bytes)
    (table : FullInput (nonceFamily hash base pool first pub) → Word)
    (attempt : NonceSchedule.Attempt) (gate : Fin 9) (hashType : UInt8) :
    FixedQueries.combine
      (alternativesFromTable (nonceFamily hash base pool first pub)
        (fullTableEquiv (nonceFamily hash base pool first pub) table).1
        (keyOf (nonceFamily hash base pool first pub) attempt))
      ((fullTableEquiv (nonceFamily hash base pool first pub) table).2
        (keyOf (nonceFamily hash base pool first pub) attempt)) (gate, hashType) =
      table (fullInput (nonceFamily hash base pool first pub) attempt gate hashType) :=
  combine_full_table_of_preserved (nonceFamily hash base pool first pub)
    (nonce_queries_preserved hash base pool first pub) table attempt gate hashType

/-- Relabel each actual byte query by its unique coordinate. This makes one
coordinate query and does not expose any additional answer to the client. -/
noncomputable def coordinateRoute {Index : Type} (family : Family Index) :
    QueryImpl (actualSpec family) (OracleComp (BlockSimulation.coordinateSpec (BlockKey family))) :=
  ⟨fun input => liftM ((BlockSimulation.coordinateSpec (BlockKey family)).query
    ((coordinateEquiv family).symm input))⟩

noncomputable def coordinateClient {Index Result : Type} (family : Family Index)
    (client : OracleComp (actualSpec family) Result) :
    OracleComp (BlockSimulation.coordinateSpec (BlockKey family)) Result :=
  simulateQ (coordinateRoute family) client

noncomputable def translate {Index Result : Type} (family : Family Index)
    (client : OracleComp (actualSpec family) Result) : OracleComp (spec (BlockKey family)) Result :=
  BlockSimulation.translate (coordinateClient family client)

theorem coordinate_return_eq {Index Result : Type} (family : Family Index)
    (client : OracleComp (actualSpec family) Result)
    (answers : BlockSimulation.CoordinateAnswers (BlockKey family)) :
    evalWithAnswerFn (QueryImpl.ofFn answers) (coordinateClient family client) =
      evalWithAnswerFn (QueryImpl.ofFn (fun input => answers ((coordinateEquiv family).symm input)))
        client := by
  rw [coordinateClient, evalWithAnswerFn_simulateQ]
  rfl

theorem return_eq {Index Result : Type} (family : Family Index)
    (client : OracleComp (actualSpec family) Result) (answers : Answers (BlockKey family)) :
    evalWithAnswerFn (QueryImpl.ofFn answers) (translate family client) =
      evalWithAnswerFn (QueryImpl.ofFn ((tableEquiv family).symm answers)) client := by
  rw [translate, BlockSimulation.return_eq, coordinate_return_eq]
  rfl

theorem translated_query_bound {Index Result : Type} (family : Family Index)
    (client : OracleComp (actualSpec family) Result) (queries : Nat)
    (bounded : IsTotalQueryBound client queries) :
    IsTotalQueryBound (translate family client) queries := by
  apply BlockSimulation.translated_query_bound
  apply bounded.simulateQ_of_step
  intro input
  simp [coordinateRoute, IsTotalQueryBound]

abbrev fullSpec {Index : Type} (family : Family Index) : OracleSpec (FullInput family) :=
  OracleSpec.ofFn (fun _ => Word)

/-- A mixed ALL/non-ALL client is routed exactly: alternatives are reads of
the independently exposed table, while canonical requests make one query. -/
noncomputable def revealRoute {Index : Type} (family : Family Index)
    (alternative : AlternativeTable family) :
    QueryImpl (fullSpec family) (OracleComp (actualSpec family)) :=
  ⟨fun input => match (fullInputEquiv family).symm input with
    | .inl canonical => liftM ((actualSpec family).query canonical)
    | .inr other => pure (alternative other)⟩

noncomputable def revealClient {Index Result : Type} (family : Family Index)
    (alternative : AlternativeTable family) (client : OracleComp (fullSpec family) Result) :
    OracleComp (actualSpec family) Result := simulateQ (revealRoute family alternative) client

noncomputable def mixedTranslate {Index Result : Type} (family : Family Index)
    (alternative : AlternativeTable family) (client : OracleComp (fullSpec family) Result) :
    OracleComp (spec (BlockKey family)) Result := translate family (revealClient family alternative client)

theorem revealed_answer {Index : Type} (family : Family Index)
    (alternative : AlternativeTable family) (answers : Answers (BlockKey family))
    (input : FullInput family) :
    evalWithAnswerFn (QueryImpl.ofFn ((tableEquiv family).symm answers))
      (revealRoute family alternative input) =
      (fullTableEquiv family).symm (alternative, answers) input := by
  cases branch : (fullInputEquiv family).symm input <;>
    simp [revealRoute, branch, fullTableEquiv, Equiv.arrowCongr, Equiv.sumArrowEquivProdArrow,
      tableEquiv]

/-- Exact adaptive return equality for every mixed client and every full
response table, before any probabilistic argument. -/
theorem mixed_return_eq {Index Result : Type} (family : Family Index)
    (alternative : AlternativeTable family) (answers : Answers (BlockKey family))
    (client : OracleComp (fullSpec family) Result) :
    evalWithAnswerFn (QueryImpl.ofFn answers) (mixedTranslate family alternative client) =
      evalWithAnswerFn (QueryImpl.ofFn ((fullTableEquiv family).symm (alternative, answers))) client := by
  rw [mixedTranslate, return_eq, revealClient, evalWithAnswerFn_simulateQ]
  congr 1
  apply QueryImpl.ext
  exact revealed_answer family alternative answers

theorem revealed_query_bound {Index Result : Type} (family : Family Index)
    (alternative : AlternativeTable family) (client : OracleComp (fullSpec family) Result)
    (queries : Nat) (bounded : IsTotalQueryBound client queries) :
    IsTotalQueryBound (revealClient family alternative client) queries := by
  apply bounded.simulateQ_of_step
  intro input
  cases branch : (fullInputEquiv family).symm input <;>
    simp [revealRoute, branch, IsTotalQueryBound]

section Uniform
variable {Index Result : Type} [Fintype Index] (family : Family Index)

/-- Sampling one uniform table on all actual byte inputs is exactly sampling
the entire alternative table first and then the independent ALL-block table.
This says nothing about component-hash oracle calls outside these domains. -/
theorem full_table_factorization (accepted : AlternativeTable family × Answers (BlockKey family) → Prop) :
    Pr{let table ← $ᵗ (FullInput family → Word)}[accepted (fullTableEquiv family table)] =
      Pr{let alternative ← $ᵗ (AlternativeTable family);
         let answers ← $ᵗ (Answers (BlockKey family))}[accepted (alternative, answers)] := by
  rw [SampleableType.prEvent_uniformSample_equiv (fullTableEquiv family) accepted]
  exact (SampleableType.prEvent_uniformSample_pair_of_bijective
    (g := fun alternative answers => (alternative, answers))
    (show Function.Bijective (fun pair : AlternativeTable family × Answers (BlockKey family) => pair)
      from Function.bijective_id) accepted).symm

theorem uniform_tables :
    (tableEquiv family) <$> ($ᵗ (CanonicalInput family → Word)) =ᵈ
      ($ᵗ (Answers (BlockKey family))) :=
  SampleableType.map_uniformSample_evalDistEq_of_bijective (tableEquiv family).bijective

theorem uniform_return_event (client : OracleComp (actualSpec family) Result)
    (accepted : Result → Prop) :
    Pr{let table ← $ᵗ (CanonicalInput family → Word)}[
      accepted (evalWithAnswerFn (QueryImpl.ofFn table) client)] =
      Pr{let answers ← $ᵗ (Answers (BlockKey family))}[
        accepted (evalWithAnswerFn (QueryImpl.ofFn answers) (translate family client))] := by
  have same := SampleableType.prEvent_uniformSample_equiv (tableEquiv family)
    (fun answers => accepted (evalWithAnswerFn (QueryImpl.ofFn answers) (translate family client)))
  simpa only [return_eq, Equiv.symm_apply_apply] using same

/-- Actual lazy random oracles on exactly these canonical byte inputs and on
their nine-word blocks have the same adaptive return distribution. -/
theorem random_oracle_return (client : OracleComp (actualSpec family) Result) :
    (simulateQ randomOracle client).run' ∅ =ᵈ
      (simulateQ randomOracle (translate family client)).run' ∅ := by
  apply evalDistEq_of_forall_prEvent_eq_output
  intro result
  let : MeasurableSpace Result := ⊤
  rw [(EvalDistEq.of_evalDist_eq
      (evalDist_simulateQ_randomOracle_run'_eq_completeTable client ∅)).prEvent_eq (· = result)]
  rw [(EvalDistEq.of_evalDist_eq
      (evalDist_simulateQ_randomOracle_run'_eq_completeTable (translate family client)
        ∅)).prEvent_eq (· = result)]
  simpa only [prEvent_norm, completeTable_empty] using
    uniform_return_event family client (· = result)

theorem random_oracle_observations (client : OracleComp (actualSpec family) Result) :
    (simulateQ randomOracle client.withQueryLog).run' ∅ =ᵈ
      (simulateQ randomOracle (translate family client.withQueryLog)).run' ∅ :=
  random_oracle_return family client.withQueryLog

theorem mixed_uniform_return_event (client : OracleComp (fullSpec family) Result)
    (accepted : Result → Prop) :
    Pr{let table ← $ᵗ (FullInput family → Word)}[
      accepted (evalWithAnswerFn (QueryImpl.ofFn table) client)] =
      Pr{let alternative ← $ᵗ (AlternativeTable family);
         let answers ← $ᵗ (Answers (BlockKey family))}[
        accepted (evalWithAnswerFn (QueryImpl.ofFn answers) (mixedTranslate family alternative client))] := by
  have same := full_table_factorization family (fun pair =>
    accepted (evalWithAnswerFn (QueryImpl.ofFn pair.2) (mixedTranslate family pair.1 client)))
  simpa only [mixed_return_eq, Prod.mk.eta, Equiv.symm_apply_apply] using same

/-- Every mixed client has the same return distribution under the actual
byte-domain lazy oracle and under independent alternatives plus a lazy block
oracle. Alternative queries cost no block queries in the translated client. -/
theorem mixed_random_oracle_return (client : OracleComp (fullSpec family) Result) :
    (simulateQ randomOracle client).run' ∅ =ᵈ
      (do let alternative ← $ᵗ (AlternativeTable family)
          (simulateQ randomOracle (mixedTranslate family alternative client)).run' ∅) := by
  apply evalDistEq_of_forall_prEvent_eq_output
  intro result
  let : MeasurableSpace Result := ⊤
  rw [(EvalDistEq.of_evalDist_eq
      (evalDist_simulateQ_randomOracle_run'_eq_completeTable client ∅)).prEvent_eq (· = result)]
  have right := prEvent_bind_congr_of_forall ($ᵗ (AlternativeTable family))
    (fun alternative => (simulateQ randomOracle (mixedTranslate family alternative client)).run' ∅)
    (fun _ => ($ᵗ (Answers (BlockKey family))))
    (fun _ value => value = result)
    (fun alternative answers =>
      evalWithAnswerFn (QueryImpl.ofFn answers) (mixedTranslate family alternative client) = result)
    (fun alternative => by
      have same := (EvalDistEq.of_evalDist_eq
        (evalDist_simulateQ_randomOracle_run'_eq_completeTable
          (mixedTranslate family alternative client) ∅)).prEvent_eq (· = result)
      simpa only [prEvent_norm, completeTable_empty] using same)
  calc
    _ = Pr{let alternative ← $ᵗ (AlternativeTable family); let answers ← $ᵗ (Answers (BlockKey family))}[
          evalWithAnswerFn (QueryImpl.ofFn answers) (mixedTranslate family alternative client) = result] := by
      simpa only [prEvent_norm, completeTable_empty] using
        mixed_uniform_return_event family client (· = result)
    _ = _ := by simpa only [prEvent_norm] using right.symm

theorem mixed_random_oracle_observations (client : OracleComp (fullSpec family) Result) :
    (simulateQ randomOracle client.withQueryLog).run' ∅ =ᵈ
      (do let alternative ← $ᵗ (AlternativeTable family)
          (simulateQ randomOracle (mixedTranslate family alternative client.withQueryLog)).run' ∅) :=
  mixed_random_oracle_return family client.withQueryLog

/-- Query accounting is inherited from the original actual-byte client, so
the finite-family model does not assume fresh or independent query labels. -/
theorem fresh_blocks_query_bound {n : Nat} (parameters : Parameters n)
    (fixedAlternatives : Alternatives (BlockKey family))
    (client : OracleComp (actualSpec family) Result) (queries : Nat)
    (bounded : IsTotalQueryBound client queries) (cache : (spec (BlockKey family)).QueryCache) :
    Pr{let answers ← $ᵗ (Answers (BlockKey family))}[
      freshBadQuery (translate family client) cache answers
        (Hit (fun _ => parameters) fixedAlternatives)] ≤ queries * charge parameters :=
  AdaptiveBlocks.fresh_blocks_query_bound parameters fixedAlternatives (translate family client)
    queries (translated_query_bound family client queries bounded) cache

/-- Even revealing the entire correlated non-ALL byte table to the client
before its ALL queries preserves the bound. The response-domain split is
proved above, rather than assumed as an overall security inequality. -/
theorem full_table_fresh_query_bound {n : Nat} (parameters : Parameters n)
    (client : AlternativeTable family → OracleComp (actualSpec family) Result)
    (queries : Nat) (bounded : ∀ alternative, IsTotalQueryBound (client alternative) queries) :
    Pr{let table ← $ᵗ (FullInput family → Word)}[
      freshBadQuery (translate family (client (fullTableEquiv family table).1)) ∅
        (fullTableEquiv family table).2
        (Hit (fun _ => parameters)
          (alternativesFromTable family (fullTableEquiv family table).1))] ≤
      queries * charge parameters := by
  rw [full_table_factorization family (fun pair =>
    freshBadQuery (translate family (client pair.1)) ∅ pair.2
      (Hit (fun _ => parameters) (alternativesFromTable family pair.1)))]
  simpa only [prEvent_norm, id_eq] using
    (prEvent_bind_le_of_forall_le ($ᵗ (AlternativeTable family))
      (fun alternative => (fun answers =>
        freshBadQuery (translate family (client alternative)) ∅ answers
          (Hit (fun _ => parameters) (alternativesFromTable family alternative))) <$>
            ($ᵗ (Answers (BlockKey family)))) id
      (fun alternative => by
        simpa only [prEvent_norm, id_eq] using fresh_blocks_query_bound family parameters
          (alternativesFromTable family alternative) (client alternative) queries (bounded alternative) ∅))

/-- Original mixed clients are now embedded explicitly in the stronger
experiment that exposes all alternatives first. The original total query
budget bounds their ALL accesses, including repeats. -/
theorem mixed_fresh_query_bound {n : Nat} (parameters : Parameters n)
    (client : OracleComp (fullSpec family) Result) (queries : Nat)
    (bounded : IsTotalQueryBound client queries) :
    Pr{let table ← $ᵗ (FullInput family → Word)}[
      freshBadQuery (mixedTranslate family (fullTableEquiv family table).1 client) ∅
        (fullTableEquiv family table).2
        (Hit (fun _ => parameters)
          (alternativesFromTable family (fullTableEquiv family table).1))] ≤
      queries * charge parameters :=
  full_table_fresh_query_bound family parameters
    (fun alternative => revealClient family alternative client) queries
    (fun alternative => revealed_query_bound family alternative client queries bounded)

end Uniform
end PQSBImprove.Security.TransactionBlocks
