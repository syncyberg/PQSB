/- Accepted-witness events on the universal opaque-field block domain.
Representative agreement is derived or replaced by actual component-collision
and selected-outpoint ambiguity witnesses. The same trace, disclosed indices,
25 completed digest cells and original raw receipts are retained.

The alternative address function depends on the supplied component hash.
Byte-domain separation and pointwise Hit membership do not make that function
independent of sampled ALL answers. No probability bound is asserted here. -/
import PQSBImprove.Security.CanonicalBlocks
import PQSBImprove.Security.FlatAgreement
import PQSBImprove.Sighash.AlternativeContexts

set_option maxRecDepth 4096

namespace PQSBImprove.Security.CanonicalHit
open Selection Segwit Encoding ECDSA Sighash CanonicalFields
open Transaction OracleDisclosure FixedQueries Curve.DigestSampling
open WitnessLocality OracleComp OracleSpec TypedHashChain ByteDoubleHash
open Introspection.Malleable

/-- The actual compared representative and its exact component-input
collision are retained. Realizability includes serialization and admissibility. -/
def ComponentBad (hash : Hash256) (admissible : Sighash.Context → Prop)
    (context : Sighash.Context) : Prop :=
  ∃ realized : AlternativeContexts.Realizable hash admissible (ofContext hash context),
    ContextBinding.ComponentCollision hash context.tx
      (AlternativeContexts.representative hash admissible (ofContext hash context) realized).tx

def Bad (hash : Hash256) (admissible : Sighash.Context → Prop) (context : Sighash.Context) : Prop :=
  ComponentBad hash admissible context ∨ AlternativeContexts.SelectedDuplicate context

theorem componentBad_witness {hash : Hash256} {admissible : Sighash.Context → Prop}
    {context : Sighash.Context} (bad : ComponentBad hash admissible context) :
    ∃ other : Sighash.Context, other.tx.Serializable ∧ admissible other ∧
      ofContext hash other = ofContext hash context ∧ ContextBinding.ComponentCollision hash context.tx other.tx := by
  obtain ⟨realized, collision⟩ := bad
  have facts := AlternativeContexts.representative_spec hash admissible (ofContext hash context) realized
  exact ⟨_, facts.1, facts.2.1, facts.2.2, collision⟩

noncomputable def alternatives (hash : Hash256) (admissible : Sighash.Context → Prop)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (target : Bytes → Word) :
    AdaptiveBlocks.Alternatives Fields := fun fields request =>
  target (AlternativeContexts.query hash admissible fields
    (actualGateContext pool first pub request.val.1) request.val.2)

def answers (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (target : Bytes → Word) :
    AdaptiveBlocks.Answers Fields := fun fields gate => target (block pool first pub fields gate)

/-- The total representative completion agrees with the canonical block
by construction, including labels with no actual realizing context. -/
theorem combined_query (hash : Hash256) (admissible : Sighash.Context → Prop)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (target : Bytes → Word)
    (fields : Fields) (request : Query) :
    combine (alternatives hash admissible pool first pub target fields)
      (answers pool first pub target fields) request =
      target (AlternativeContexts.query hash admissible fields
        (actualGateContext pool first pub request.1) request.2) := by
  by_cases one : request.2 = 1
  · simp only [combine, one, ↓reduceDIte, AlternativeContexts.query_all, answers, block]
  · simp only [combine, one, ↓reduceDIte, alternatives]

theorem table_eq_or_bad (hash : Hash256) (admissible : Sighash.Context → Prop)
    (context : Sighash.Context) (valid : context.tx.Serializable) (allowed : admissible context)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (target : Bytes → Word) :
    (fun request : Query => target (actualGatePreimage hash context pool first pub request.1 request.2)) =
      combine (alternatives hash admissible pool first pub target (ofContext hash context))
        (answers pool first pub target (ofContext hash context)) ∨ Bad hash admissible context := by
  rcases AlternativeContexts.queries_preserved_or_bad hash admissible context valid allowed with
    preserved | collision | duplicate
  · apply Or.inl
    funext request
    rw [combined_query]
    exact congrArg target (preserved (actualGateContext pool first pub request.1) request.2)
  · exact Or.inr (Or.inl ⟨_, collision⟩)
  · exact Or.inr (Or.inr duplicate)

theorem table_eq_or_collision_at_index (hash : Hash256) (admissible : Sighash.Context → Prop)
    (index : Nat) (fixedIndex : ∀ context, admissible context → context.inputIndex.val = index)
    (context : Sighash.Context) (valid : context.tx.Serializable) (allowed : admissible context)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (target : Bytes → Word) :
    (fun request : Query => target (actualGatePreimage hash context pool first pub request.1 request.2)) =
      combine (alternatives hash admissible pool first pub target (ofContext hash context))
        (answers pool first pub target (ofContext hash context)) ∨ ComponentBad hash admissible context := by
  rcases AlternativeContexts.queries_preserved_or_collision_at_index hash admissible index fixedIndex
    context valid allowed with preserved | collision
  · apply Or.inl
    funext request
    rw [combined_query]
    exact congrArg target (preserved (actualGateContext pool first pub request.1) request.2)
  · exact Or.inr ⟨_, collision⟩

def Hit (algorithms : OracleSoundness.Algorithms) (admissible : Sighash.Context → Prop)
    (context : Sighash.Context) (references : Fin 113 → ReferenceOpening) {first : Nat}
    (supported : first ∈ [55, 56, 57, 58]) (pub : Bytes)
    (openings tags : Finset (Fin 113)) (target : Bytes → Word) : Prop :=
  AdaptiveBlocks.Hit (fun _ => countingParameters references supported openings tags)
    (alternatives algorithms.hash256 admissible (referencePool algorithms.scriptHash references)
      first pub target) (ofContext algorithms.hash256 context)
    (answers (referencePool algorithms.scriptHash references) first pub target)

attribute [local irreducible] PQSB.pairsD Curve.affineFiber Curve.reducedFiber Curve.curveData
  PQSB.tagArrangementCount PQSB.arrNum PQSB.IsTagArrangement PQSB.RelaxedAccepts

private theorem combined_counted_iff (algorithms : OracleSoundness.Algorithms)
    (admissible : Sighash.Context → Prop) (context : Sighash.Context)
    (references : Fin 113 → ReferenceOpening) {first : Nat}
    (supported : first ∈ [55, 56, 57, 58]) (pub : Bytes)
    (openings tags : Finset (Fin 113)) (target : Bytes → Word) :
    combine (alternatives algorithms.hash256 admissible (referencePool algorithms.scriptHash references)
      first pub target (ofContext algorithms.hash256 context))
      (answers (referencePool algorithms.scriptHash references) first pub target
        (ofContext algorithms.hash256 context)) ∈ successes (queryEvents references first openings tags) ↔
      Hit algorithms admissible context references supported pub openings tags target := by
  simp only [successes, Finset.mem_filter, Finset.mem_univ, true_and,
    allAnswers_combine, alternativeAnswers_combine]
  rfl

attribute [local irreducible] successes queryEvents

theorem counted_or_bad (algorithms : OracleSoundness.Algorithms) (admissible : Sighash.Context → Prop)
    (context : Sighash.Context) (valid : context.tx.Serializable) (allowed : admissible context)
    (references : Fin 113 → ReferenceOpening) {first : Nat}
    (supported : first ∈ [55, 56, 57, 58]) (pub : Bytes)
    (openings tags : Finset (Fin 113)) (target : Bytes → Word)
    (counted : (fun request : Query => target (queryBytes algorithms.hash256 context
      (referencePool algorithms.scriptHash references) first pub request)) ∈
        successes (queryEvents references first openings tags)) :
    Hit algorithms admissible context references supported pub openings tags target ∨
      Bad algorithms.hash256 admissible context := by
  rcases table_eq_or_bad algorithms.hash256 admissible context valid allowed
    (referencePool algorithms.scriptHash references) first pub target with same | bad
  · rw [show (fun request : Query => target (queryBytes algorithms.hash256 context
      (referencePool algorithms.scriptHash references) first pub request)) = _ from same] at counted
    exact Or.inl ((combined_counted_iff algorithms admissible context references supported pub openings tags target).mp counted)
  · exact Or.inr bad

theorem counted_or_collision_at_index (algorithms : OracleSoundness.Algorithms)
    (admissible : Sighash.Context → Prop) (index : Nat)
    (fixedIndex : ∀ context, admissible context → context.inputIndex.val = index)
    (context : Sighash.Context) (valid : context.tx.Serializable) (allowed : admissible context)
    (references : Fin 113 → ReferenceOpening) {first : Nat}
    (supported : first ∈ [55, 56, 57, 58]) (pub : Bytes)
    (openings tags : Finset (Fin 113)) (target : Bytes → Word)
    (counted : (fun request : Query => target (queryBytes algorithms.hash256 context
      (referencePool algorithms.scriptHash references) first pub request)) ∈
        successes (queryEvents references first openings tags)) :
    Hit algorithms admissible context references supported pub openings tags target ∨
      ComponentBad algorithms.hash256 admissible context := by
  rcases table_eq_or_collision_at_index algorithms.hash256 admissible index fixedIndex context valid allowed
    (referencePool algorithms.scriptHash references) first pub target with same | bad
  · rw [show (fun request : Query => target (queryBytes algorithms.hash256 context
      (referencePool algorithms.scriptHash references) first pub request)) = _ from same] at counted
    exact Or.inl ((combined_counted_iff algorithms admissible context references supported pub openings tags target).mp counted)
  · exact Or.inr bad

/-- The same accepted eight-gate trace and actual selected indices reach the
universal event or one of the concrete context-binding bad branches. -/
theorem trace_hit_or_bad (algorithms : OracleSoundness.Algorithms) (admissible : Sighash.Context → Prop)
    (context : Sighash.Context) (valid : context.tx.Serializable) (allowed : admissible context)
    (references : Fin 113 → ReferenceOpening) {first : Nat}
    (supported : first ∈ [55, 56, 57, 58]) (pub : Bytes)
    (trace : WitnessTrace) (openingIndices : Fin 8 → Fin 113) (tagIndices : Fin 3 → Fin 113)
    (openings tags : Finset (Fin 113)) (target : Bytes → Word)
    (accepted : PQSB.TagAccepts 113 openingIndices tagIndices)
    (checks : ECVGates (algorithms.environment context) (encode (finalCode pub))
      (limits first) (fullBytes (referencePool algorithms.scriptHash references) first pub) trace.frames)
    (origins : OpeningReferencesAt references trace.frames openingIndices)
    (disclosed : DisclosedIndices openings tags openingIndices tagIndices)
    (same : ∀ input ∈ byteQueries algorithms context references first pub trace,
      digestWord algorithms input = target input) :
    Hit algorithms admissible context references supported pub openings tags target ∨
      Bad algorithms.hash256 admissible context :=
  counted_or_bad algorithms admissible context valid allowed references supported pub openings tags target
    (counted_locality algorithms context references first pub trace openingIndices tagIndices openings tags _
      accepted checks origins disclosed (bytes_agree algorithms context references first pub trace target same))

/-- The universal canonical answers are exactly the canonical component of
the same complete flat-byte table partition. No alternative table is fixed
or sampled by this identity. -/
theorem answers_split {bound : Nat} (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (enough : blockBound pool first pub ≤ bound) (table : Outside32 bound → Middle) :
    answers pool first pub (FlatAgreement.flatWord table) =
      (CanonicalBlocks.splitTable bound pool first pub enough (CanonicalBlocks.wordTable bound table)).2 := by
  funext fields gate
  rw [CanonicalBlocks.split_inside, CanonicalBlocks.wordTable_apply]
  exact FlatAgreement.flatWord_outer table (CanonicalBlocks.input bound pool first pub enough (fields, gate))

/-- Total representative alternatives have the same length as their
canonical coordinate, including unrealizable labels. -/
theorem alternative_length (hash : Hash256) (admissible : Sighash.Context → Prop)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fields : Fields) (request : Alternative) :
    (AlternativeContexts.query hash admissible fields
      (actualGateContext pool first pub request.val.1) request.val.2).length =
      (block pool first pub fields request.val.1).length := by
  rw [AlternativeContexts.query_length, block_length]

/-- An actual outside-table address. The address itself still depends on
the supplied component hash and its chosen representative. -/
noncomputable def alternativeInput (bound : Nat) (pool : Bytecode.CommitmentPool)
    (first : Nat) (pub : Bytes) (enough : blockBound pool first pub ≤ bound)
    (hash : Hash256) (admissible : Sighash.Context → Prop) (fields : Fields) (request : Alternative) :
    CanonicalBlocks.Other bound pool first pub enough := by
  let input := AlternativeContexts.query hash admissible fields
    (actualGateContext pool first pub request.val.1) request.val.2
  have length : input.length = (block pool first pub fields request.val.1).length :=
    alternative_length hash admissible pool first pub fields request
  have bounded : input.length ≤ bound := length.trans_le ((block_bounded pool first pub fields request.val.1).trans enough)
  have notInner : input.length ≠ 32 := by
    have minimum := block_min_length pool first pub fields request.val.1
    omega
  refine ⟨⟨ofBytes input bounded, notInner⟩, ?_⟩
  rintro ⟨coordinate, same⟩
  apply AlternativeContexts.query_ne_canonical hash admissible pool first pub fields coordinate.1
    (actualGateContext pool first pub request.val.1) coordinate.2 request.property
  exact (congrArg (fun outer : Outside32 bound => bytes outer.val) same).symm

@[simp] theorem alternativeInput_bytes (bound : Nat) (pool : Bytecode.CommitmentPool)
    (first : Nat) (pub : Bytes) (enough : blockBound pool first pub ≤ bound)
    (hash : Hash256) (admissible : Sighash.Context → Prop) (fields : Fields) (request : Alternative) :
    bytes (alternativeInput bound pool first pub enough hash admissible fields request).val.val =
      AlternativeContexts.query hash admissible fields
        (actualGateContext pool first pub request.val.1) request.val.2 := rfl

/-- Alternative values use the outside component of exactly the same table.
This identity does not remove the component-hash dependency of the address. -/
theorem alternatives_split {bound : Nat} (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (enough : blockBound pool first pub ≤ bound) (table : Outside32 bound → Middle)
    (hash : Hash256) (admissible : Sighash.Context → Prop) (fields : Fields) (request : Alternative) :
    alternatives hash admissible pool first pub (FlatAgreement.flatWord table) fields request =
      (CanonicalBlocks.splitTable bound pool first pub enough (CanonicalBlocks.wordTable bound table)).1
        (alternativeInput bound pool first pub enough hash admissible fields request) := by
  rw [CanonicalBlocks.split_other, CanonicalBlocks.wordTable_apply]
  exact FlatAgreement.flatWord_outer table
    (alternativeInput bound pool first pub enough hash admissible fields request).val

/-- Supported receipt-preserving flat simulation supplies the 25 actual
cell equalities. The only new context-refinement alternatives are explicit
component-input collisions and ambiguity of the selected outpoint. -/
theorem completed_hit_or_bad {bound : Nat} {Result : Type} (enough : 32 ≤ bound)
    (client : OracleComp (byteSpec bound) Result) (requested : Result → List (Input bound))
    (source : Input bound → Middle) (table : Outside32 bound → Middle)
    (cache : LazyDoubleHash.Cache (Outside32 bound) Middle)
    (execution : ((evalWithAnswerFn (QueryImpl.ofFn source) client,
        FlatAgreement.byteReceipts enough (shaComplete enough requested client) source), cache) ∈
      support (simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn table))
        (LazyDoubleHashFlat.program (compile bound enough (shaComplete enough requested client)).withQueryLog)))
    (good : cache.failed = false) (algorithms : OracleSoundness.Algorithms)
    (sameSource : ∀ input, source input = algorithms.sha256 (bytes input))
    (admissible : Sighash.Context → Prop) (context : Sighash.Context)
    (valid : context.tx.Serializable) (allowed : admissible context)
    (references : Fin 113 → ReferenceOpening) {first : Nat}
    (supported : first ∈ [55, 56, 57, 58]) (pub : Bytes)
    (trace : WitnessTrace) (openingIndices : Fin 8 → Fin 113) (tagIndices : Fin 3 → Fin 113)
    (openings tags : Finset (Fin 113))
    (accepted : PQSB.TagAccepts 113 openingIndices tagIndices)
    (checks : ECVGates (algorithms.environment context) (encode (finalCode pub))
      (limits first) (fullBytes (referencePool algorithms.scriptHash references) first pub) trace.frames)
    (origins : OpeningReferencesAt references trace.frames openingIndices)
    (disclosed : DisclosedIndices openings tags openingIndices tagIndices)
    (bounded : ∀ query, (queryBytes algorithms.hash256 context
      (referencePool algorithms.scriptHash references) first pub query).length ≤ bound)
    (included : ∀ query ∈ WitnessLocality.queries (traceTypes trace),
      (FlatAgreement.actualInput algorithms context references first pub query (bounded query)).val ∈
        requested (evalWithAnswerFn (QueryImpl.ofFn source) client)) :
    Hit algorithms admissible context references supported pub openings tags (FlatAgreement.flatWord table) ∨
      Bad algorithms.hash256 admissible context :=
  trace_hit_or_bad algorithms admissible context valid allowed references supported pub trace
    openingIndices tagIndices openings tags _ accepted checks origins disclosed
    (FlatAgreement.completed_byte_agreement enough client requested source table cache execution good algorithms
      sameSource context references first pub trace bounded included)

/-- Representatives at the actual selected input index need only the
component-collision branch, even when a supplied transaction has repeated
outpoints. All prior requests and the original authenticated payload remain
attached to the same trace. -/
def IndexedOutcome (algorithms : OracleSoundness.Algorithms) (trace : WitnessTrace)
    (context : Sighash.Context) (references : Fin 113 → ReferenceOpening) {first : Nat}
    (supported : first ∈ [55, 56, 57, 58]) (pub : Bytes) (witness : Stack) : Prop :=
  ∃ payload : OracleDisclosure.Payload, ∃ remaining : List (Fin 113),
    payload.Matches trace witness ∧
    PQSB.tagPoolRunDepth (List.finRange 113) trace.depths =
      some (payload.openingIndices, payload.tagIndices, remaining) ∧
    PQSB.TagAccepts 113 payload.openingIndices payload.tagIndices ∧
    ∀ (count : Nat) (openings tags : Finset (Fin 113))
      (transcript : Introspection.Malleable.Requests (HashChain.Sel 113 1) (HashChain.Val Item Item) count),
      DerivableIndices.PriorRequests (tables algorithms) (secrets references) openings tags transcript →
      (¬ payload.Derivable algorithms transcript) ∨
        (¬ Function.Injective (HashChain.commit (liftTable (tables algorithms)) (secrets references))) ∨
        ∀ target : Bytes → Word,
          (∀ input ∈ byteQueries algorithms context references first pub trace,
            digestWord algorithms input = target input) →
          Hit algorithms (fun other => other.inputIndex.val = context.inputIndex.val) context
            references supported pub openings tags target ∨
          ComponentBad algorithms.hash256 (fun other => other.inputIndex.val = context.inputIndex.val) context

theorem indexed_outcome (algorithms : OracleSoundness.Algorithms) (trace : WitnessTrace)
    (context : Sighash.Context) (serializable : context.tx.Serializable)
    (references : Fin 113 → ReferenceOpening) {first : Nat}
    (supported : first ∈ [55, 56, 57, 58]) (pub : Bytes) (witness : Stack)
    (outcome : LocalOutcome algorithms trace context references first pub witness) :
    IndexedOutcome algorithms trace context references supported pub witness := by
  obtain ⟨payload, remaining, corresponds, indexed, accepted, priorOutcome⟩ := outcome
  refine ⟨payload, remaining, corresponds, indexed, accepted, ?_⟩
  intro count openings tags transcript prior
  rcases priorOutcome count openings tags transcript prior with nonderivable | collision | counted
  · exact Or.inl nonderivable
  · exact Or.inr (Or.inl collision)
  · apply Or.inr
    apply Or.inr
    intro target same
    exact counted_or_collision_at_index algorithms
      (fun other => other.inputIndex.val = context.inputIndex.val) context.inputIndex.val
      (fun _ valid => valid) context serializable rfl references supported pub openings tags target
      (counted _ (bytes_agree algorithms context references first pub trace target same))

/-- Specialize the same authenticated payload to the actual supported flat
run. The source result used to choose completion requests remains unchanged;
the theorem does not assume a local-equality or acceptance-to-Hit interface. -/
theorem indexed_completed {bound : Nat} {Result : Type} (enough : 32 ≤ bound)
    (client : OracleComp (byteSpec bound) Result) (requested : Result → List (Input bound))
    (source : Input bound → Middle) (table : Outside32 bound → Middle)
    (cache : LazyDoubleHash.Cache (Outside32 bound) Middle)
    (execution : ((evalWithAnswerFn (QueryImpl.ofFn source) client,
        FlatAgreement.byteReceipts enough (shaComplete enough requested client) source), cache) ∈
      support (simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn table))
        (LazyDoubleHashFlat.program (compile bound enough (shaComplete enough requested client)).withQueryLog)))
    (good : cache.failed = false) (algorithms : OracleSoundness.Algorithms)
    (sameSource : ∀ input, source input = algorithms.sha256 (bytes input))
    (context : Sighash.Context) (references : Fin 113 → ReferenceOpening) {first : Nat}
    (supported : first ∈ [55, 56, 57, 58]) (pub : Bytes) (trace : WitnessTrace) (witness : Stack)
    (outcome : IndexedOutcome algorithms trace context references supported pub witness)
    (bounded : ∀ query, (queryBytes algorithms.hash256 context
      (referencePool algorithms.scriptHash references) first pub query).length ≤ bound)
    (included : ∀ query ∈ WitnessLocality.queries (traceTypes trace),
      (FlatAgreement.actualInput algorithms context references first pub query (bounded query)).val ∈
        requested (evalWithAnswerFn (QueryImpl.ofFn source) client)) :
    ∃ payload : OracleDisclosure.Payload, ∃ remaining : List (Fin 113),
      payload.Matches trace witness ∧
      PQSB.tagPoolRunDepth (List.finRange 113) trace.depths =
        some (payload.openingIndices, payload.tagIndices, remaining) ∧
      PQSB.TagAccepts 113 payload.openingIndices payload.tagIndices ∧
      ∀ (count : Nat) (openings tags : Finset (Fin 113))
        (transcript : Requests (HashChain.Sel 113 1) (HashChain.Val Item Item) count),
        DerivableIndices.PriorRequests (tables algorithms) (secrets references) openings tags transcript →
        (¬ payload.Derivable algorithms transcript) ∨
          (¬ Function.Injective (HashChain.commit (liftTable (tables algorithms)) (secrets references))) ∨
          Hit algorithms (fun other => other.inputIndex.val = context.inputIndex.val) context
            references supported pub openings tags (FlatAgreement.flatWord table) ∨
          ComponentBad algorithms.hash256 (fun other => other.inputIndex.val = context.inputIndex.val) context := by
  obtain ⟨payload, remaining, corresponds, indexed, accepted, priorOutcome⟩ := outcome
  refine ⟨payload, remaining, corresponds, indexed, accepted, ?_⟩
  intro count openings tags transcript prior
  rcases priorOutcome count openings tags transcript prior with nonderivable | collision | counted
  · exact Or.inl nonderivable
  · exact Or.inr (Or.inl collision)
  · exact Or.inr (Or.inr (counted _ (FlatAgreement.completed_byte_agreement enough client requested
      source table cache execution good algorithms sameSource context references first pub trace bounded included)))

/-- Raw parser/UTXO/P2WSH data and every existing authentication collision
branch are preserved. The universal counted event is attached to exactly the
same selected witness and trace, rather than an independently chosen context. -/
def RawResult (algorithms : OracleSoundness.Algorithms) (references : Fin 113 → ReferenceOpening)
    {first : Nat} (supported : first ∈ [55, 56, 57, 58]) (pub raw : Bytes) (index : Nat)
    (coins : UtxoSet) : Prop :=
  ∃ prepared : Prepared raw index coins,
    prepare raw index coins = some prepared ∧
    prepared.output.script = p2wsh algorithms.sha256
      (fullBytes (referencePool algorithms.scriptHash references) first pub) ∧
    ((∃ (actual : Bytes) (stack : Stack), prepared.wire = stack.reverse ++ [actual] ∧
        actual.length ≤ 10000 ∧ prepared.input.scriptSig = [] ∧
        HashCollision algorithms.sha256 (fullBytes (referencePool algorithms.scriptHash references) first pub) actual) ∨
      ∃ witness : Stack, prepared.wire = witness.reverse ++
          [fullBytes (referencePool algorithms.scriptHash references) first pub] ∧
        prepared.input.scriptSig = [] ∧ prepared.wire.length = 45 ∧
        (∀ item ∈ witness, item.length ≤ 520) ∧
        ∃ trace : WitnessTrace,
          trace.Valid (algorithms.environment prepared.context) (referencePool algorithms.scriptHash references)
            first pub witness ∧
          ((OracleSoundness.Authenticated algorithms trace prepared.context references first pub witness ∧
              IndexedOutcome algorithms trace prepared.context references supported pub witness) ∨
            OpeningCollision algorithms.scriptHash references trace.frames ∨
              OracleSoundness.TagCollision algorithms references witness))

theorem generated_spend_canonical (algorithms : OracleSoundness.Algorithms)
    (references : Fin 113 → ReferenceOpening) {first : Nat}
    (supported : first ∈ [55, 56, 57, 58]) (pub : Bytes) (pubSize : pub.length ≤ 75)
    (raw : Bytes) (index : Nat) (coins : UtxoSet)
    (accepted : OracleSoundness.verifyGenerated algorithms (referencePool algorithms.scriptHash references)
      first pub raw index coins = true) : RawResult algorithms references supported pub raw index coins := by
  obtain ⟨prepared, found, locking, cases⟩ := generated_spend_locality algorithms references
    supported pub pubSize raw index coins accepted
  refine ⟨prepared, found, locking, ?_⟩
  rcases cases with collision | sound
  · exact Or.inl collision
  · obtain ⟨witness, wire, empty, length, items, trace, valid, cases⟩ := sound
    refine Or.inr ⟨witness, wire, empty, length, items, trace, valid, ?_⟩
    rcases cases with authenticated | collision
    · exact Or.inl ⟨authenticated.1, indexed_outcome algorithms trace prepared.context
        (prepared.tx.toSighash_serializable prepared.wellFormed) references supported pub witness authenticated.2⟩
    · exact Or.inr collision

end PQSBImprove.Security.CanonicalHit
