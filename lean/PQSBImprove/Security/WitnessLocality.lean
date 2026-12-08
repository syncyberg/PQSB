/- The counted event needs only the digest cells actually used by an accepted
eight-gate witness. Nine canonical cells and the before/after cells at each
parsed short-signature hash type suffice. Other alternative cells may differ
arbitrarily. The original frame, opening index, points and signature scalars
are retained; locality is proved from ECVGate, not assumed as an interface.

This deterministic lemma does not authenticate prior disclosure or make the
component hash independent of the sampled SHA oracle. Completion accounts for
25 digest calls, including repeats, and preserves the original client result. -/
import PQSBImprove.Transaction.OracleDisclosure
import PQSBImprove.Security.CandidateCompletion
import PQSBImprove.Security.ByteDoubleHash
import PQSBImprove.Transaction.BlockSoundness

namespace PQSBImprove.Security.WitnessLocality
open Selection Segwit Encoding ECDSA Transaction OracleDisclosure FixedQueries
open Curve.DigestSampling OracleComp OracleSpec

def shortType (frame : Frame) : UInt8 :=
  ((parseSignature frame.short).map Signature.hashType).getD 1

def traceTypes (trace : WitnessTrace) (index : Fin 8) : UInt8 :=
  ((trace.frames[index.val]?).map shortType).getD 1

theorem traceTypes_parsed (trace : WitnessTrace) (index : Fin 8) (frame : Frame)
    (short : Signature) (atFrame : trace.frames[index.val]? = some frame)
    (parsed : parseSignature frame.short = some short) :
    traceTypes trace index = short.hashType := by
  simp only [traceTypes, atFrame, Option.map_some, Option.getD_some, shortType, parsed]

/-- Repeated queries are deliberately retained: this is an exact completion
list, not an assumption that the corresponding byte inputs are distinct. -/
def queries (types : Fin 8 → UInt8) : List Query :=
  (List.finRange 9).map (fun index => (index, 1)) ++
    (List.finRange 8).flatMap (fun index =>
      [(index.castSucc, types index), (index.succ, types index)])

@[simp] theorem queries_length (types : Fin 8 → UInt8) : (queries types).length = 25 := by
  simp [queries, List.length_flatMap]

theorem canonical_mem (types : Fin 8 → UInt8) (index : Fin 9) :
    (index, 1) ∈ queries types := by
  apply List.mem_append_left
  exact List.mem_map.mpr ⟨index, List.mem_finRange index, rfl⟩

theorem before_mem (types : Fin 8 → UInt8) (index : Fin 8) :
    (index.castSucc, types index) ∈ queries types := by
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨index, List.mem_finRange index, by simp⟩

theorem after_mem (types : Fin 8 → UInt8) (index : Fin 8) :
    (index.succ, types index) ∈ queries types := by
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨index, List.mem_finRange index, by simp⟩

def Agrees (types : Fin 8 → UInt8) (left right : Table) : Prop :=
  ∀ query ∈ queries types, left query = right query

theorem queryTable_reduce (algorithms : OracleSoundness.Algorithms) (context : Sighash.Context)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (query : Query) :
    reduce (queryTable algorithms context pool first pub query) =
      (algorithms.environment context).message (Sighash.actualGateContext pool first pub query.1)
        query.2 := rfl

attribute [local irreducible] PQSB.pairsD

/-- The same parsed short signature and the same two curve points witness
acceptance after changing every unqueried alternative table cell. -/
theorem gate_locality (algorithms : OracleSoundness.Algorithms) (context : Sighash.Context)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (index : Fin 8)
    (frame : Frame) (reference : ReferenceOpening) (target : Table)
    (opening : frame.opening = reference.bytes)
    (checks : ECVGate (algorithms.environment context)
      (Sighash.actualGateContext pool first pub index.castSucc)
      (Sighash.actualGateContext pool first pub index.succ) (gateLimit first index) frame)
    (same : ∀ query ∈ [(index.castSucc, 1), (index.succ, 1),
        (index.castSucc, shortType frame), (index.succ, shortType frame)],
      queryTable algorithms context pool first pub query = target query) :
    PQSB.RelaxedAccepts Curve.curveData (gateLimit first index)
      (reference.signature.s : ZMod scalarOrder)
      (alternativeAfter (alternativeAnswers target) index)
      (alternativeBefore (alternativeAnswers target) index)
      (reduce (allAnswers target index.succ)) (reduce (allAnswers target index.castSucc)) := by
  obtain ⟨openingSignature, short, a, b, pointA, pointB, openingParsed, shortParsed,
    _, _, _, shortRange, _, _, firstCheck, secondCheck, thirdCheck, fourthCheck, size, _⟩ := checks
  have openingEq := ReferenceOpening.parsed_eq opening openingParsed
  subst openingSignature
  have shortEq : shortType frame = short.hashType := by
    simp only [shortType, shortParsed, Option.map_some, Option.getD_some]
  have beforeAll := congrArg reduce (same (index.castSucc, 1) (by simp))
  have afterAll := congrArg reduce (same (index.succ, 1) (by simp))
  have beforeShort := congrArg reduce (same (index.castSucc, short.hashType) (by simp [shortEq]))
  have afterShort := congrArg reduce (same (index.succ, short.hashType) (by simp [shortEq]))
  simp only [queryTable_reduce] at beforeAll afterAll beforeShort afterShort
  rw [reference.sighashAll, reference.r_cast] at firstCheck thirdCheck
  refine ⟨pointA, pointB, short.r, short.s, ⟨short.hashType.toNat, short.hashType.toNat_lt⟩,
    shortRange.1, shortRange.2.1, shortRange.2.2.1, shortRange.2.2.2, size.le, ?_, ?_, ?_, ?_⟩
  · rw [beforeAll] at firstCheck
    exact firstCheck
  · rw [afterAll] at thirdCheck
    exact thirdCheck
  · change PQSB.ECV _ _ _
      (PQSB.dig (alternativeScalars (alternativeAnswers target) index.castSucc) _
        (reduce (allAnswers target index.castSucc))) _ _
    rw [dig_alternativeScalars]
    simp only [UInt8.ofNat_toNat]
    rw [beforeShort] at secondCheck
    exact secondCheck
  · change PQSB.ECV _ _ _
      (PQSB.dig (alternativeScalars (alternativeAnswers target) index.succ) _
        (reduce (allAnswers target index.succ))) _ _
    rw [dig_alternativeScalars]
    simp only [UInt8.ofNat_toNat]
    rw [afterShort] at fourthCheck
    exact fourthCheck

/-- The finite agreement condition is extracted from the same accepted trace,
with no existential replacement of short-signature hash-type bytes. -/
theorem trace_locality (algorithms : OracleSoundness.Algorithms) (context : Sighash.Context)
    (references : Fin 113 → ReferenceOpening) (first : Nat) (pub : Bytes)
    (trace : WitnessTrace) (openingIndices : Fin 8 → Fin 113) (target : Table)
    (checks : ECVGates (algorithms.environment context) (encode (finalCode pub))
      (limits first) (fullBytes (referencePool algorithms.scriptHash references) first pub) trace.frames)
    (origins : OpeningReferencesAt references trace.frames openingIndices)
    (same : Agrees (traceTypes trace)
      (queryTable algorithms context (referencePool algorithms.scriptHash references) first pub) target) :
    ∀ index : Fin 8, PQSB.RelaxedAccepts Curve.curveData (gateLimit first index)
      ((references (openingIndices index)).signature.s : ZMod scalarOrder)
      (alternativeAfter (alternativeAnswers target) index)
      (alternativeBefore (alternativeAnswers target) index)
      (reduce (allAnswers target index.succ)) (reduce (allAnswers target index.castSucc)) := by
  intro index
  obtain ⟨frame, atFrame, opening⟩ := origins index
  obtain ⟨limit, atLimit, gate⟩ := checks.at atFrame
  have limitEq : limit = gateLimit first index :=
    Option.some.inj (atLimit.symm.trans (gateLimit_at first index))
  subst limit
  apply gate_locality algorithms context _ first pub index frame
    (references (openingIndices index)) target opening gate
  have typeEq : traceTypes trace index = shortType frame := by
    simp only [traceTypes, atFrame, Option.map_some, Option.getD_some]
  intro query member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact same _ (canonical_mem _ _)
  · exact same _ (canonical_mem _ _)
  · exact same _ (typeEq ▸ before_mem (traceTypes trace) index)
  · exact same _ (typeEq ▸ after_mem (traceTypes trace) index)

/-- Only the 25 listed cells need agree to transfer prior-event membership.
The selected disclosure indices and their arrangement are unchanged. -/
theorem counted_locality (algorithms : OracleSoundness.Algorithms) (context : Sighash.Context)
    (references : Fin 113 → ReferenceOpening) (first : Nat) (pub : Bytes)
    (trace : WitnessTrace) (openingIndices : Fin 8 → Fin 113) (tagIndices : Fin 3 → Fin 113)
    (openings tags : Finset (Fin 113)) (target : Table)
    (accepted : PQSB.TagAccepts 113 openingIndices tagIndices)
    (checks : ECVGates (algorithms.environment context) (encode (finalCode pub))
      (limits first) (fullBytes (referencePool algorithms.scriptHash references) first pub) trace.frames)
    (origins : OpeningReferencesAt references trace.frames openingIndices)
    (disclosed : DisclosedIndices openings tags openingIndices tagIndices)
    (same : Agrees (traceTypes trace)
      (queryTable algorithms context (referencePool algorithms.scriptHash references) first pub) target) :
    target ∈ successes (queryEvents references first openings tags) := by
  classical
  simp only [successes, Finset.mem_filter, Finset.mem_univ, true_and]
  change _ ∈ (openings.powersetCard 8).biUnion _
  apply Finset.mem_biUnion.mpr
  refine ⟨Finset.univ.image openingIndices, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
  · intro selected member
    obtain ⟨index, _, rfl⟩ := Finset.mem_image.mp member
    exact disclosed.1 index
  · rw [Finset.card_image_of_injective _ (PQSB.injective_of_tagAccepts accepted),
      Finset.card_univ, Fintype.card_fin]
  · simp only [Curve.TaggedDigestSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨openingIndices, tagIndices,
      ⟨PQSB.injective_of_tagAccepts accepted, rfl, PQSB.injective_tags_of_tagAccepts accepted,
        disclosed.2, accepted⟩,
      trace_locality algorithms context references first pub trace openingIndices target checks origins same⟩

open Introspection.Malleable TypedHashChain

/-- The authenticated payload is chosen once from the actual trace. Its same
prior-derivability branch transfers to every locally agreeing target table. -/
def LocalOutcome (algorithms : OracleSoundness.Algorithms) (trace : WitnessTrace)
    (context : Sighash.Context) (references : Fin 113 → ReferenceOpening)
    (first : Nat) (pub : Bytes) (witness : Stack) : Prop :=
  ∃ payload : OracleDisclosure.Payload, ∃ remaining : List (Fin 113),
    payload.Matches trace witness ∧
    PQSB.tagPoolRunDepth (List.finRange 113) trace.depths =
      some (payload.openingIndices, payload.tagIndices, remaining) ∧
    PQSB.TagAccepts 113 payload.openingIndices payload.tagIndices ∧
    ∀ (count : Nat) (openings tags : Finset (Fin 113))
      (transcript : Requests (HashChain.Sel 113 1) (HashChain.Val Item Item) count),
      DerivableIndices.PriorRequests (tables algorithms) (secrets references)
        openings tags transcript →
      (¬ payload.Derivable algorithms transcript) ∨
        (¬ Function.Injective (HashChain.commit (liftTable (tables algorithms)) (secrets references))) ∨
        ∀ target : Table, Agrees (traceTypes trace)
          (queryTable algorithms context (referencePool algorithms.scriptHash references) first pub) target →
          target ∈ successes (queryEvents references first openings tags)

attribute [local irreducible] Curve.affineFiber Curve.reducedFiber Curve.curveData
  PQSB.tagArrangementCount PQSB.arrNum PQSB.IsTagArrangement PQSB.RelaxedAccepts
attribute [local irreducible] successes queryEvents

theorem authenticated_locality (algorithms : OracleSoundness.Algorithms) (trace : WitnessTrace)
    (context : Sighash.Context) (references : Fin 113 → ReferenceOpening)
    (first : Nat) (pub : Bytes) (witness : Stack)
    (valid : trace.Valid (algorithms.environment context) (referencePool algorithms.scriptHash references)
      first pub witness)
    (authenticated : OracleSoundness.Authenticated algorithms trace context references first pub witness) :
    LocalOutcome algorithms trace context references first pub witness := by
  classical
  obtain ⟨openingIndices, tagIndices, remaining, indexed, accepted, openingOrigins, tagOrigins, _⟩ := authenticated
  let payload := referencePayload algorithms references openingIndices tagIndices
  refine ⟨payload, remaining,
    referencePayload_matches algorithms references openingIndices tagIndices trace witness openingOrigins tagOrigins,
    indexed, accepted, ?_⟩
  intro count openings tags transcript prior
  by_cases derived : payload.Derivable algorithms transcript
  · by_cases unique : Function.Injective (HashChain.commit (liftTable (tables algorithms)) (secrets references))
    · have disclosed := referencePayload_disclosed algorithms references openingIndices tagIndices
        openings tags transcript prior unique derived
      apply Or.inr
      apply Or.inr
      intro target same
      exact counted_locality algorithms context references first pub
        trace openingIndices tagIndices openings tags target accepted valid.2.2.2.1 openingOrigins disclosed same
    · exact Or.inr (Or.inl unique)
  · exact Or.inl derived

/-- Full raw spending data remain attached to the same Prepared object. The
P2WSH, opening/tag authentication and terminal-commitment collision branches
are retained; no collision-resistance or ledger-validity premise is added. -/
def RawLocalResult (algorithms : OracleSoundness.Algorithms) (references : Fin 113 → ReferenceOpening)
    (first : Nat) (pub raw : Bytes) (index : Nat) (coins : UtxoSet) : Prop :=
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
              LocalOutcome algorithms trace prepared.context references first pub witness) ∨
            OpeningCollision algorithms.scriptHash references trace.frames ∨
              OracleSoundness.TagCollision algorithms references witness))

theorem generated_spend_locality (algorithms : OracleSoundness.Algorithms)
    (references : Fin 113 → ReferenceOpening) {first : Nat}
    (supported : first ∈ [55, 56, 57, 58]) (pub : Bytes) (pubSize : pub.length ≤ 75)
    (raw : Bytes) (index : Nat) (coins : UtxoSet)
    (accepted : OracleSoundness.verifyGenerated algorithms (referencePool algorithms.scriptHash references)
      first pub raw index coins = true) : RawLocalResult algorithms references first pub raw index coins := by
  obtain ⟨prepared, found, locking, cases⟩ := OracleSoundness.generated_spend_authenticated algorithms references
    supported pub pubSize raw index coins accepted
  refine ⟨prepared, found, locking, ?_⟩
  rcases cases with collision | sound
  · exact Or.inl collision
  · obtain ⟨witness, wire, empty, length, items, trace, valid, cases⟩ := sound
    refine Or.inr ⟨witness, wire, empty, length, items, trace, valid, ?_⟩
    rcases cases with authenticated | collision
    · exact Or.inl ⟨authenticated,
        authenticated_locality algorithms trace prepared.context references first pub witness valid authenticated⟩
    · exact Or.inr collision

section Completion
variable {Input Value Result : Type}

def probeList : List Input → OracleComp (OracleSpec.ofFn (fun _ : Input => Value)) Unit
  | [] => pure ()
  | input :: rest => do
      let _ ← (OracleSpec.ofFn (fun _ : Input => Value)).query input
      probeList rest

@[simp] theorem probeList_eval (inputs : List Input) (table : Input → Value) :
    evalWithAnswerFn (QueryImpl.ofFn table) (probeList inputs) = () := by
  induction inputs with
  | nil => rfl
  | cons input rest ih => simp only [probeList, ih]

theorem probeList_log (inputs : List Input) (table : Input → Value) :
    tableQueryLog (probeList inputs) table = inputs.map (fun input => ⟨input, table input⟩) := by
  induction inputs with
  | nil => rfl
  | cons input rest ih => simpa only [probeList, tableQueryLog_query_bind, List.map_cons] using congrArg _ ih

theorem probeList_bound (inputs : List Input) :
    IsTotalQueryBound (probeList (Value := Value) inputs) inputs.length := by
  induction inputs with
  | nil => trivial
  | cons input rest ih =>
    simpa only [probeList, List.length_cons, Nat.add_comm] using
      isTotalQueryBound_bind (by simp [IsTotalQueryBound] : IsTotalQueryBound
        (liftM ((OracleSpec.ofFn (fun _ : Input => Value)).query input) :
          OracleComp (OracleSpec.ofFn (fun _ : Input => Value)) Value) 1) (fun _ => ih)

/-- Completion follows the returned output, including a possible failure
result represented by an empty list. All added answers are discarded. -/
def complete (requested : Result → List Input)
    (client : OracleComp (OracleSpec.ofFn (fun _ : Input => Value)) Result) :
    OracleComp (OracleSpec.ofFn (fun _ : Input => Value)) Result := do
  let result ← client
  let _ ← probeList (requested result)
  pure result

theorem complete_eval (requested : Result → List Input)
    (client : OracleComp (OracleSpec.ofFn (fun _ : Input => Value)) Result) (table : Input → Value) :
    evalWithAnswerFn (QueryImpl.ofFn table) (complete requested client) =
      evalWithAnswerFn (QueryImpl.ofFn table) client := by
  simp only [complete, evalWithAnswerFn_bind, evalWithAnswerFn_pure]

theorem complete_log (requested : Result → List Input)
    (client : OracleComp (OracleSpec.ofFn (fun _ : Input => Value)) Result) (table : Input → Value) :
    tableQueryLog (complete requested client) table = tableQueryLog client table ++
      (requested (evalWithAnswerFn (QueryImpl.ofFn table) client)).map (fun input => ⟨input, table input⟩) := by
  simp only [complete, tableQueryLog_bind, tableQueryLog_pure, List.append_nil, probeList_log]

theorem complete_log_contains (requested : Result → List Input)
    (client : OracleComp (OracleSpec.ofFn (fun _ : Input => Value)) Result) (table : Input → Value)
    (input : Input) (member : input ∈ requested (evalWithAnswerFn (QueryImpl.ofFn table) client)) :
    ⟨input, table input⟩ ∈ tableQueryLog (complete requested client) table := by
  rw [complete_log]
  exact List.mem_append_right _ (List.mem_map.mpr ⟨input, member, rfl⟩)

theorem complete_bound (requested : Result → List Input)
    (client : OracleComp (OracleSpec.ofFn (fun _ : Input => Value)) Result)
    (queries extra : Nat) (bounded : IsTotalQueryBound client queries)
    (length : ∀ result, (requested result).length ≤ extra) :
    IsTotalQueryBound (complete requested client) (queries + extra) := by
  apply isTotalQueryBound_bind bounded
  intro result
  have remaining : IsTotalQueryBound
      (probeList (Value := Value) (requested result) >>= fun _ => pure result) (extra + 0) :=
    isTotalQueryBound_bind ((probeList_bound (Value := Value) (requested result)).mono (length result))
      (fun _ => trivial)
  simpa only [Nat.add_zero] using remaining

/-- A coupling that preserves the completed transcript supplies agreement on
every requested cell, including cells first queried after the original return. -/
theorem agreement_of_completed_log (requested : Result → List Input)
    (client : OracleComp (OracleSpec.ofFn (fun _ : Input => Value)) Result)
    (source target : Input → Value)
    (same : ∀ entry ∈ tableQueryLog (complete requested client) source, source entry.1 = target entry.1) :
    ∀ input ∈ requested (evalWithAnswerFn (QueryImpl.ofFn source) client), source input = target input := by
  intro input member
  exact same ⟨input, source input⟩ (complete_log_contains requested client source input member)

end Completion

def byteQueries (algorithms : OracleSoundness.Algorithms) (context : Sighash.Context)
    (references : Fin 113 → ReferenceOpening) (first : Nat) (pub : Bytes) (trace : WitnessTrace) : List Bytes :=
  (queries (traceTypes trace)).map
    (queryBytes algorithms.hash256 context (referencePool algorithms.scriptHash references) first pub)

@[simp] theorem byteQueries_length (algorithms : OracleSoundness.Algorithms) (context : Sighash.Context)
    (references : Fin 113 → ReferenceOpening) (first : Nat) (pub : Bytes) (trace : WitnessTrace) :
    (byteQueries algorithms context references first pub trace).length = 25 := by
  simp [byteQueries]

def digestWord (algorithms : OracleSoundness.Algorithms) (input : Bytes) : Word :=
  DoubleHashCandidates.word (algorithms.hash256 input)

theorem queryTable_word (algorithms : OracleSoundness.Algorithms) (context : Sighash.Context)
    (references : Fin 113 → ReferenceOpening) (first : Nat) (pub : Bytes) (query : Query) :
    queryTable algorithms context (referencePool algorithms.scriptHash references) first pub query =
      digestWord algorithms (queryBytes algorithms.hash256 context
        (referencePool algorithms.scriptHash references) first pub query) := by
  apply Fin.ext
  rfl

/-- Agreement is on actual bytes. If two listed inputs coincide, both read
the same cell; no new independent oracle coordinate is introduced. -/
theorem bytes_agree (algorithms : OracleSoundness.Algorithms) (context : Sighash.Context)
    (references : Fin 113 → ReferenceOpening) (first : Nat) (pub : Bytes) (trace : WitnessTrace)
    (target : Bytes → Word)
    (same : ∀ input ∈ byteQueries algorithms context references first pub trace,
      digestWord algorithms input = target input) :
    Agrees (traceTypes trace)
      (queryTable algorithms context (referencePool algorithms.scriptHash references) first pub)
      (fun query => target (queryBytes algorithms.hash256 context
        (referencePool algorithms.scriptHash references) first pub query)) := by
  intro query member
  rw [queryTable_word]
  exact same _ (List.mem_map.mpr ⟨query, member, rfl⟩)

/-- The conservative raw-SHA completion cost is 50: every one of the 25
listed digest requests uses the actual two-step byte oracle route. -/
theorem sha_probe_bound {bound : Nat} (enough : 32 ≤ bound)
    (input : Query → ByteDoubleHash.Input bound) (trace : WitnessTrace) :
    IsTotalQueryBound
      (simulateQ (⟨fun item => ByteDoubleHash.digest enough item⟩ :
        QueryImpl (OracleSpec.ofFn (fun _ : ByteDoubleHash.Input bound => Middle))
          (OracleComp (ByteDoubleHash.byteSpec bound)))
        (probeList ((queries (traceTypes trace)).map input))) 50 := by
  have bounded := (probeList_bound (Value := Middle) ((queries (traceTypes trace)).map input)).simulateQ_of_step_le
    (impl := (⟨fun item => ByteDoubleHash.digest enough item⟩ :
      QueryImpl (OracleSpec.ofFn (fun _ : ByteDoubleHash.Input bound => Middle))
        (OracleComp (ByteDoubleHash.byteSpec bound)))) (fun item => ByteDoubleHash.digest_budget enough item)
  simpa only [List.length_map, queries_length] using bounded

def shaRoute {bound : Nat} (enough : 32 ≤ bound) :
    QueryImpl (OracleSpec.ofFn (fun _ : ByteDoubleHash.Input bound => Middle))
      (OracleComp (ByteDoubleHash.byteSpec bound)) :=
  ⟨fun item => ByteDoubleHash.digest enough item⟩

def shaComplete {bound : Nat} {Result : Type} (enough : 32 ≤ bound)
    (requested : Result → List (ByteDoubleHash.Input bound))
    (client : OracleComp (ByteDoubleHash.byteSpec bound) Result) :
    OracleComp (ByteDoubleHash.byteSpec bound) Result := do
  let result ← client
  let _ ← simulateQ (shaRoute enough) (probeList (requested result))
  pure result

theorem sha_complete_eval {bound : Nat} {Result : Type} (enough : 32 ≤ bound)
    (requested : Result → List (ByteDoubleHash.Input bound))
    (client : OracleComp (ByteDoubleHash.byteSpec bound) Result)
    (table : ByteDoubleHash.Input bound → Middle) :
    evalWithAnswerFn (QueryImpl.ofFn table) (shaComplete enough requested client) =
      evalWithAnswerFn (QueryImpl.ofFn table) client := by
  simp only [shaComplete, evalWithAnswerFn_bind, evalWithAnswerFn_pure]

/-- Q counts the original raw SHA accesses. The completion performs at most
25 composed digests, hence at most 50 additional accesses to that same oracle. -/
theorem sha_complete_bound {bound : Nat} {Result : Type} (enough : 32 ≤ bound)
    (requested : Result → List (ByteDoubleHash.Input bound))
    (client : OracleComp (ByteDoubleHash.byteSpec bound) Result)
    (queries : Nat) (bounded : IsTotalQueryBound client queries)
    (length : ∀ result, (requested result).length ≤ 25) :
    IsTotalQueryBound (shaComplete enough requested client) (queries + 50) := by
  apply isTotalQueryBound_bind bounded
  intro result
  have probeBound : IsTotalQueryBound (simulateQ (shaRoute enough) (probeList (requested result))) 50 := by
    have localBound := (probeList_bound (Value := Middle) (requested result)).simulateQ_of_step_le
      (impl := shaRoute enough) (fun item => ByteDoubleHash.digest_budget enough item)
    exact localBound.mono (by have := length result; omega)
  have remaining : IsTotalQueryBound
      (simulateQ (shaRoute enough) (probeList (requested result)) >>= fun _ => pure result) (50 + 0) :=
    isTotalQueryBound_bind probeBound (fun _ => trivial)
  exact remaining

/-- The raw completion transcript contains both actual SHA calls per input;
the second query uses the first answer from this very same table. -/
theorem sha_probe_log {bound : Nat} (enough : 32 ≤ bound)
    (inputs : List (ByteDoubleHash.Input bound)) (table : ByteDoubleHash.Input bound → Middle) :
    tableQueryLog (simulateQ (shaRoute enough) (probeList inputs)) table =
      inputs.flatMap (fun input => [⟨input, table input⟩,
        ⟨ByteDoubleHash.encoded enough (table input), table (ByteDoubleHash.encoded enough (table input))⟩]) := by
  rw [tableQueryLog_simulateQ, probeList_log]
  simp only [List.flatMap_map, shaRoute, ByteDoubleHash.digest_log]

theorem sha_complete_log {bound : Nat} {Result : Type} (enough : 32 ≤ bound)
    (requested : Result → List (ByteDoubleHash.Input bound))
    (client : OracleComp (ByteDoubleHash.byteSpec bound) Result)
    (table : ByteDoubleHash.Input bound → Middle) :
    tableQueryLog (shaComplete enough requested client) table = tableQueryLog client table ++
      (requested (evalWithAnswerFn (QueryImpl.ofFn table) client)).flatMap (fun input =>
        [⟨input, table input⟩, ⟨ByteDoubleHash.encoded enough (table input),
          table (ByteDoubleHash.encoded enough (table input))⟩]) := by
  simp only [shaComplete, tableQueryLog_bind, tableQueryLog_pure, List.append_nil, sha_probe_log]

/-- Exact byte-table specialization of the block model. Representative
preservation is still an explicit deterministic obligation; it follows from
the existing nonce or component-collision/duplicate-index theorems. -/
theorem table_eq_block {Index : Type} (family : TransactionBlocks.Family Index)
    (target : Bytes → Word) (index : Index)
    (preserved : ∀ gate hashType, family.query index gate hashType =
      family.query (TransactionBlocks.representative (TransactionBlocks.keyOf family index)) gate hashType) :
    (fun query : Query => target (family.query index query.1 query.2)) =
      combine (TransactionBlocks.alternatives family target (TransactionBlocks.keyOf family index))
        (TransactionBlocks.allAnswers family target (TransactionBlocks.keyOf family index)) := by
  funext query
  by_cases one : query.2 = 1
  · rcases query with ⟨gate, hashType⟩
    change hashType = 1 at one
    subst hashType
    rfl
  · simp only [combine, one, ↓reduceDIte, TransactionBlocks.alternatives,
      TransactionBlocks.alternativeBytes]
    rw [preserved query.1 query.2]

def oracleFamily {Index : Type} (algorithms : OracleSoundness.Algorithms)
    (contexts : Index → Sighash.Context) (references : Fin 113 → ReferenceOpening)
    (first : Nat) (pub : Bytes) : TransactionBlocks.Family Index :=
  ⟨algorithms.hash256, contexts, referencePool algorithms.scriptHash references, first, pub⟩

/-- The target may be the independent flat table. Only actual listed byte
responses are transferred; no equality of unqueried alternative cells or
independence of the supplied component-hash function is asserted here. -/
theorem block_hit_of_local_agreement {Index : Type} (algorithms : OracleSoundness.Algorithms)
    (contexts : Index → Sighash.Context) (references : Fin 113 → ReferenceOpening)
    {first : Nat} (supported : first ∈ [55, 56, 57, 58]) (pub : Bytes) (index : Index)
    (trace : WitnessTrace) (openingIndices : Fin 8 → Fin 113) (tagIndices : Fin 3 → Fin 113)
    (openings tags : Finset (Fin 113)) (target : Bytes → Word)
    (accepted : PQSB.TagAccepts 113 openingIndices tagIndices)
    (checks : ECVGates (algorithms.environment (contexts index)) (encode (finalCode pub))
      (limits first) (fullBytes (referencePool algorithms.scriptHash references) first pub) trace.frames)
    (origins : OpeningReferencesAt references trace.frames openingIndices)
    (disclosed : DisclosedIndices openings tags openingIndices tagIndices)
    (same : ∀ input ∈ byteQueries algorithms (contexts index) references first pub trace,
      digestWord algorithms input = target input)
    (preserved : ∀ gate hashType, (oracleFamily algorithms contexts references first pub).query index gate hashType =
      (oracleFamily algorithms contexts references first pub).query
        (TransactionBlocks.representative
          (TransactionBlocks.keyOf (oracleFamily algorithms contexts references first pub) index)) gate hashType) :
    AdaptiveBlocks.Hit (fun _ => countingParameters references supported openings tags)
      (TransactionBlocks.alternatives (oracleFamily algorithms contexts references first pub) target)
      (TransactionBlocks.keyOf (oracleFamily algorithms contexts references first pub) index)
      (TransactionBlocks.allAnswers (oracleFamily algorithms contexts references first pub) target) := by
  classical
  have member := counted_locality algorithms (contexts index) references first pub trace
    openingIndices tagIndices openings tags _ accepted checks origins disclosed
    (bytes_agree algorithms (contexts index) references first pub trace target same)
  change (fun query : Query => target ((oracleFamily algorithms contexts references first pub).query
    index query.1 query.2)) ∈ successes (queryEvents references first openings tags) at member
  rw [table_eq_block _ target index preserved] at member
  simp only [successes, Finset.mem_filter, Finset.mem_univ, true_and,
    allAnswers_combine, alternativeAnswers_combine] at member
  simpa only [AdaptiveBlocks.Hit, AdaptiveBlocks.event, countingParameters, queryEvents] using member

end PQSBImprove.Security.WitnessLocality
