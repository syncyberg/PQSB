/- The same accepted raw transaction authenticates the exact indexed transcript
and satisfies the concrete-curve predicate counted by the upstream theorem.
Counting is conditional on fixed disclosure sets and alternative digest tables;
it is not, by itself, a random-oracle or quantum unforgeability statement. -/
module
public import PQSBImprove.Transaction.Soundness
public import PQSBImprove.Segwit.Disclosure
public import PQSBImprove.Segwit.Resources
public import PQSBImprove.Curve.DisclosureBounds

@[expose] public section
namespace PQSBImprove.Transaction
open Selection Segwit ECDSA

attribute [local irreducible] PQSB.pairsD
attribute [local irreducible] Curve.affineFiber Curve.reducedFiber Curve.curveData
attribute [local irreducible] PQSB.tagArrangementCount PQSB.arrNum PQSB.IsTagArrangement PQSB.RelaxedAccepts

/-- One transcript carries all witnesses from the full script theorem. -/
structure WitnessTrace where
  beforeGates : Stack
  frames : List Frame
  signature : Bytes
  depths : Fin 8 → Nat
  openings : Fin 8 → Bytes
  tags : Fin 3 → Bytes
  rest : Stack
  selectedStack : Stack
  raws : List Int

def WitnessTrace.Valid (trace : WitnessTrace) (environment : Environment Curve.Point)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (witness : Stack) : Prop :=
  trace.frames.length = 8 ∧ witness.length = 44 ∧
  trace.beforeGates = trace.frames.flatMap Frame.stack ++ [trace.signature] ∧
  ECVGates environment (encode (finalCode pub)) (limits first) (fullBytes pool first pub) trace.frames ∧
  SpendSignature environment
    (finalContext (limits first) (fullBytes pool first pub) (encode (finalCode pub))) trace.signature pub ∧
  Eval ScriptNum.codec environment.backend.crypto.hash
    (Bytecode.signatureSemantics (environment.backend.crypto.atContext (fullBytes pool first pub))
      (environment.backend.key_length _))
    (programCode selectionProgram) (Bytecode.poolBytes pool ++ witness) trace.selectedStack ∧
  Execution ScriptNum.decode environment.backend.crypto.hash selectionProgram
    (Bytecode.poolBytes pool ++ witness) trace.selectedStack trace.raws (selectedOrder trace.openings trace.tags) ∧
  PQSB.tagPoolRunDepth (Bytecode.poolBytes pool) trace.depths = some (trace.openings, trace.tags, trace.rest) ∧
  WitnessRun environment.backend.crypto.hash (selectionWitnessActions trace.openings trace.tags) witness trace.beforeGates ∧
  OpeningsBound environment.backend.crypto.hash witness trace.frames trace.openings ∧
  TagsBound environment.backend.crypto.hash witness trace.tags

theorem FixedSoundness.trace {environment : Environment Curve.Point}
    {pool : Bytecode.CommitmentPool} {first : Nat} {pub : Bytes} {witness : Stack}
    (sound : FixedSoundness environment pool first pub witness) :
    ∃ trace : WitnessTrace, trace.Valid environment pool first pub witness := by
  obtain ⟨before, frames, signature, depths, openings, tags, rest, selected, raws, facts⟩ := sound
  exact ⟨⟨before, frames, signature, depths, openings, tags, rest, selected, raws⟩, facts⟩

/-- This is the exact upstream predicate, with all short-signature hash-type
tables taken from the transaction's actual gate contexts. -/
noncomputable def countedDigests (environment : Environment Curve.Point)
    (references : Fin 113 → ReferenceOpening) (first : Nat) (before tail : Bytes)
    (openings tags : Finset (Fin 113)) : Finset (Fin 9 → ZMod Encoding.scalarOrder) :=
  Curve.TaggedDigestSet (gateLimit first) (fun i => (references i).signature.s)
    (otherGateMessagesAfter environment first before tail)
    (otherGateMessagesBefore environment first before tail) openings tags

theorem countedDigests_bound (environment : Environment Curve.Point)
    (references : Fin 113 → ReferenceOpening) {first : Nat}
    (supported : first ∈ [55, 56, 57, 58]) (before tail : Bytes)
    (openings tags : Finset (Fin 113)) :
    (countedDigests environment references first before tail openings tags).card ≤
      PQSB.arrNum (PQSB.tagArrangementCount 113 openings tags) (gateLimit first) := by
  exact Curve.taggedDigestSet_card (n := 113) (gateLimit first) (gateLimit_le supported)
    (fun i => ((references i).signature.s : ZMod Encoding.scalarOrder))
    (otherGateMessagesAfter environment first before tail)
    (otherGateMessagesBefore environment first before tail) openings tags

/-- Authentication and counting refer to the same original positions, actual
frames, and separator contexts as the full script execution trace. -/
def WitnessTrace.Authenticated (trace : WitnessTrace) (environment : Environment Curve.Point)
    (references : Fin 113 → ReferenceOpening) (first : Nat) (pub : Bytes) (witness : Stack) : Prop :=
  ∃ openingIndices : Fin 8 → Fin 113, ∃ tagIndices : Fin 3 → Fin 113,
    ∃ remaining : List (Fin 113),
      PQSB.tagPoolRunDepth (List.finRange 113) trace.depths = some (openingIndices, tagIndices, remaining) ∧
      PQSB.TagAccepts 113 openingIndices tagIndices ∧
      OpeningReferencesAt references trace.frames openingIndices ∧
      TagReferencesAt references witness tagIndices ∧
      let before := fullBytes (referencePool Hash.scriptHash references) first pub
      let tail := encode (finalCode pub)
      let openings := Finset.univ.image openingIndices
      let tags := Finset.univ.image tagIndices
      canonicalGateMessages environment first before tail ∈
        countedDigests environment references first before tail openings tags ∧
      (countedDigests environment references first before tail openings tags).card ≤
        PQSB.arrNum (PQSB.tagArrangementCount 113 openings tags) (gateLimit first)

theorem WitnessTrace.authenticate_or_collision (trace : WitnessTrace) (context : Sighash.Context)
    (references : Fin 113 → ReferenceOpening) {first : Nat}
    (supported : first ∈ [55, 56, 57, 58]) (pub : Bytes) (witness : Stack)
    (valid : trace.Valid (concreteEnvironment context) (referencePool Hash.scriptHash references)
      first pub witness) :
    trace.Authenticated (concreteEnvironment context) references first pub witness ∨
      OpeningCollision Hash.scriptHash references trace.frames ∨ TagCollision references witness := by
  classical
  obtain ⟨_, _, _, checks, _, _, _, run, _, openings, tags⟩ := valid
  obtain ⟨openingIndices, tagIndices, remaining, indexed, accepted, origins⟩ :=
    indexed_authentication_or_collision references run openings tags
  rcases origins with ⟨openingOrigins, tagOrigins⟩ | collision
  · left
    refine ⟨openingIndices, tagIndices, remaining, indexed, accepted, openingOrigins, tagOrigins, ?_, ?_⟩
    · simp only [countedDigests, Curve.TaggedDigestSet, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact indexed_tagged_predicate Hash.scriptHash Hash.hash256 context references
        openingIndices tagIndices accepted checks openingOrigins
    · exact countedDigests_bound (concreteEnvironment context) references supported _ _ _ _
  · exact Or.inr collision

/-- Every successful prefix of the same decoded script satisfies the relevant
v0 stack, element, script-size, and non-push opcode bounds. This is a theorem
about the concrete reference execution, not a C++ refinement certificate. -/
theorem WitnessTrace.resource_limits (trace : WitnessTrace) (context : Sighash.Context)
    (pool : Bytecode.CommitmentPool) {first : Nat}
    (supported : first ∈ [55, 56, 57, 58]) (pub : Bytes) (pubBound : pub.length ≤ 75)
    (witness : Stack) (valid : trace.Valid (concreteEnvironment context) pool first pub witness)
    (items : Resources.ItemsBounded witness) {code : List Token}
    (decoded : Segwit.decode (fullBytes pool first pub) = some code)
    (count : Nat) {output : State}
    (accepted : run (concreteEnvironment context).backend.crypto (code.take count)
      ⟨witness, fullBytes pool first pub⟩ = some output) :
    (fullBytes pool first pub).length < 10000 ∧
      Resources.tokenOpcodeCount (code.take count) ≤ 201 ∧
      output.stack.length ≤ 1000 ∧ Resources.ItemsBounded output.stack := by
  apply Resources.full_prefix_limits _ ?_ pool supported pub pubBound witness valid.2.1
    items decoded count accepted
  intro mode bytes
  change (List.ofFn (Hash.scriptHash mode bytes)).length ≤ 520
  simp

/-- An arbitrary fixed prior release either accounts for the exact selected
occurrences or the transcript recovers an undisclosed occurrence. The latter
event needs a separate knowledge/preimage-security reduction. -/
def WitnessTrace.PriorOutcome (trace : WitnessTrace) (environment : Environment Curve.Point)
    (references : Fin 113 → ReferenceOpening) (first : Nat) (pub : Bytes) (witness : Stack)
    (openings tags : Finset (Fin 113)) : Prop :=
  ∃ openingIndices : Fin 8 → Fin 113, ∃ tagIndices : Fin 3 → Fin 113,
    ∃ remaining : List (Fin 113),
      PQSB.tagPoolRunDepth (List.finRange 113) trace.depths = some (openingIndices, tagIndices, remaining) ∧
      PQSB.TagAccepts 113 openingIndices tagIndices ∧
      OpeningReferencesAt references trace.frames openingIndices ∧
      TagReferencesAt references witness tagIndices ∧
      (UndisclosedIndex openings tags openingIndices tagIndices ∨
        DisclosedIndices openings tags openingIndices tagIndices ∧
        let before := fullBytes (referencePool Hash.scriptHash references) first pub
        let tail := encode (finalCode pub)
        let candidates := Curve.PriorDigestSet (gateLimit first) (fun j => (references j).signature.s)
          (otherGateMessagesAfter environment first before tail)
          (otherGateMessagesBefore environment first before tail) openings tags
        canonicalGateMessages environment first before tail ∈ candidates ∧
          candidates.card ≤ ∑ selected ∈ openings.powersetCard 8,
            PQSB.arrNum (PQSB.tagArrangementCount 113 selected (openings ∪ tags)) (gateLimit first))

theorem WitnessTrace.prior_outcome (trace : WitnessTrace) (context : Sighash.Context)
    (references : Fin 113 → ReferenceOpening) {first : Nat}
    (supported : first ∈ [55, 56, 57, 58]) (pub : Bytes) (witness : Stack)
    (valid : trace.Valid (concreteEnvironment context) (referencePool Hash.scriptHash references)
      first pub witness)
    (authenticated : trace.Authenticated (concreteEnvironment context) references first pub witness)
    (openings tags : Finset (Fin 113)) :
    trace.PriorOutcome (concreteEnvironment context) references first pub witness openings tags := by
  classical
  obtain ⟨openingIndices, tagIndices, remaining, indexed, accepted, origins, tagOrigins, _⟩ := authenticated
  refine ⟨openingIndices, tagIndices, remaining, indexed, accepted, origins, tagOrigins, ?_⟩
  rcases disclosed_or_undisclosed openings tags openingIndices tagIndices with disclosed | undisclosed
  · refine Or.inr ⟨disclosed, ?_, ?_⟩
    · exact prior_digest Hash.scriptHash Hash.hash256 context references openings tags
        accepted valid.2.2.2.1 origins disclosed
    · exact Curve.priorDigestSet_card (gateLimit first) (gateLimit_le supported) _ _ _ openings tags
  · exact Or.inl undisclosed

/-- Accepted raw bytes either expose a concrete P2WSH SHA256 collision, or give
one full execution transcript whose indexed commitment authentication succeeds
and whose actual digest tuple lies in the counted set, or expose an opening
HASH160/tag RIPEMD160 collision. The supplied UTXO snapshot is not authenticated
by this theorem. No cryptographic collision-resistance assumption is needed. -/
theorem concrete_spend_counted (references : Fin 113 → ReferenceOpening) {first : Nat}
    (supported : first ∈ [55, 56, 57, 58]) (pub : Bytes) (pubSize : pub.length ≤ 75)
    (raw : Bytes) (index : Nat) (coins : UtxoSet)
    (accepted : verifyConcrete (referencePool Hash.scriptHash references) first pub raw index coins = true) :
    ∃ prepared : Prepared raw index coins,
      prepare raw index coins = some prepared ∧
      prepared.output.script = p2wsh Hash.sha256
        (fullBytes (referencePool Hash.scriptHash references) first pub) ∧
      ((∃ (actual : Bytes) (stack : Stack), prepared.wire = stack.reverse ++ [actual] ∧
          actual.length ≤ 10000 ∧ prepared.input.scriptSig = [] ∧
          HashCollision Hash.sha256 (fullBytes (referencePool Hash.scriptHash references) first pub) actual) ∨
        ∃ witness : Stack, prepared.wire = witness.reverse ++
            [fullBytes (referencePool Hash.scriptHash references) first pub] ∧
          prepared.input.scriptSig = [] ∧ prepared.wire.length = 45 ∧
          (∀ item ∈ witness, item.length ≤ 520) ∧
          ∃ trace : WitnessTrace,
            trace.Valid (concreteEnvironment prepared.context) (referencePool Hash.scriptHash references)
              first pub witness ∧
            ((trace.Authenticated (concreteEnvironment prepared.context) references first pub witness ∧
                ∀ priorOpenings priorTags,
                  trace.PriorOutcome (concreteEnvironment prepared.context) references first pub witness
                    priorOpenings priorTags) ∨
              OpeningCollision Hash.scriptHash references trace.frames ∨ TagCollision references witness)) := by
  obtain ⟨prepared, found, locking, cases⟩ := concrete_spend_sound
    (referencePool Hash.scriptHash references) supported pub pubSize raw index coins accepted
  refine ⟨prepared, found, locking, ?_⟩
  rcases cases with collision | sound
  · exact Or.inl collision
  · obtain ⟨witness, wire, empty, length, items, sound⟩ := sound
    obtain ⟨trace, valid⟩ := sound.trace
    refine Or.inr ⟨witness, wire, empty, length, items, trace, valid, ?_⟩
    rcases trace.authenticate_or_collision prepared.context references supported pub witness valid with
      authenticated | collision
    · exact Or.inl ⟨authenticated, trace.prior_outcome prepared.context references supported
        pub witness valid authenticated⟩
    · exact Or.inr collision

end PQSBImprove.Transaction
