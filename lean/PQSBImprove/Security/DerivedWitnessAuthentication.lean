/- Authenticate a derivable accepted witness from literal honest requests.
Distinct public commitments identify the selected occurrences. This route
needs no global SHA or RIPEMD injectivity and introduces no separate
opening/tag collision assumption: a nonderivable payload is the base-game
branch, while a derivable payload has exact reference bytes. -/
import PQSBImprove.Security.WitnessPayloadDecoder
import PQSBImprove.Security.WitnessLocality

namespace PQSBImprove.Security.DerivedWitnessAuthentication
open OracleComp OracleSpec Selection Segwit Transaction OracleSoundness
open TypedHashChain Introspection.Malleable OracleDisclosure

variable (algorithms : Algorithms) (references : Fin 113 → ReferenceOpening)
    (unique : Function.Injective (referencePool algorithms.scriptHash references))
    (context : Sighash.Context) (first : Nat) (pub : Bytes) (witness : Stack)
    (bounded : WitnessPayloadDecoder.Bounded witness) (trace : WitnessTrace)
    (valid : trace.Valid (algorithms.environment context)
      (referencePool algorithms.scriptHash references) first pub witness)

include unique bounded valid

/-- The public decoder preserves the exact ordered selection execution. -/
theorem decoded_positions :
    let payload := WitnessPayloadDecoder.decode algorithms (referencePool algorithms.scriptHash references) witness
    ∃ remaining, PQSB.tagPoolRunDepth (List.finRange 113) trace.depths =
      some (payload.openingIndices, payload.tagIndices, remaining) := by
  obtain ⟨_, _, _, _, _, _, _, selected, _, openings, tags⟩ := valid
  obtain ⟨openingIndices, tagIndices, remaining, indexed, _, _, _, _, openingValues, tagValues, _⟩ :=
    indexed_tag_selection (referencePool algorithms.scriptHash references) selected
  have openingChecks (index : Fin 8) :
      algorithms.scriptHash true (bytes (WitnessPayloadDecoder.opening witness index)) =
        referencePool algorithms.scriptHash references (openingIndices index) := by
    obtain ⟨frame, _, atSlot, checked⟩ := openings index
    rw [WitnessPayloadDecoder.opening, WitnessPayloadDecoder.slot_bytes witness _ _ atSlot (bounded _ _ atSlot)]
    exact List.ofFn_inj.mp (checked.trans (openingValues index))
  have tagChecks (index : Fin 3) :
      algorithms.scriptHash false (bytes (WitnessPayloadDecoder.tag witness index)) =
        referencePool algorithms.scriptHash references (tagIndices index) := by
    obtain ⟨value, atSlot, checked⟩ := tags index
    rw [WitnessPayloadDecoder.tag, WitnessPayloadDecoder.slot_bytes witness _ _ atSlot (bounded _ _ atSlot)]
    exact List.ofFn_inj.mp (checked.trans (tagValues index))
  have openingEq : (WitnessPayloadDecoder.decode algorithms (referencePool algorithms.scriptHash references) witness).openingIndices = openingIndices := by
    funext index
    exact (congrArg (WitnessPayloadDecoder.locate (referencePool algorithms.scriptHash references))
      (openingChecks index)).trans (WitnessPayloadDecoder.locate_at _ unique _)
  have tagEq : (WitnessPayloadDecoder.decode algorithms (referencePool algorithms.scriptHash references) witness).tagIndices = tagIndices := by
    funext index
    exact (congrArg (WitnessPayloadDecoder.locate (referencePool algorithms.scriptHash references))
      (tagChecks index)).trans (WitnessPayloadDecoder.locate_at _ unique _)
  dsimp only
  rw [openingEq, tagEq]
  exact ⟨remaining, indexed⟩

variable {count : Nat}
    (transcript : Requests (HashChain.Sel 113 1) (HashChain.Val Item Item) count)
    (honest : DerivableIndices.HonestRequests (liftTable (tables algorithms)) (secrets references) transcript)

include honest

/-- Every derivable decoded opening and tag has its exact selected honest
bytes, even if unrelated oracle cells collide. -/
theorem derived_origins
    (derived : (WitnessPayloadDecoder.decode algorithms (referencePool algorithms.scriptHash references) witness).Derivable algorithms transcript) :
    let payload := WitnessPayloadDecoder.decode algorithms (referencePool algorithms.scriptHash references) witness
    OpeningReferencesAt references trace.frames payload.openingIndices ∧
      TagReferencesAt algorithms references witness payload.tagIndices := by
  let payload := WitnessPayloadDecoder.decode algorithms (referencePool algorithms.scriptHash references) witness
  have spec := WitnessPayloadDecoder.decoded_spec algorithms (referencePool algorithms.scriptHash references)
    unique context first pub witness bounded trace valid
  obtain ⟨corresponds, _, openingChecks, tagChecks⟩ := spec
  have uniqueCommit : Function.Injective (HashChain.commit (liftTable (tables algorithms)) (secrets references)) := by
    rw [OracleDisclosure.commit_eq]
    intro left right same
    apply unique
    exact List.ofFn_inj.mp (congrArg bytes same)
  have components := (forall_components payload (fun entry value =>
    HashChain.Derivable' (liftTable (tables algorithms)) transcript entry.2 value)).mp derived
  constructor
  · intro index
    have verified : HashChain.checkOpening (liftTable (tables algorithms))
        (HashChain.commit (liftTable (tables algorithms)) (secrets references))
        (payload.openingIndices index, 0) (.inl (payload.openingItems index)) = true := by
      rw [OracleDisclosure.commit_eq, checkOpening_root, decide_eq_true_eq]
      exact openingChecks index
    have origin := (DerivableIndices.verified_derivable_source honest uniqueCommit
      (payload.openingIndices index) 0 (.inl (payload.openingItems index)) verified (components.1 index)).2
    have items : payload.openingItems index = secrets references (payload.openingIndices index) := Sum.inl.inj origin
    obtain ⟨frame, present, bytesEq⟩ := corresponds.1 index
    refine ⟨frame, present, ?_⟩
    change frame.opening = bytes (secrets references (payload.openingIndices index))
    rw [← bytesEq, items]
  · intro index
    have verified : HashChain.checkOpening (liftTable (tables algorithms))
        (HashChain.commit (liftTable (tables algorithms)) (secrets references))
        (payload.tagIndices index, 1) (.inr (payload.tagItems index)) = true := by
      rw [OracleDisclosure.commit_eq, checkOpening_tag, decide_eq_true_eq]
      exact tagChecks index
    have origin := (DerivableIndices.verified_derivable_source honest uniqueCommit
      (payload.tagIndices index) 1 (.inr (payload.tagItems index)) verified (components.2 index)).2
    have items : payload.tagItems index = embedMiddle ((tables algorithms).1 (secrets references (payload.tagIndices index))) :=
      Sum.inr.inj origin
    have present := corresponds.2 index
    change witness[42 - index.val]? = some (bytes (payload.tagItems index)) at present
    rw [items, bytes_embedMiddle] at present
    exact present

/-- Derivability closes authentication on the actual trace, including all
33 ECV checks and the original positional commitment selection. -/
theorem authenticated (supported : first ∈ [55, 56, 57, 58])
    (derived : (WitnessPayloadDecoder.decode algorithms (referencePool algorithms.scriptHash references) witness).Derivable algorithms transcript) :
    Authenticated algorithms trace context references first pub witness := by
  classical
  let payload := WitnessPayloadDecoder.decode algorithms (referencePool algorithms.scriptHash references) witness
  obtain ⟨remaining, indexed⟩ := decoded_positions algorithms references unique context first pub witness bounded trace valid
  obtain ⟨openingOrigins, tagOrigins⟩ := derived_origins algorithms references unique context first pub witness bounded trace valid transcript honest derived
  have arranged := (WitnessPayloadDecoder.decoded_spec algorithms (referencePool algorithms.scriptHash references)
    unique context first pub witness bounded trace valid).2.1
  refine ⟨payload.openingIndices, payload.tagIndices, remaining, indexed, arranged, openingOrigins, tagOrigins, ?_, ?_⟩
  · simp only [countedDigests, Curve.TaggedDigestSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact indexed_tagged_predicate algorithms.scriptHash algorithms.hash256 context references
      payload.openingIndices payload.tagIndices arranged valid.2.2.2.1 openingOrigins
  · exact countedDigests_bound (algorithms.environment context) references supported _ _ _ _

/-- An actual accepted witness either gives a nonderivable base payload or
an authenticated counting input. No authentication-collision branch remains. -/
theorem alternative (supported : first ∈ [55, 56, 57, 58]) :
    (¬ (WitnessPayloadDecoder.decode algorithms (referencePool algorithms.scriptHash references) witness).Derivable algorithms transcript) ∨
      Authenticated algorithms trace context references first pub witness := by
  classical
  by_cases derived : (WitnessPayloadDecoder.decode algorithms (referencePool algorithms.scriptHash references) witness).Derivable algorithms transcript
  · exact Or.inr (authenticated algorithms references unique context first pub witness bounded trace valid transcript honest supported derived)
  · exact Or.inl derived

end PQSBImprove.Security.DerivedWitnessAuthentication
