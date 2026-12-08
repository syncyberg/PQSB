/- The public fixed-schedule request-tree sampler fixes the selected opening
and tag occurrences before any adversarial prequery execution. Its actual
full output and eleven replies depend only on the honest root responses.
Consequently the alpha/RIPEMD honest view may determine the prior disclosure
sets without fixing the remaining physical SHA table.

This is a structural and distributional bridge for the offered simulator.
It does not identify real signing with that simulator, or infer that a new
message has a different canonical BIP143 block from the released message. -/
import PQSBImprove.Security.FullSourceSimulation
import PQSBImprove.Security.HonestOracleLocality
import PQSBImprove.Security.CurveForgerBound
import PQSBImprove.Security.PrefixCounting

namespace PQSBImprove.Security.OfferedDisclosure
open OracleComp OracleSpec Introspection.Script Introspection.Malleable
open TypedHashChain ConstructionRequests Generator SigningWordFibers

attribute [local irreducible] SigningSupport.choices PQSB.TagAccepts PQSB.tagArrangementCount

abbrev FullTree (bound : Nat) := SimTree (ByteOracleDomains.FullInput bound) Item Entry Value 11
  (GeneralPayload.Payload × WordBlock)

/-- The original public coins include a supported ordered assignment and a
reply-indexed family. Neither depends on the oracle or secret key. -/
theorem source_origin (level : SourceSimulation.Level) (publicKey : Fin 113 → Item)
    (tree : FixedScheduleSimulation.RequestTree)
    (present : tree ∈ support (SourceSimulation.simulator level publicKey)) :
    ∃ assignment : SigningFibers.Assignment, assignment ∈ SigningSupport.choices ∧
      ∃ family : DisclosedFibers.Roots → WordBlock,
        tree = GeneralPayload.mapTree (GeneralPayload.outputMap GeneralPayload.embed)
          (DisclosedFibers.requestTree assignment family) := by
  simp only [SourceSimulation.simulator, GeneralPayload.liftSimulator, support_map] at present
  obtain ⟨original, member, rfl⟩ := (Set.mem_image _ _ _).mp present
  obtain ⟨assignment, assigned, rest⟩ := mem_support_bind_peel
    (GuardedSigning.assignments SigningInhabited.choices_nonempty publicKey) _ member
  obtain ⟨family, _, returned⟩ := mem_support_bind_peel
    (DisclosedFibers.coins (SourceSimulation.lengths level) assignment) _ rest
  have supported : assignment ∈ SigningSupport.choices := by
    simp only [GuardedSigning.assignments, support_map] at assigned
    obtain ⟨selected, _, same⟩ := (Set.mem_image _ _ _).mp assigned
    exact same ▸ selected.property
  simp only [support_pure, Set.mem_singleton_iff] at returned
  exact ⟨assignment, supported, family, congrArg _ returned⟩

/-- The full-byte lift preserves the actual ordered assignment, signs,
first-plan tags, reply-indexed coins, and all eleven requests. -/
theorem offered_origin {bound : Nat} {Nonce : Type} (enough : 520 ≤ bound)
    (level : SourceSimulation.Level) (schedule : List Nonce) (publicKey : Fin 113 → Item)
    (nonce : Nonce) (tree : FullTree bound)
    (present : some (nonce, tree) ∈ support (FullSourceSimulation.offered enough level schedule publicKey)) :
    ∃ assignment : SigningFibers.Assignment, assignment ∈ SigningSupport.choices ∧
      ∃ family : DisclosedFibers.Roots → WordBlock,
        tree = FullSourceSimulation.liftTree enough
          (GeneralPayload.mapTree (GeneralPayload.outputMap GeneralPayload.embed)
            (DisclosedFibers.requestTree assignment family)) := by
  simp only [FullSourceSimulation.offered, support_map] at present
  obtain ⟨original, member, same⟩ := (Set.mem_image _ _ _).mp present
  cases original with
  | none => cases same
  | some pair =>
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at same
    rcases same with ⟨rfl, rfl⟩
    have selected := GeometricRequests.offered_tree_support _ _ schedule pair.1 pair.2 member
    obtain ⟨assignment, supported, family, equal⟩ := source_origin level publicKey pair.2 selected
    exact ⟨assignment, supported, family, congrArg (FullSourceSimulation.liftTree enough) equal⟩

/-- Full actual execution for the public origin coins. The word is selected
using the actual eight root replies; no global scalar vector is supplied to
the simulator. -/
theorem origin_run {bound : Nat} (enough : 520 ≤ bound)
    (secrets : ProbComp (Fin 113 → Item)) (level : SourceSimulation.Level)
    (checker : (Fin 113 → Item) → WordBlock → GeneralPayload.Payload → Bool)
    (oracle : ByteOracleDomains.FullInput bound → Item) (key : Key)
    (assignment : SigningFibers.Assignment) (family : DisclosedFibers.Roots → WordBlock) :
    let payload := honestPayload secrets (FullSourceSimulation.restrict enough oracle) key assignment
    (FullSourceSimulation.liftTree enough
      (GeneralPayload.mapTree (GeneralPayload.outputMap GeneralPayload.embed)
        (DisclosedFibers.requestTree assignment family))).run
      (FullSourceSimulation.construction enough secrets level checker).base oracle key Requests.empty =
        some ((GeneralPayload.embed payload, family (DisclosedFibers.roots payload.values)),
          (GeneralPayload.embed payload).full) := by
  dsimp only
  rw [FullSourceSimulation.base_eq, FullSourceSimulation.run_liftTree]
  rw [GeneralPayload.mapTree_run, DisclosedFibers.requestTree_run]
  rfl

/-- The complete prior transcript is honest at each named occurrence, with
exactly eight roots and three tags and the pinned first-plan count one. -/
theorem origin_prior (secrets : ProbComp (Fin 113 → Item)) (tables : Tables) (key : Key)
    (assignment : SigningFibers.Assignment) (supported : assignment ∈ SigningSupport.choices) :
    let payload := GeneralPayload.embed (honestPayload secrets (liftTable tables) key assignment)
    DerivableIndices.PriorRequests tables key.1 (CurveForgerBound.openingSet payload)
      (CurveForgerBound.tagSet payload) payload.full ∧
    (CurveForgerBound.openingSet payload).card = 8 ∧
    (CurveForgerBound.tagSet payload).card = 3 ∧
    Disjoint (CurveForgerBound.openingSet payload) (CurveForgerBound.tagSet payload) ∧
    PQSB.tagArrangementCount 113 (CurveForgerBound.openingSet payload)
      (CurveForgerBound.tagSet payload) = 1 := by
  dsimp only
  obtain ⟨_, _, _, _, arranged, count⟩ := supported_plan assignment supported
  refine ⟨⟨CurveForgerBound.honest_full secrets (liftTable tables) key assignment,
    CurveForgerBound.full_entries _⟩, ?_, ?_, ?_, count⟩
  · exact PQSB.card_gates_of_tagAccepts arranged
  · exact PQSB.card_tags_of_tagAccepts arranged
  · exact PQSB.disjoint_of_tagAccepts arranged

/-- Supported full-byte requests are invariant under honest root agreement.
The equality retains the whole reply record and the full challenge value. -/
theorem offered_run_eq {bound : Nat} {Nonce : Type} (enough : 520 ≤ bound)
    (secrets : ProbComp (Fin 113 → Item)) (level : SourceSimulation.Level)
    (checker : (Fin 113 → Item) → WordBlock → GeneralPayload.Payload → Bool)
    (left right : ByteOracleDomains.FullInput bound → Item) (key : Key)
    (same : HonestOracleLocality.SameRoots (FullSourceSimulation.restrict enough left)
      (FullSourceSimulation.restrict enough right) key)
    (schedule : List Nonce) (nonce : Nonce) (tree : FullTree bound)
    (present : some (nonce, tree) ∈ support (FullSourceSimulation.offered enough level schedule key.2)) :
    tree.run (FullSourceSimulation.construction enough secrets level checker).base left key Requests.empty =
      tree.run (FullSourceSimulation.construction enough secrets level checker).base right key Requests.empty := by
  apply HonestOracleLocality.request_run_eq
  · intro slot entry
    rw [FullSourceSimulation.base_eq, FullSourceSimulation.full_sign, FullSourceSimulation.full_sign]
    exact HonestOracleLocality.sign_eq secrets _ _ key same slot entry
  · exact FullSourceSimulation.offered_within enough level schedule key.2 nonce tree present

/-- Public offered coins may be sampled before arbitrary prequery coins.
The continuation can depend on both values, so complete observations and
outputs are preserved. The prequery sampler cannot inspect the offered draw. -/
theorem presample {bound : Nat} {Nonce Observation Result : Type} (enough : 520 ≤ bound)
    (level : SourceSimulation.Level) (schedule : List Nonce) (publicKey : Fin 113 → Item)
    (prequery : ProbComp Observation)
    (continuation : Observation → Option (Nonce × FullTree bound) → ProbComp Result) :
    (do let observed ← prequery
        let offered ← FullSourceSimulation.offered enough level schedule publicKey
        continuation observed offered) =ᵈ
    (do let offered ← FullSourceSimulation.offered enough level schedule publicKey
        let observed ← prequery
        continuation observed offered) :=
  EvalDistEq.bind_bind_swap _ _ _

/-- The actual offered run can be evaluated using only an honest-response
view. Its source family and selected occurrences are the public origin coins,
while every returned byte and the full challenge remain exactly preserved. -/
theorem offered_view_release {bound : Nat} {Nonce : Type} (enough : 520 ≤ bound)
    (secrets : ProbComp (Fin 113 → Item)) (level : SourceSimulation.Level)
    (checker : (Fin 113 → Item) → WordBlock → GeneralPayload.Payload → Bool)
    (actual : ByteOracleDomains.FullInput bound → Item) (view : UpstreamTable) (key : Key)
    (same : HonestOracleLocality.SameRoots (FullSourceSimulation.restrict enough actual) view key)
    (schedule : List Nonce) (nonce : Nonce) (tree : FullTree bound)
    (present : some (nonce, tree) ∈ support (FullSourceSimulation.offered enough level schedule key.2)) :
    ∃ assignment : SigningFibers.Assignment, assignment ∈ SigningSupport.choices ∧
      ∃ family : DisclosedFibers.Roots → WordBlock,
        let payload := honestPayload secrets view key assignment
        tree.run (FullSourceSimulation.construction enough secrets level checker).base actual key Requests.empty =
          some ((GeneralPayload.embed payload, family (DisclosedFibers.roots payload.values)),
            (GeneralPayload.embed payload).full) := by
  obtain ⟨assignment, supported, family, treeEq⟩ :=
    offered_origin enough level schedule key.2 nonce tree present
  refine ⟨assignment, supported, family, ?_⟩
  rw [treeEq, origin_run]
  rw [HonestOracleLocality.payload_eq secrets _ view key same assignment]

/-- For actual generated keys, only the 113 short root-SHA answers are
needed to evaluate the offered release in the alpha/RIPEMD view. The public
commitment pool and all returned bytes are the same concrete generated ones. -/
theorem generated_release {bound : Nat} {Nonce : Type} (enough : 520 ≤ bound)
    (secrets : ProbComp (Fin 113 → Item)) (level : SourceSimulation.Level)
    (checker : (Fin 113 → Item) → WordBlock → GeneralPayload.Payload → Bool)
    (alpha : ByteDoubleHash.Outside32 bound → Middle) (ripemd : Selection.Bytes → Terminal)
    (cells : Equiv.Perm KeyMaterial.Cell) (offsets : KeyMaterial.Cell → KeyMaterial.Offset)
    (actual : ByteOracleDomains.FullInput bound → Item)
    (first : ∀ index, actual (.inl (ByteOracleDomains.widen enough (HonestOracleLocality.roots cells offsets index))) =
      embedMiddle (GeneratedPool.tags (by omega : 60 ≤ bound) cells offsets alpha index))
    (schedule : List Nonce) (nonce : Nonce) (tree : FullTree bound)
    (present : some (nonce, tree) ∈ support (FullSourceSimulation.offered enough level schedule
      (HonestOracleLocality.key enough alpha ripemd cells offsets).2)) :
    ∃ assignment : SigningFibers.Assignment, assignment ∈ SigningSupport.choices ∧
      ∃ family : DisclosedFibers.Roots → WordBlock,
        let key := HonestOracleLocality.key enough alpha ripemd cells offsets
        let payload := honestPayload secrets (liftTable (HonestOracleLocality.view enough alpha ripemd)) key assignment
        tree.run (FullSourceSimulation.construction enough secrets level checker).base actual key Requests.empty =
          some ((GeneralPayload.embed payload, family (DisclosedFibers.roots payload.values)),
            (GeneralPayload.embed payload).full) := by
  apply offered_view_release enough secrets level checker actual
    (liftTable (HonestOracleLocality.view enough alpha ripemd)) _ _ schedule nonce tree present
  intro index
  change actual (.inl (ByteOracleDomains.widen enough (HonestOracleLocality.roots cells offsets index))) =
    embedMiddle ((HonestOracleLocality.view enough alpha ripemd).1 (HonestOracleLocality.roots cells offsets index))
  rw [HonestOracleLocality.view_root, first]

/-- Forward hashing the eight already-used roots adds no accepted tag
arrangements. This is a cardinality equality for the literal pinned sets. -/
theorem tag_count_union {n : Nat} (openings tags : Finset (Fin n)) :
    PQSB.tagArrangementCount n openings (openings ∪ tags) =
      PQSB.tagArrangementCount n openings tags := by
  unfold PQSB.tagArrangementCount
  congr 1
  ext pair
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact (PQSB.isTagArrangement_iff_union pair.1 pair.2).symm

/-- The general prior-disclosure union charge reduces exactly to the
one-arrangement charge when the actual eight-root first-plan facts hold. -/
theorem charge_one {n : Nat} (parameters : AdaptiveBlocks.Parameters n)
    (eight : parameters.openings.card = 8)
    (one : PQSB.tagArrangementCount n parameters.openings parameters.tags = 1) :
    AdaptiveBlocks.charge parameters = CurveForgerBound.alpha parameters.limits := by
  have subsets : parameters.openings.powersetCard 8 = {parameters.openings} := by
    rw [← eight, Finset.powersetCard_self]
  unfold AdaptiveBlocks.charge AdaptiveBlocks.rationalCharge CurveForgerBound.alpha CurveForgerBound.rationalAlpha
  rw [subsets, Finset.sum_singleton, tag_count_union, one]

/-- These counting parameters contain no flat-table or raw-prefix argument.
The public assignment is fixed before the remaining tables are averaged. -/
def parameters (level : SourceSimulation.Level) (setup : GuardedSigning.Setup)
    (assignment : SigningFibers.Assignment) : AdaptiveBlocks.Parameters 113 where
  limits := SourceSimulation.lengths level
  bounded := SourceSimulation.lengths_bounded level
  openingS := fun index => (KeyMaterial.generated setup.cells setup.noise index : ZMod Encoding.scalarOrder)
  openings := Finset.univ.image (openings assignment)
  tags := Finset.univ.image (tags assignment)

theorem parameters_charge (level : SourceSimulation.Level) (setup : GuardedSigning.Setup)
    (assignment : SigningFibers.Assignment) (supported : assignment ∈ SigningSupport.choices) :
    AdaptiveBlocks.charge (parameters level setup assignment) =
      CurveForgerBound.alpha (SourceSimulation.lengths level) := by
  obtain ⟨_, _, _, _, arranged, count⟩ := supported_plan assignment supported
  exact charge_one _ (PQSB.card_gates_of_tagAccepts arranged) count

/-- The actual history-selected non-ALL responses use the fixed offered
prior parameters. No independently sampled alternative table is introduced. -/
theorem queried_bound {Result Output : Type} (bound : Nat) (pool : Bytecode.CommitmentPool)
    (first : Nat) (pub : Selection.Bytes)
    (fits : Sighash.CanonicalFields.blockBound pool first pub ≤ bound)
    (enough : 32 ≤ bound) (alpha : ByteDoubleHash.Outside32 bound → TypedHashChain.Middle)
    (beta : TypedHashChain.Middle → TypedHashChain.Middle)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
    (client : OracleComp (ByteDoubleHash.splitSpec bound) Result)
    (level : SourceSimulation.Level) (setup : GuardedSigning.Setup)
    (assignment : SigningFibers.Assignment) (supported : assignment ∈ SigningSupport.choices)
    (tester : OracleComp (AdaptiveBlocks.spec Sighash.CanonicalFields.Fields) Output)
    (queries : Nat) (bounded : IsTotalQueryBound tester queries) :
    Pr{let answers ← $ᵗ (AdaptiveBlocks.Answers Sighash.CanonicalFields.Fields)}[
      ∃ entry ∈ tableQueryLog tester answers,
        PrefixCounting.Hit bound pool first pub fits enough alpha beta outside client
          (fun _ _ => parameters level setup assignment) entry.1 answers] ≤
      queries * CurveForgerBound.alpha (SourceSimulation.lengths level) :=
  PrefixCounting.queried_bound bound pool first pub fits enough alpha beta outside client
    (fun _ _ => parameters level setup assignment) tester queries bounded _
    (fun _ _ => le_of_eq (parameters_charge level setup assignment supported))

end PQSBImprove.Security.OfferedDisclosure
