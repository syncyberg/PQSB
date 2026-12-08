/- One programmed canonical block changes at most one shared SINGLE
component of a prefix-selected context. Consequently its entire non-ALL
message table belongs to two fixed alternatives: the original table, or
the table obtained by writing the same offered nine-word vector at every
canonical label. All noncanonical flat cells remain unchanged.

The raw selecting prefix is explicit and fixed. Applying the result to an
adaptive two-phase experiment requires its actual hybrid-prefix provenance
and independent offered words; conditioning an adaptive pre-return does not
by itself supply a fresh uniform canonical table. -/
import PQSBImprove.Security.OfferedCounting

namespace PQSBImprove.Security.SinglePatchAlternatives
open OracleComp OracleSpec Selection Segwit Sighash CanonicalFields ContextBinding
open TypedHashChain ByteDoubleHash CausalByteHistory FixedQueries Curve.DigestSampling
open scoped ENNReal

noncomputable local instance : DecidableEq Fields := Classical.decEq Fields

variable (bound : Nat) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
  (fits : blockBound pool first pub ≤ bound)
  (outside : CanonicalBlocks.Other bound pool first pub fits → Word)

/-- Each physical flat cell has one unique canonical coordinate or is
outside every canonical block. -/
theorem flat_decompose (answers : AdaptiveBlocks.Answers Fields) (input : Outside32 bound) :
    PrefixCounting.flat bound pool first pub fits outside answers input =
      CanonicalBlocks.responseEquiv.symm
        (Sum.elim (Function.uncurry answers) outside
          ((CanonicalBlocks.labels bound pool first pub fits).symm input)) := rfl

/-- At one fixed address, an arbitrary one-label write either leaves the
old value or has the same effect as the universal offered-vector write. -/
theorem flat_choice (answers : AdaptiveBlocks.Answers Fields) (released : Fields)
    (words : AllWords) (input : Outside32 bound) :
    PrefixCounting.flat bound pool first pub fits outside (Function.update answers released words) input =
        PrefixCounting.flat bound pool first pub fits outside answers input ∨
      PrefixCounting.flat bound pool first pub fits outside (Function.update answers released words) input =
        PrefixCounting.flat bound pool first pub fits outside (fun _ => words) input := by
  simp only [flat_decompose]
  cases selected : (CanonicalBlocks.labels bound pool first pub fits).symm input with
  | inr other => exact Or.inl rfl
  | inl coordinate =>
    by_cases same : coordinate.1 = released
    · right
      simp only [Sum.elim_inl, Function.uncurry, same, Function.update_self]
    · left
      simp only [Sum.elim_inl, Function.uncurry, Function.update_of_ne same]

theorem erase_choice (answers : AdaptiveBlocks.Answers Fields) (released target : Fields)
    (words : AllWords) (input : Outside32 bound) :
    AllModeSelector.erase (AlternativeSelector.targets pool first pub fits target)
        (PrefixCounting.flat bound pool first pub fits outside (Function.update answers released words)) input =
      AllModeSelector.erase (AlternativeSelector.targets pool first pub fits target)
        (PrefixCounting.flat bound pool first pub fits outside answers) input ∨
    AllModeSelector.erase (AlternativeSelector.targets pool first pub fits target)
        (PrefixCounting.flat bound pool first pub fits outside (Function.update answers released words)) input =
      AllModeSelector.erase (AlternativeSelector.targets pool first pub fits target)
        (PrefixCounting.flat bound pool first pub fits outside (fun _ => words)) input := by
  classical
  by_cases selected : ∃ gate, input = AlternativeSelector.targets pool first pub fits target gate
  · left
    simp only [AllModeSelector.erase, selected, ite_true]
  · simp only [AllModeSelector.erase, selected, ite_false]
    exact flat_choice bound pool first pub fits outside answers released words input

variable (enough : 32 ≤ bound) (beta : Middle → Middle) (before : QueryLog (splitSpec bound))

/-- A not-yet-recorded component reads at most one flat cell. The 32-byte
case applies fixed beta after the one prefix-owner-selected flat read. -/
theorem hash_choice (answers : AdaptiveBlocks.Answers Fields) (released target : Fields)
    (words : AllWords) (input : Bytes) :
    AllModeSelector.hash enough (AlternativeSelector.targets pool first pub fits target) beta
        (PrefixCounting.flat bound pool first pub fits outside (Function.update answers released words)) before input =
      AllModeSelector.hash enough (AlternativeSelector.targets pool first pub fits target) beta
        (PrefixCounting.flat bound pool first pub fits outside answers) before input ∨
    AllModeSelector.hash enough (AlternativeSelector.targets pool first pub fits target) beta
        (PrefixCounting.flat bound pool first pub fits outside (Function.update answers released words)) before input =
      AllModeSelector.hash enough (AlternativeSelector.targets pool first pub fits target) beta
        (PrefixCounting.flat bound pool first pub fits outside (fun _ => words)) before input := by
  classical
  unfold AllModeSelector.hash
  split
  · exact Or.inl rfl
  · split
    next bounded =>
      dsimp only
      split
      next length32 =>
        unfold InnerSelector.digest InnerSelector.reply
        cases owner : (PrefixCache.replay (LazyDoubleHash.empty _ _) before).owner
            (decode32 (ofBytes input bounded) length32) with
        | none => exact Or.inl rfl
        | some outer =>
          rcases erase_choice bound pool first pub fits outside answers released target words outer with same | same
          · exact Or.inl (congrArg beta same)
          · exact Or.inr (congrArg beta same)
      next not32 =>
        exact erase_choice bound pool first pub fits outside answers released target words ⟨ofBytes input bounded, not32⟩
    next unbounded => exact Or.inl rfl

/-- All three ALL components of the prefix-selected context are already
known. Only its single optional SINGLE input may choose a different branch,
so the same branch applies simultaneously to every gate and hash type. -/
theorem components_choice (answers : AdaptiveBlocks.Answers Fields) (released target : Fields)
    (words : AllWords) (context : Context)
    (covered : ObservedContexts.CoversAll (ObservedCompletion.history enough (unlabel enough before)) context) :
    ComponentDependencies.Agree
      (AllModeSelector.hash enough (AlternativeSelector.targets pool first pub fits target) beta
        (PrefixCounting.flat bound pool first pub fits outside (Function.update answers released words)) before)
      (AllModeSelector.hash enough (AlternativeSelector.targets pool first pub fits target) beta
        (PrefixCounting.flat bound pool first pub fits outside answers) before) context ∨
    ComponentDependencies.Agree
      (AllModeSelector.hash enough (AlternativeSelector.targets pool first pub fits target) beta
        (PrefixCounting.flat bound pool first pub fits outside (Function.update answers released words)) before)
      (AllModeSelector.hash enough (AlternativeSelector.targets pool first pub fits target) beta
        (PrefixCounting.flat bound pool first pub fits outside (fun _ => words)) before) context := by
  classical
  have allSame (other : AdaptiveBlocks.Answers Fields) (input : Bytes)
      (member : input ∈ ComponentDependencies.allInputs context.tx) :
      AllModeSelector.hash enough (AlternativeSelector.targets pool first pub fits target) beta
        (PrefixCounting.flat bound pool first pub fits outside (Function.update answers released words)) before input =
      AllModeSelector.hash enough (AlternativeSelector.targets pool first pub fits target) beta
        (PrefixCounting.flat bound pool first pub fits outside other) before input := by
    simp only [AllModeSelector.hash, covered input member, ite_true]
  cases selected : ComponentDependencies.singleInput context with
  | none =>
    left
    intro input member
    simp only [ComponentDependencies.inputs, selected, Option.toList_none, List.append_nil] at member
    exact allSame answers input member
  | some input =>
    have choices := hash_choice bound pool first pub fits outside enough beta before answers released target words input
    rcases choices with same | same
    · left
      intro query member
      simp only [ComponentDependencies.inputs, selected, Option.toList_some, List.mem_append, List.mem_singleton] at member
      rcases member with all | rfl
      · exact allSame answers query all
      · exact same
    · right
      intro query member
      simp only [ComponentDependencies.inputs, selected, Option.toList_some, List.mem_append, List.mem_singleton] at member
      rcases member with all | rfl
      · exact allSame (fun _ => words) query all
      · exact same

/-- Non-ALL final preimages avoid every canonical label. Their flat replies
are unchanged by any canonical programming, even if their bytes depend on
the selected SINGLE component. -/
theorem flatWord_same (left right : AdaptiveBlocks.Answers Fields) (input : Bytes)
    (free : ∀ fields gate, input ≠ block pool first pub fields gate) :
    FlatAgreement.flatWord (PrefixCounting.flat bound pool first pub fits outside left) input =
      FlatAgreement.flatWord (PrefixCounting.flat bound pool first pub fits outside right) input := by
  classical
  unfold FlatAgreement.flatWord
  split
  next valid =>
    apply congrArg DoubleHashCandidates.word
    rw [flat_decompose, flat_decompose]
    cases selected : (CanonicalBlocks.labels bound pool first pub fits).symm
        (⟨ofBytes input valid.1, valid.2⟩ : Outside32 bound) with
    | inr other => rfl
    | inl coordinate =>
      have reconstructed := (CanonicalBlocks.labels bound pool first pub fits).apply_symm_apply
        (⟨ofBytes input valid.1, valid.2⟩ : Outside32 bound)
      rw [selected] at reconstructed
      exact False.elim (free coordinate.1 coordinate.2
        (congrArg (fun value : Outside32 bound => bytes value.val) reconstructed).symm)
  next invalid => rfl

/-- One single-block program has exactly one of two complete alternative
message tables. The representative is chosen by the fixed actual prefix;
no new context choice is made after inspecting the challenge. -/
theorem alternatives_choice (answers : AdaptiveBlocks.Answers Fields) (released target : Fields)
    (words : AllWords) :
    AlternativeSelector.alternatives enough pool first pub fits beta
        (PrefixCounting.flat bound pool first pub fits outside (Function.update answers released words)) before target =
      AlternativeSelector.alternatives enough pool first pub fits beta
        (PrefixCounting.flat bound pool first pub fits outside answers) before target ∨
    AlternativeSelector.alternatives enough pool first pub fits beta
        (PrefixCounting.flat bound pool first pub fits outside (Function.update answers released words)) before target =
      AlternativeSelector.alternatives enough pool first pub fits beta
        (PrefixCounting.flat bound pool first pub fits outside (fun _ => words)) before target := by
  classical
  let history := ObservedCompletion.history enough (unlabel enough before)
  have extend (other : AdaptiveBlocks.Answers Fields)
      (same : ∀ realized : ObservedContexts.Realized history (fun _ => True) target,
        ComponentDependencies.Agree
          (AllModeSelector.hash enough (AlternativeSelector.targets pool first pub fits target) beta
            (PrefixCounting.flat bound pool first pub fits outside (Function.update answers released words)) before)
          (AllModeSelector.hash enough (AlternativeSelector.targets pool first pub fits target) beta
            (PrefixCounting.flat bound pool first pub fits outside other) before)
          (ObservedContexts.representative history (fun _ => True) target realized)) :
      AlternativeSelector.alternatives enough pool first pub fits beta
          (PrefixCounting.flat bound pool first pub fits outside (Function.update answers released words)) before target =
        AlternativeSelector.alternatives enough pool first pub fits beta
          (PrefixCounting.flat bound pool first pub fits outside other) before target := by
    funext request
    unfold AlternativeSelector.alternatives
    have messageEq : AlternativeSelector.message enough pool first pub fits beta
        (PrefixCounting.flat bound pool first pub fits outside (Function.update answers released words)) before target
        (actualGateContext pool first pub request.val.1) request.val.2 =
      AlternativeSelector.message enough pool first pub fits beta
        (PrefixCounting.flat bound pool first pub fits outside other) before target
        (actualGateContext pool first pub request.val.1) request.val.2 :=
      ObservedCanonical.query_locality history _ _ (fun _ => True) target same _ _
    rw [messageEq]
    exact flatWord_same bound pool first pub fits outside _ _ _
      (fun fields gate => AlternativeSelector.message_not_canonical enough pool first pub fits beta
        (PrefixCounting.flat bound pool first pub fits outside other) before target fields
        (actualGateContext pool first pub request.val.1) request.val.2 request.property gate)
  by_cases realized : ObservedContexts.Realized history (fun _ => True) target
  · let context := ObservedContexts.representative history (fun _ => True) target realized
    have covered := (ObservedContexts.representative_spec history (fun _ => True) target realized).2.2.1
    rcases components_choice bound pool first pub fits outside enough beta before answers released target words context covered with same | same
    · exact Or.inl (extend answers (fun _ => same))
    · exact Or.inr (extend (fun _ => words) (fun _ => same))
  · exact Or.inl (extend answers (fun witness => (realized witness).elim))

/-- The original alternative variant is invariant under resampling its
own ALL block, while retaining the same fixed raw selecting prefix. -/
theorem original_update (answers : AdaptiveBlocks.Answers Fields) (target : Fields) (words : AllWords) :
    AlternativeSelector.alternatives enough pool first pub fits beta
        (PrefixCounting.flat bound pool first pub fits outside (Function.update answers target words)) before target =
      AlternativeSelector.alternatives enough pool first pub fits beta
        (PrefixCounting.flat bound pool first pub fits outside answers) before target := by
  apply AlternativeSelector.alternatives_congr
  intro input free
  exact PrefixCounting.flat_update_outside bound pool first pub fits outside answers target words input free

attribute [local irreducible] AdaptiveBlocks.event AdaptiveBlocks.charge
  Curve.curveData PQSB.pairsD Curve.TaggedDigestSet PQSB.RelaxedAccepts

/-- A union of precisely two complete alternative tables. The universal
variant has no canonical-table argument: every block is the fixed offered
word vector and every noncanonical byte cell is the original outside cell. -/
noncomputable def TwoHit {n : Nat} (parameters : AdaptiveBlocks.Parameters n)
    (target : Fields) (offered : AllWords) (answers : AdaptiveBlocks.Answers Fields) : Prop :=
  reduceVector (answers target) ∈ AdaptiveBlocks.event parameters
    (AlternativeSelector.alternatives enough pool first pub fits beta
      (PrefixCounting.flat bound pool first pub fits outside answers) before target) ∨
  reduceVector (answers target) ∈ AdaptiveBlocks.event parameters
    (AlternativeSelector.alternatives enough pool first pub fits beta
      (PrefixCounting.flat bound pool first pub fits outside (fun _ => offered)) before target)

/-- Arbitrarily chosen released labels are covered pointwise; only the
released word vector and selecting prefix must already be fixed. -/
theorem patched_hit_two {n : Nat} (parameters : AdaptiveBlocks.Parameters n)
    (target released : Fields) (different : target ≠ released)
    (offered : AllWords) (answers : AdaptiveBlocks.Answers Fields)
    (hit : reduceVector ((Function.update answers released offered) target) ∈ AdaptiveBlocks.event parameters
      (AlternativeSelector.alternatives enough pool first pub fits beta
        (PrefixCounting.flat bound pool first pub fits outside (Function.update answers released offered)) before target)) :
    TwoHit bound pool first pub fits outside enough beta before parameters target offered answers := by
  rw [Function.update_of_ne different] at hit
  rcases alternatives_choice bound pool first pub fits outside enough beta before answers released target offered with same | same
  · exact Or.inl (same ▸ hit)
  · exact Or.inr (same ▸ hit)

/-- One uniform target block pays two proved curve charges. No uniformity
is asserted after conditioning an adaptively selected pre-return. -/
theorem twoHit_resample {n : Nat} (parameters : AdaptiveBlocks.Parameters n)
    (target : Fields) (offered : AllWords) (answers : AdaptiveBlocks.Answers Fields) :
    Pr{let words ← $ᵗ AllWords}[
      TwoHit bound pool first pub fits outside enough beta before parameters target offered
        (Function.update answers target words)] ≤ 2 * AdaptiveBlocks.charge parameters := by
  simp only [TwoHit, Function.update_self, original_update]
  refine (prEvent_or_le _ _ _).trans ?_
  calc
    _ ≤ AdaptiveBlocks.charge parameters + AdaptiveBlocks.charge parameters :=
      add_le_add (AdaptiveBlocks.uniform_event_le parameters _) (AdaptiveBlocks.uniform_event_le parameters _)
    _ = _ := (two_mul _).symm

/-- The release label may be any function of the entire canonical table.
A fixed-prefix target test still has the two-variant bound, provided the
programmed target itself is excluded and the offered word is fixed. -/
theorem adaptive_patch_resample {n : Nat} (parameters : AdaptiveBlocks.Parameters n)
    (target : Fields) (offered : AllWords) (answers : AdaptiveBlocks.Answers Fields)
    (release : AdaptiveBlocks.Answers Fields → Fields) :
    Pr{let words ← $ᵗ AllWords}[
      let current := Function.update answers target words
      let patched := Function.update current (release current) offered
      target ≠ release current ∧ reduceVector (patched target) ∈ AdaptiveBlocks.event parameters
        (AlternativeSelector.alternatives enough pool first pub fits beta
          (PrefixCounting.flat bound pool first pub fits outside patched) before target)] ≤
      2 * AdaptiveBlocks.charge parameters := by
  refine (prEvent_mono _ _ _ ?_).trans
    (twoHit_resample bound pool first pub fits outside enough beta before parameters target offered answers)
  intro words hit
  exact patched_hit_two bound pool first pub fits outside enough beta before parameters target _ hit.1
    offered _ hit.2

/-- A concrete raw-prefix callback can be used once its actual own-target
invariance has been proved. This premise is structural provenance, not a
probability bound or a replacement for the curve-counting theorem. -/
theorem prefix_patch_resample {n : Nat} (parameters : AdaptiveBlocks.Parameters n)
    (target : Fields) (offered : AllWords) (answers : AdaptiveBlocks.Answers Fields)
    (release : AdaptiveBlocks.Answers Fields → Fields)
    (prefixOf : AdaptiveBlocks.Answers Fields → QueryLog (splitSpec bound))
    (stable : ∀ words, prefixOf (Function.update answers target words) = prefixOf answers) :
    Pr{let words ← $ᵗ AllWords}[
      let current := Function.update answers target words
      let patched := Function.update current (release current) offered
      target ≠ release current ∧ reduceVector (patched target) ∈ AdaptiveBlocks.event parameters
        (AlternativeSelector.alternatives enough pool first pub fits beta
          (PrefixCounting.flat bound pool first pub fits outside patched) (prefixOf current) target)] ≤
      2 * AdaptiveBlocks.charge parameters := by
  simp only [stable]
  exact adaptive_patch_resample bound pool first pub fits outside enough beta (prefixOf answers)
    parameters target offered answers release

end PQSBImprove.Security.SinglePatchAlternatives
