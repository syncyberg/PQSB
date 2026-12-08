/- Counting old targets in an actual unpatched raw prephase followed by an
arbitrary later raw transcript and one adaptively chosen programmed block.
The selecting prefix is the actual hybrid prefix. Its invariance is proved
from the raw execution, and the two-alternative SINGLE lemma supplies the
curve count. Only original prephase queries are charged in this branch.

Offered words and disclosure parameters remain fixed independent data.
Fresh targets are covered separately by AdaptiveProgramming; no conditioning
on an adaptive pre-return or independent alternative table is used. -/
import PQSBImprove.Security.HybridRawPrefix
import PQSBImprove.Security.SinglePatchAlternatives
import PQSBImprove.Security.ProbedBlocks

set_option maxRecDepth 4096

namespace PQSBImprove.Security.AdaptiveOfferedCounting
open OracleComp OracleSpec Selection Segwit Sighash.CanonicalFields TypedHashChain ByteDoubleHash
open FixedQueries Curve.DigestSampling LazyDoubleHash PrivateBlockPrefix
open scoped ENNReal

noncomputable local instance : DecidableEq Fields := Classical.decEq Fields

variable {Result : Type} (bound : Nat) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound) (enough : 32 ≤ bound)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Word)
    (pre : OracleComp (splitSpec bound) Result)

noncomputable def preLog (answers : AdaptiveBlocks.Answers Fields) : QueryLog (splitSpec bound) :=
  (PrefixCounting.observation alpha beta (PrefixCounting.flat bound pool first pub fits outside answers)
    pre (empty _ _)).1.2

noncomputable def old (target : Fields) (answers : AdaptiveBlocks.Answers Fields) : Bool :=
  HybridRawPrefix.seen (nineMask (AlternativeSelector.targets pool first pub fits target))
    (preLog bound pool first pub fits alpha beta outside pre answers)

/-- The suffix is retained as supplied by the later execution. It can depend
on the full pre-return, programmed label, postqueries and their answers. -/
noncomputable def prefixOf (after : AdaptiveBlocks.Answers Fields → QueryLog (splitSpec bound))
    (target : Fields) (answers : AdaptiveBlocks.Answers Fields) : QueryLog (splitSpec bound) :=
  PrefixCounting.before (nineMask (AlternativeSelector.targets pool first pub fits target))
    (preLog bound pool first pub fits alpha beta outside pre answers ++ after answers)

theorem old_update (target : Fields) (answers : AdaptiveBlocks.Answers Fields) (words : AllWords) :
    old bound pool first pub fits alpha beta outside pre target (Function.update answers target words) =
      old bound pool first pub fits alpha beta outside pre target answers :=
  HybridRawPrefix.canonical_seen_update bound pool first pub fits alpha beta outside pre target answers words

theorem prefix_update (after : AdaptiveBlocks.Answers Fields → QueryLog (splitSpec bound))
    (target : Fields) (answers : AdaptiveBlocks.Answers Fields) (words : AllWords)
    (seen : old bound pool first pub fits alpha beta outside pre target answers = true) :
    prefixOf bound pool first pub fits alpha beta outside pre after target (Function.update answers target words) =
      prefixOf bound pool first pub fits alpha beta outside pre after target answers :=
  HybridRawPrefix.canonical_old_prefix bound pool first pub fits alpha beta outside pre target answers words
    (after (Function.update answers target words)) (after answers) seen

noncomputable def OldHit {n : Nat} (parameters : AdaptiveBlocks.Parameters n)
    (after : AdaptiveBlocks.Answers Fields → QueryLog (splitSpec bound))
    (release : AdaptiveBlocks.Answers Fields → Fields) (offered : AllWords)
    (target : Fields) (answers : AdaptiveBlocks.Answers Fields) : Prop :=
  old bound pool first pub fits alpha beta outside pre target answers = true ∧
  target ≠ release answers ∧
  reduceVector ((Function.update answers (release answers) offered) target) ∈ AdaptiveBlocks.event parameters
    (AlternativeSelector.alternatives enough pool first pub fits beta
      (PrefixCounting.flat bound pool first pub fits outside (Function.update answers (release answers) offered))
      (prefixOf bound pool first pub fits alpha beta outside pre after target answers) target)

attribute [local irreducible] AdaptiveBlocks.event AdaptiveBlocks.charge
  Curve.curveData PQSB.pairsD Curve.TaggedDigestSet PQSB.RelaxedAccepts

/-- The old-target branch has a proved two-variant mass even when the release
label and complete suffix depend arbitrarily on the resampled target answer. -/
theorem old_resample {n : Nat} (parameters : AdaptiveBlocks.Parameters n)
    (after : AdaptiveBlocks.Answers Fields → QueryLog (splitSpec bound))
    (release : AdaptiveBlocks.Answers Fields → Fields) (offered : AllWords)
    (target : Fields) (answers : AdaptiveBlocks.Answers Fields) :
    Pr{let words ← $ᵗ AllWords}[
      OldHit bound pool first pub fits enough alpha beta outside pre parameters after release offered
        target (Function.update answers target words)] ≤ 2 * AdaptiveBlocks.charge parameters := by
  by_cases seen : old bound pool first pub fits alpha beta outside pre target answers = true
  · simp only [OldHit, old_update, seen, true_and]
    exact SinglePatchAlternatives.prefix_patch_resample bound pool first pub fits outside enough beta parameters
      target offered answers release (prefixOf bound pool first pub fits alpha beta outside pre after target)
      (fun words => prefix_update bound pool first pub fits alpha beta outside pre after target answers words seen)
  · calc
      _ ≤ Pr{let _ ← $ᵗ AllWords}[False] := prEvent_mono _ _ _ (fun words hit =>
        seen ((old_update bound pool first pub fits alpha beta outside pre target answers words).symm.trans hit.1))
      _ = 0 := prEvent_false _
      _ ≤ _ := zero_le

/-- Membership in the old-target predicate supplies a real raw canonical
receipt, hence a probe in the same translated prephase. -/
theorem old_queried (target : Fields) (answers : AdaptiveBlocks.Answers Fields)
    (seen : old bound pool first pub fits alpha beta outside pre target answers = true) :
    (⟨target, answers target⟩ : Sigma (AdaptiveBlocks.spec Fields)) ∈
      tableQueryLog (ProbedBlocks.translate bound pool first pub fits alpha beta outside pre (empty _ _)) answers := by
  obtain ⟨⟨query, response⟩, present, selected⟩ := List.any_eq_true.mp seen
  cases query with
  | inr inner => simp [protectedQuery] at selected
  | inl input =>
    have selectedGate : ∃ gate, input = AlternativeSelector.targets pool first pub fits target gate := by
      simpa only [protectedQuery, Sum.elim_inl, nineMask, decide_eq_true_eq] using selected
    obtain ⟨gate, rfl⟩ := selectedGate
    exact ProbedBlocks.canonical_queried bound pool first pub fits alpha beta outside answers pre
      (empty _ _) target gate response present

/-- Query accounting is solely the original raw prephase. No rejected scan
reexecution, later transcript size or count of possible releases is charged. -/
theorem old_bound {n : Nat} (parameters : AdaptiveBlocks.Parameters n)
    (after : AdaptiveBlocks.Answers Fields → QueryLog (splitSpec bound))
    (release : AdaptiveBlocks.Answers Fields → Fields) (offered : AllWords)
    (queries : Nat) (bounded : IsTotalQueryBound pre queries) :
    Pr{let answers ← $ᵗ (AdaptiveBlocks.Answers Fields)}[
      ∃ target, OldHit bound pool first pub fits enough alpha beta outside pre parameters after release offered target answers] ≤
      queries * (2 * AdaptiveBlocks.charge parameters) := by
  let tester := ProbedBlocks.translate bound pool first pub fits alpha beta outside pre (empty _ _)
  refine (prEvent_mono _ _ _ ?_).trans
    (prEvent_tableQueryLog_bad_le tester queries
      (ProbedBlocks.query_bound bound pool first pub fits alpha beta outside pre _ queries bounded)
      (OldHit bound pool first pub fits enough alpha beta outside pre parameters after release offered)
      (2 * AdaptiveBlocks.charge parameters)
      (old_resample bound pool first pub fits enough alpha beta outside pre parameters after release offered))
  rintro answers ⟨target, hit⟩
  exact ⟨⟨target, answers target⟩, old_queried bound pool first pub fits alpha beta outside pre target answers hit.1, hit⟩

/-- Concrete generated-construction charge for a fixed independently offered
assignment and word vector. Adaptive release labels remain unrestricted. -/
theorem old_offered_bound (level : SourceSimulation.Level) (setup : GuardedSigning.Setup)
    (assignment : Generator.SigningFibers.Assignment) (supported : assignment ∈ Generator.SigningSupport.choices)
    (after : AdaptiveBlocks.Answers Fields → QueryLog (splitSpec bound))
    (release : AdaptiveBlocks.Answers Fields → Fields) (offered : AllWords)
    (queries : Nat) (bounded : IsTotalQueryBound pre queries) :
    Pr{let answers ← $ᵗ (AdaptiveBlocks.Answers Fields)}[
      ∃ target, OldHit bound pool first pub fits enough alpha beta outside pre
        (OfferedDisclosure.parameters level setup assignment) after release offered target answers] ≤
      queries * (2 * CurveForgerBound.alpha (SourceSimulation.lengths level)) := by
  simpa only [OfferedDisclosure.parameters_charge level setup assignment supported] using
    old_bound bound pool first pub fits enough alpha beta outside pre
      (OfferedDisclosure.parameters level setup assignment) after release offered queries bounded

end PQSBImprove.Security.AdaptiveOfferedCounting
