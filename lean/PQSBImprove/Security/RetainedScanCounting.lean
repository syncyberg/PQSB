/- Finite curve counting using only the marked scan receipts. Every outer
request is retained; rejected canonical inner replies can be omitted. The
actual tester still replays the complete routing labels and charges only
its original pre/post queries. Prefix resampling is proved structurally,
without a collision or prediction assumption on virtual hidden replies.
This is a counting lemma; accepted-spend provenance is supplied separately. -/
import PQSBImprove.Security.RetainedScanPrefix
import PQSBImprove.Security.VirtualScanCounting

namespace PQSBImprove.Security.RetainedScanCounting
open OracleComp OracleSpec Selection Sighash.CanonicalFields TypedHashChain ByteDoubleHash
open Curve.DigestSampling FixedQueries LazyDoubleHash PrivateBlockPrefix VirtualScanPrefix
open scoped ENNReal

noncomputable local instance : DecidableEq Fields := Classical.decEq Fields

variable {Result After : Type} (bound : Nat) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound) (enough : 32 ≤ bound)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Word)
    (pre : OracleComp (splitSpec bound) Result)
    (labels : Observation bound Result → List (Bool × (Outside32 bound ⊕ Middle)))
    (released : Observation bound Result → Fields)
    (post : Observation bound Result → OracleComp (splitSpec bound) After) (offered : AllWords)

def scanLabels (marks : Observation bound Result → List (Bool × (Outside32 bound ⊕ Middle)))
    (prior : Observation bound Result) : List (Outside32 bound ⊕ Middle) := (marks prior).map Prod.snd

noncomputable def after (answers : AdaptiveBlocks.Answers Fields) : Observation bound After :=
  VirtualScanPrefix.after bound pool first pub fits alpha beta outside pre (scanLabels bound labels) released post offered answers

noncomputable def retained (answers : AdaptiveBlocks.Answers Fields) : Observation bound After :=
  let prior := before bound pool first pub fits alpha beta outside pre answers
  RetainedScanPrefix.observe alpha beta
    (PrefixCounting.flat bound pool first pub fits outside (patched bound pool first pub fits alpha beta outside pre released offered answers))
    (post prior) (labels prior) prior.2

noncomputable def prefixOf (target : Fields) (answers : AdaptiveBlocks.Answers Fields) : QueryLog (splitSpec bound) :=
  PrefixCounting.before (nineMask (AlternativeSelector.targets pool first pub fits target))
    ((before bound pool first pub fits alpha beta outside pre answers).1.2 ++
      (retained bound pool first pub fits alpha beta outside pre labels released post offered answers).1.2)

theorem retained_result (answers : AdaptiveBlocks.Answers Fields) :
    let chosen := retained bound pool first pub fits alpha beta outside pre labels released post offered answers
    let actual := after bound pool first pub fits alpha beta outside pre labels released post offered answers
    (chosen.1.1, chosen.2) = (actual.1.1, actual.2) :=
  RetainedScanPrefix.result_state _ _ _ _ _ _

private theorem before_append_free {Outer Middle : Type} (mask : Outer → Bool)
    (prior rest : QueryLog (spec Outer Middle))
    (free : ∀ entry ∈ prior, protectedQuery mask entry.1 = false) :
    PrefixCounting.before mask (prior ++ rest) = prior ++ PrefixCounting.before mask rest := by
  induction prior with
  | nil => rfl
  | cons head tail ih =>
    have first := free head List.mem_cons_self
    have later := ih (fun entry member => free entry (List.mem_cons_of_mem _ member))
    simpa only [PrefixCounting.before, List.cons_append, List.takeWhile_cons, first,
      Bool.not_false, Bool.true_eq, ite_true] using congrArg (List.cons head) later

theorem prefix_update (keeps : ∀ prior, RetainedScanPrefix.KeepsOuter (labels prior))
    (target : Fields) (answers : AdaptiveBlocks.Answers Fields) (words : AllWords)
    (fresh : Fresh bound pool first pub fits alpha beta outside pre target answers)
    (different : target ≠ released (before bound pool first pub fits alpha beta outside pre answers)) :
    prefixOf bound pool first pub fits alpha beta outside pre labels released post offered target
        (Function.update answers target words) =
      prefixOf bound pool first pub fits alpha beta outside pre labels released post offered target answers := by
  have same := before_update bound pool first pub fits alpha beta outside pre target answers words fresh
  have free := fresh_free bound pool first pub fits alpha beta outside pre target answers fresh
  simp only [prefixOf, retained, patched, same]
  rw [before_append_free _ _ _ free, before_append_free _ _ _ free]
  apply congrArg (List.append _)
  apply RetainedScanPrefix.prefix_same _ _ _ _ _ ?_ _ _ (keeps _) _
    (before_owners bound pool first pub fits alpha beta outside pre target answers fresh)
  intro input outsideTarget
  rw [Function.update_comm different]
  exact PrefixCounting.flat_update_outside bound pool first pub fits outside
    (Function.update answers (released (before bound pool first pub fits alpha beta outside pre answers)) offered)
    target words input ((nineMask_false _ input).mp outsideTarget)

noncomputable def alternatives (target : Fields) (answers : AdaptiveBlocks.Answers Fields) : AlternativeWords :=
  AlternativeSelector.alternatives enough pool first pub fits beta
    (PrefixCounting.flat bound pool first pub fits outside (patched bound pool first pub fits alpha beta outside pre released offered answers))
    (prefixOf bound pool first pub fits alpha beta outside pre labels released post offered target answers) target

noncomputable def Hit {n : Nat} (parameters : AdaptiveBlocks.Parameters n)
    (target : Fields) (answers : AdaptiveBlocks.Answers Fields) : Prop :=
  target ≠ released (before bound pool first pub fits alpha beta outside pre answers) ∧
  reduceVector ((patched bound pool first pub fits alpha beta outside pre released offered answers) target) ∈
    AdaptiveBlocks.event parameters
      (alternatives bound pool first pub fits enough alpha beta outside pre labels released post offered target answers)

theorem alternatives_update (keeps : ∀ prior, RetainedScanPrefix.KeepsOuter (labels prior)) (target : Fields) (answers : AdaptiveBlocks.Answers Fields) (words : AllWords)
    (fresh : Fresh bound pool first pub fits alpha beta outside pre target answers)
    (different : target ≠ released (before bound pool first pub fits alpha beta outside pre answers)) :
    alternatives bound pool first pub fits enough alpha beta outside pre labels released post offered target
        (Function.update answers target words) =
      alternatives bound pool first pub fits enough alpha beta outside pre labels released post offered target answers := by
  unfold alternatives
  rw [prefix_update bound pool first pub fits alpha beta outside pre labels released post offered keeps target answers words fresh different]
  simp only [patched, before_update bound pool first pub fits alpha beta outside pre target answers words fresh]
  rw [Function.update_comm different]
  exact SinglePatchAlternatives.original_update bound pool first pub fits outside enough beta _ _ target words

attribute [local irreducible] AdaptiveBlocks.event AdaptiveBlocks.charge
  Curve.curveData PQSB.pairsD Curve.TaggedDigestSet PQSB.RelaxedAccepts

/-- A target first appearing in the retained scan is still a fresh target
for this bound. Its whole retained prefix is proved invariant, not assumed. -/
theorem fresh_resample {n : Nat} (keeps : ∀ prior, RetainedScanPrefix.KeepsOuter (labels prior)) (parameters : AdaptiveBlocks.Parameters n)
    (target : Fields) (answers : AdaptiveBlocks.Answers Fields) :
    Pr{let words ← $ᵗ AllWords}[
      Fresh bound pool first pub fits alpha beta outside pre target (Function.update answers target words) ∧
      Hit bound pool first pub fits enough alpha beta outside pre labels released post offered parameters target
        (Function.update answers target words)] ≤ AdaptiveBlocks.charge parameters := by
  by_cases fresh : Fresh bound pool first pub fits alpha beta outside pre target answers
  · by_cases different : target ≠ released (before bound pool first pub fits alpha beta outside pre answers)
    · refine (prEvent_mono _ _ _ ?_).trans
        (AdaptiveBlocks.uniform_event_le parameters
          (alternatives bound pool first pub fits enough alpha beta outside pre labels released post offered target answers))
      intro words hit
      have tested := hit.2.2
      rw [alternatives_update bound pool first pub fits enough alpha beta outside pre labels released post offered keeps
        target answers words fresh different] at tested
      simpa only [patched, before_update bound pool first pub fits alpha beta outside pre target answers words fresh,
        Function.update_of_ne different, Function.update_self] using tested
    · have impossible (words : AllWords) :
          ¬ Hit bound pool first pub fits enough alpha beta outside pre labels released post offered parameters
            target (Function.update answers target words) := by
        intro hit
        apply different
        simpa only [before_update bound pool first pub fits alpha beta outside pre target answers words fresh] using hit.1
      calc
        _ ≤ Pr{let _ ← $ᵗ AllWords}[False] := prEvent_mono _ _ _ (fun words hit => impossible words hit.2)
        _ = 0 := prEvent_false _
        _ ≤ _ := zero_le
  · calc
      _ ≤ Pr{let _ ← $ᵗ AllWords}[False] := prEvent_mono _ _ _ (fun words hit =>
        fresh ((fresh_update bound pool first pub fits alpha beta outside pre target answers words).mp hit.1))
      _ = 0 := prEvent_false _
      _ ≤ _ := zero_le

noncomputable def ReturnedHit {n : Nat} (parameters : AdaptiveBlocks.Parameters n)
    (answers : AdaptiveBlocks.Answers Fields) : Prop :=
  ∃ target gate value,
    (⟨Sum.inl (CanonicalBlocks.input bound pool first pub fits (target, gate)), value⟩ : Sigma (splitSpec bound)) ∈
      (after bound pool first pub fits alpha beta outside pre labels released post offered answers).1.2 ∧
    Hit bound pool first pub fits enough alpha beta outside pre labels released post offered parameters target answers

theorem fresh_bound {n : Nat} (keeps : ∀ prior, RetainedScanPrefix.KeepsOuter (labels prior)) (parameters : AdaptiveBlocks.Parameters n)
    (preQueries postQueries : Nat) (preBound : IsTotalQueryBound pre preQueries)
    (postBound : ∀ prior, IsTotalQueryBound (post prior) postQueries) :
    Pr{let answers ← $ᵗ (AdaptiveBlocks.Answers Fields)}[
      ∃ target gate value,
        (⟨Sum.inl (CanonicalBlocks.input bound pool first pub fits (target, gate)), value⟩ : Sigma (splitSpec bound)) ∈
          (after bound pool first pub fits alpha beta outside pre labels released post offered answers).1.2 ∧
        Fresh bound pool first pub fits alpha beta outside pre target answers ∧
        Hit bound pool first pub fits enough alpha beta outside pre labels released post offered parameters target answers] ≤
      (preQueries + postQueries) * AdaptiveBlocks.charge parameters := by
  have estimate := prEvent_tableQueryLog_bad_le
    (VirtualScanCounting.tester bound pool first pub fits alpha beta outside pre (scanLabels bound labels) released post offered) (preQueries + postQueries)
    (VirtualScanCounting.tester_bound bound pool first pub fits alpha beta outside pre (scanLabels bound labels) released post offered preQueries postQueries preBound postBound)
    (fun target answers => Fresh bound pool first pub fits alpha beta outside pre target answers ∧
      Hit bound pool first pub fits enough alpha beta outside pre labels released post offered parameters target answers)
    (AdaptiveBlocks.charge parameters)
    (fresh_resample bound pool first pub fits enough alpha beta outside pre labels released post offered keeps parameters)
  simp only [Nat.cast_add] at estimate
  refine (prEvent_mono _ _ _ ?_).trans estimate
  rintro answers ⟨target, gate, value, present, fresh, hit⟩
  exact ⟨⟨target, answers target⟩, VirtualScanCounting.post_queried bound pool first pub fits alpha beta outside pre (scanLabels bound labels) released post offered
    answers target gate value present hit.1, fresh, hit⟩

/-- The old branch uses precisely the same retained suffix, but its strict
prefix lies in the actual prephase and therefore needs no scan answers. -/
theorem old_hit {n : Nat} (parameters : AdaptiveBlocks.Parameters n)
    (target : Fields) (answers : AdaptiveBlocks.Answers Fields)
    (notFresh : ¬ Fresh bound pool first pub fits alpha beta outside pre target answers)
    (hit : Hit bound pool first pub fits enough alpha beta outside pre labels released post offered parameters target answers) :
    AdaptiveOfferedCounting.OldHit bound pool first pub fits enough alpha beta outside pre parameters
      (fun table => (retained bound pool first pub fits alpha beta outside pre labels released post offered table).1.2)
      (fun table => released (before bound pool first pub fits alpha beta outside pre table))
      offered target answers := by
  have seen : AdaptiveOfferedCounting.old bound pool first pub fits alpha beta outside pre target answers = true := by
    apply Bool.eq_true_of_not_eq_false
    intro absent
    apply notFresh
    simpa only [Fresh, before_actual, AdaptiveOfferedCounting.old, AdaptiveOfferedCounting.preLog] using absent
  refine ⟨seen, hit.1, ?_⟩
  have tested := hit.2
  simpa only [alternatives, patched, prefixOf, before_actual,
    AdaptiveOfferedCounting.prefixOf, AdaptiveOfferedCounting.preLog] using tested

theorem old_bound {n : Nat} (parameters : AdaptiveBlocks.Parameters n)
    (preQueries : Nat) (preBound : IsTotalQueryBound pre preQueries) :
    Pr{let answers ← $ᵗ (AdaptiveBlocks.Answers Fields)}[
      ∃ target, ¬ Fresh bound pool first pub fits alpha beta outside pre target answers ∧
        Hit bound pool first pub fits enough alpha beta outside pre labels released post offered parameters target answers] ≤
      preQueries * (2 * AdaptiveBlocks.charge parameters) := by
  refine (prEvent_mono _ _ _ ?_).trans
    (AdaptiveOfferedCounting.old_bound bound pool first pub fits enough alpha beta outside pre parameters
      (fun table => (retained bound pool first pub fits alpha beta outside pre labels released post offered table).1.2)
      (fun table => released (before bound pool first pub fits alpha beta outside pre table))
      offered preQueries preBound)
  rintro answers ⟨target, absent, hit⟩
  exact ⟨target, old_hit bound pool first pub fits enough alpha beta outside pre labels released post offered
    parameters target answers absent hit⟩

/-- One joint actual-pre/post event, with no hidden-scan attempt charge.
The conservative fresh tester budget includes the prephase; tightening it
to a post-only budget would be a separate resource theorem. -/
theorem joint_bound {n : Nat} (keeps : ∀ prior, RetainedScanPrefix.KeepsOuter (labels prior)) (parameters : AdaptiveBlocks.Parameters n)
    (preQueries postQueries : Nat) (preBound : IsTotalQueryBound pre preQueries)
    (postBound : ∀ prior, IsTotalQueryBound (post prior) postQueries) :
    Pr{let answers ← $ᵗ (AdaptiveBlocks.Answers Fields)}[
      ReturnedHit bound pool first pub fits enough alpha beta outside pre labels released post offered parameters answers] ≤
      (3 * (preQueries : ℝ≥0∞) + postQueries) * AdaptiveBlocks.charge parameters := by
  let oldEvent := fun answers =>
    ∃ target, ¬ Fresh bound pool first pub fits alpha beta outside pre target answers ∧
      Hit bound pool first pub fits enough alpha beta outside pre labels released post offered parameters target answers
  let freshEvent := fun answers => ∃ target gate value,
    (⟨Sum.inl (CanonicalBlocks.input bound pool first pub fits (target, gate)), value⟩ : Sigma (splitSpec bound)) ∈
      (after bound pool first pub fits alpha beta outside pre labels released post offered answers).1.2 ∧
    Fresh bound pool first pub fits alpha beta outside pre target answers ∧
    Hit bound pool first pub fits enough alpha beta outside pre labels released post offered parameters target answers
  have split : Pr{let answers ← $ᵗ (AdaptiveBlocks.Answers Fields)}[
      ReturnedHit bound pool first pub fits enough alpha beta outside pre labels released post offered parameters answers] ≤
      Pr{let answers ← $ᵗ (AdaptiveBlocks.Answers Fields)}[oldEvent answers ∨ freshEvent answers] := by
    apply prEvent_mono
    rintro answers ⟨target, gate, value, present, hit⟩
    by_cases fresh : Fresh bound pool first pub fits alpha beta outside pre target answers
    · exact Or.inr ⟨target, gate, value, present, fresh, hit⟩
    · exact Or.inl ⟨target, fresh, hit⟩
  calc
    _ ≤ Pr{let answers ← $ᵗ (AdaptiveBlocks.Answers Fields)}[oldEvent answers] +
        Pr{let answers ← $ᵗ (AdaptiveBlocks.Answers Fields)}[freshEvent answers] :=
      split.trans (prEvent_or_le _ oldEvent freshEvent)
    _ ≤ preQueries * (2 * AdaptiveBlocks.charge parameters) +
        (preQueries + postQueries) * AdaptiveBlocks.charge parameters :=
      add_le_add (old_bound bound pool first pub fits enough alpha beta outside pre labels released post offered
        parameters preQueries preBound)
        (fresh_bound bound pool first pub fits enough alpha beta outside pre labels released post offered keeps
          parameters preQueries postQueries preBound postBound)
    _ = _ := by ring

attribute [local irreducible] ReturnedHit OfferedDisclosure.parameters

set_option maxRecDepth 4096 in
/-- The fixed PQSB source construction supplies the numerical curve charge;
there is no assumed accepted-spend security inequality in this theorem. -/
theorem offered_bound (keeps : ∀ prior, RetainedScanPrefix.KeepsOuter (labels prior)) (level : SourceSimulation.Level) (setup : GuardedSigning.Setup)
    (assignment : Generator.SigningFibers.Assignment) (supported : assignment ∈ Generator.SigningSupport.choices)
    (preQueries postQueries : Nat) (preBound : IsTotalQueryBound pre preQueries)
    (postBound : ∀ prior, IsTotalQueryBound (post prior) postQueries) :
    Pr{let answers ← $ᵗ (AdaptiveBlocks.Answers Fields)}[
      ReturnedHit bound pool first pub fits enough alpha beta outside pre labels released post offered
        (OfferedDisclosure.parameters level setup assignment) answers] ≤
      (3 * (preQueries : ℝ≥0∞) + postQueries) * CurveForgerBound.alpha (SourceSimulation.lengths level) := by
  simpa only [OfferedDisclosure.parameters_charge level setup assignment supported] using
    joint_bound bound pool first pub fits enough alpha beta outside pre labels released post offered keeps
      (OfferedDisclosure.parameters level setup assignment) preQueries postQueries preBound postBound

end PQSBImprove.Security.RetainedScanCounting
