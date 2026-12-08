/- Joint counting for an unpatched raw prephase and the actual patched
post router. A virtual fixed-label scan is used only to define the selecting
raw history. The tester runs no scan: it starts the post router in exactly
the label-replayed state and probes only actual pre/post raw requests.
Independent offered words and disclosure parameters remain fixed here.
Transporting physical acceptance to this virtual-history event is separate. -/
import PQSBImprove.Security.VirtualScanPrefix
import PQSBImprove.Security.RoutingProbes

set_option maxRecDepth 4096

namespace PQSBImprove.Security.VirtualScanCounting
open OracleComp OracleSpec Selection Sighash.CanonicalFields TypedHashChain ByteDoubleHash
open Curve.DigestSampling FixedQueries LazyDoubleHash VirtualScanPrefix
open scoped ENNReal

noncomputable local instance : DecidableEq Fields := Classical.decEq Fields

variable {Result After : Type} (bound : Nat) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound) (enough : 32 ≤ bound)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Word)
    (pre : OracleComp (splitSpec bound) Result)
    (labels : Observation bound Result → List (Outside32 bound ⊕ Middle))
    (released : Observation bound Result → Fields)
    (post : Observation bound Result → OracleComp (splitSpec bound) After)
    (offered : AllWords)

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

theorem alternatives_update (target : Fields) (answers : AdaptiveBlocks.Answers Fields) (words : AllWords)
    (fresh : Fresh bound pool first pub fits alpha beta outside pre target answers)
    (different : target ≠ released (before bound pool first pub fits alpha beta outside pre answers)) :
    alternatives bound pool first pub fits enough alpha beta outside pre labels released post offered target
        (Function.update answers target words) =
      alternatives bound pool first pub fits enough alpha beta outside pre labels released post offered target answers := by
  unfold alternatives
  rw [prefix_update bound pool first pub fits alpha beta outside pre labels released post offered target answers words fresh different]
  simp only [patched, before_update bound pool first pub fits alpha beta outside pre target answers words fresh]
  rw [Function.update_comm different]
  exact SinglePatchAlternatives.original_update bound pool first pub fits outside enough beta _ _ target words

attribute [local irreducible] AdaptiveBlocks.event AdaptiveBlocks.charge
  Curve.curveData PQSB.pairsD Curve.TaggedDigestSet PQSB.RelaxedAccepts

/-- A target first appearing in the virtual scan is still a fresh target
for this bound. Its whole virtual prefix is proved invariant, not assumed. -/
theorem fresh_resample {n : Nat} (parameters : AdaptiveBlocks.Parameters n)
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
      rw [alternatives_update bound pool first pub fits enough alpha beta outside pre labels released post offered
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

noncomputable def preProgram : OracleComp (AdaptiveBlocks.spec Fields) (Observation bound Result) :=
  RoutingProbes.program bound pool first pub fits alpha beta outside pre.withQueryLog (PostRouting.state (empty _ _))

noncomputable def postProgram (prior : Observation bound Result) :
    OracleComp (AdaptiveBlocks.spec Fields) (Observation bound After) :=
  RoutingProbes.program bound pool first pub fits alpha beta outside (post prior).withQueryLog
    (PostRouting.replay alpha prior.2 (labels prior))

noncomputable def tester : OracleComp (AdaptiveBlocks.spec Fields)
    (Observation bound Result × Observation bound After) := do
  let prior ← preProgram bound pool first pub fits alpha beta outside pre
  let result ← OfferedCounting.program (released prior) offered
    (postProgram bound pool first pub fits alpha beta outside labels post prior)
  pure (prior, result)

theorem preProgram_eval (answers : AdaptiveBlocks.Answers Fields) :
    evalWithAnswerFn (QueryImpl.ofFn answers) (preProgram bound pool first pub fits alpha beta outside pre) =
      before bound pool first pub fits alpha beta outside pre answers :=
  RoutingProbes.program_eval _ _ _ _ _ _ _ _ _ _ _

theorem tester_eval (answers : AdaptiveBlocks.Answers Fields) :
    evalWithAnswerFn (QueryImpl.ofFn answers)
      (tester bound pool first pub fits alpha beta outside pre labels released post offered) =
      (before bound pool first pub fits alpha beta outside pre answers,
        after bound pool first pub fits alpha beta outside pre labels released post offered answers) := by
  simp only [tester, evalWithAnswerFn_bind, preProgram_eval, evalWithAnswerFn_pure,
    OfferedCounting.program_eval, postProgram, RoutingProbes.program_eval]
  rfl

theorem tester_bound (preQueries postQueries : Nat) (preBound : IsTotalQueryBound pre preQueries)
    (postBound : ∀ prior, IsTotalQueryBound (post prior) postQueries) :
    IsTotalQueryBound (tester bound pool first pub fits alpha beta outside pre labels released post offered)
      (preQueries + postQueries) := by
  apply isTotalQueryBound_bind (RoutingProbes.query_bound bound pool first pub fits alpha beta outside
    pre.withQueryLog _ preQueries ((isTotalQueryBound_withQueryLog_iff pre preQueries).mpr preBound))
  intro prior
  apply isTotalQueryBound_bind (OfferedCounting.program_bound _ offered _ postQueries
    (RoutingProbes.query_bound bound pool first pub fits alpha beta outside (post prior).withQueryLog _ postQueries
      ((isTotalQueryBound_withQueryLog_iff (post prior) postQueries).mpr (postBound prior)))) (n₂ := 0)
  intro result
  trivial

private theorem observe_map {Outer Middle A B : Type} [DecidableEq Outer] [DecidableEq Middle]
    (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (client : OracleComp (spec Outer Middle) A) (f : A → B) (routing : PostRouting.State Outer Middle) :
    RoutingPrefix.observe alpha beta flat (f <$> client) routing =
      let result := RoutingPrefix.observe alpha beta flat client routing
      ((f result.1.1, result.1.2), result.2) := by
  simp only [map_eq_bind_pure_comp, Function.comp_def, RoutingPrefix.observe_bind,
    RoutingPrefix.observe_pure, List.append_nil]

private theorem observe_logged {Outer Middle A : Type} [DecidableEq Outer] [DecidableEq Middle]
    (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (client : OracleComp (spec Outer Middle) A) (routing : PostRouting.State Outer Middle) :
    RoutingPrefix.observe alpha beta flat client.withQueryLog routing =
      let result := RoutingPrefix.observe alpha beta flat client routing
      ((result.1, result.1.2), result.2) := by
  induction client using OracleComp.inductionOn generalizing routing with
  | pure result => rfl
  | query_bind query next ih =>
    rw [FlatAgreement.logged_query, RoutingPrefix.observe_query, RoutingPrefix.observe_query]
    dsimp only
    rw [observe_map, ih]

/-- Only an actual later raw canonical receipt is required. Owners created
by the hidden scan are permitted, and no virtual scan query is charged. -/
theorem post_queried (answers : AdaptiveBlocks.Answers Fields) (target : Fields) (gate : Fin 9) (value : Middle)
    (present : (⟨Sum.inl (CanonicalBlocks.input bound pool first pub fits (target, gate)), value⟩ : Sigma (splitSpec bound)) ∈
      (after bound pool first pub fits alpha beta outside pre labels released post offered answers).1.2)
    (different : target ≠ released (before bound pool first pub fits alpha beta outside pre answers)) :
    (⟨target, answers target⟩ : Sigma (AdaptiveBlocks.spec Fields)) ∈
      tableQueryLog (tester bound pool first pub fits alpha beta outside pre labels released post offered) answers := by
  have seen := RoutingProbes.canonical_queried bound pool first pub fits alpha beta outside
    (patched bound pool first pub fits alpha beta outside pre released offered answers)
    (post (before bound pool first pub fits alpha beta outside pre answers)).withQueryLog
    (PostRouting.replay alpha (before bound pool first pub fits alpha beta outside pre answers).2
      (labels (before bound pool first pub fits alpha beta outside pre answers))) target gate value
      (by rw [observe_logged]; exact present)
  have compiled := OfferedCounting.program_log_mem
    (released (before bound pool first pub fits alpha beta outside pre answers)) offered
    (postProgram bound pool first pub fits alpha beta outside labels post
      (before bound pool first pub fits alpha beta outside pre answers)) answers
    ⟨target, answers target⟩ (by
      simpa only [postProgram, patched, Function.update_of_ne different, tableQueryLog, runLog_withQueryLog] using seen) different
  simp only [tester, tableQueryLog_bind, preProgram_eval, tableQueryLog_pure, List.append_nil]
  exact List.mem_append_right _ compiled

noncomputable def ReturnedHit {n : Nat} (parameters : AdaptiveBlocks.Parameters n)
    (answers : AdaptiveBlocks.Answers Fields) : Prop :=
  ∃ target gate value,
    (⟨Sum.inl (CanonicalBlocks.input bound pool first pub fits (target, gate)), value⟩ : Sigma (splitSpec bound)) ∈
      (after bound pool first pub fits alpha beta outside pre labels released post offered answers).1.2 ∧
    Hit bound pool first pub fits enough alpha beta outside pre labels released post offered parameters target answers

theorem fresh_bound {n : Nat} (parameters : AdaptiveBlocks.Parameters n)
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
    (tester bound pool first pub fits alpha beta outside pre labels released post offered) (preQueries + postQueries)
    (tester_bound bound pool first pub fits alpha beta outside pre labels released post offered preQueries postQueries preBound postBound)
    (fun target answers => Fresh bound pool first pub fits alpha beta outside pre target answers ∧
      Hit bound pool first pub fits enough alpha beta outside pre labels released post offered parameters target answers)
    (AdaptiveBlocks.charge parameters)
    (fresh_resample bound pool first pub fits enough alpha beta outside pre labels released post offered parameters)
  simp only [Nat.cast_add] at estimate
  refine (prEvent_mono _ _ _ ?_).trans estimate
  rintro answers ⟨target, gate, value, present, fresh, hit⟩
  exact ⟨⟨target, answers target⟩, post_queried bound pool first pub fits alpha beta outside pre labels released post offered
    answers target gate value present hit.1, fresh, hit⟩

/-- The old branch uses precisely the same virtual suffix, but its strict
prefix lies in the actual prephase and therefore needs no virtual answers. -/
theorem old_hit {n : Nat} (parameters : AdaptiveBlocks.Parameters n)
    (target : Fields) (answers : AdaptiveBlocks.Answers Fields)
    (notFresh : ¬ Fresh bound pool first pub fits alpha beta outside pre target answers)
    (hit : Hit bound pool first pub fits enough alpha beta outside pre labels released post offered parameters target answers) :
    AdaptiveOfferedCounting.OldHit bound pool first pub fits enough alpha beta outside pre parameters
      (fun table => (virtual bound pool first pub fits alpha beta outside pre labels released post offered table).1.2)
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
      (fun table => (virtual bound pool first pub fits alpha beta outside pre labels released post offered table).1.2)
      (fun table => released (before bound pool first pub fits alpha beta outside pre table))
      offered preQueries preBound)
  rintro answers ⟨target, absent, hit⟩
  exact ⟨target, old_hit bound pool first pub fits enough alpha beta outside pre labels released post offered
    parameters target answers absent hit⟩

/-- One joint actual-pre/post event, with no hidden-scan attempt charge.
The conservative fresh tester budget includes the prephase; tightening it
to a post-only budget would be a separate resource theorem. -/
theorem joint_bound {n : Nat} (parameters : AdaptiveBlocks.Parameters n)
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
        (fresh_bound bound pool first pub fits enough alpha beta outside pre labels released post offered
          parameters preQueries postQueries preBound postBound)
    _ = _ := by ring

/-- The fixed PQSB source construction supplies the numerical curve charge;
there is no assumed accepted-spend security inequality in this theorem. -/
theorem offered_bound (level : SourceSimulation.Level) (setup : GuardedSigning.Setup)
    (assignment : Generator.SigningFibers.Assignment) (supported : assignment ∈ Generator.SigningSupport.choices)
    (preQueries postQueries : Nat) (preBound : IsTotalQueryBound pre preQueries)
    (postBound : ∀ prior, IsTotalQueryBound (post prior) postQueries) :
    Pr{let answers ← $ᵗ (AdaptiveBlocks.Answers Fields)}[
      ReturnedHit bound pool first pub fits enough alpha beta outside pre labels released post offered
        (OfferedDisclosure.parameters level setup assignment) answers] ≤
      (3 * (preQueries : ℝ≥0∞) + postQueries) * CurveForgerBound.alpha (SourceSimulation.lengths level) := by
  simpa only [OfferedDisclosure.parameters_charge level setup assignment supported] using
    joint_bound bound pool first pub fits enough alpha beta outside pre labels released post offered
      (OfferedDisclosure.parameters level setup assignment) preQueries postQueries preBound postBound

end PQSBImprove.Security.VirtualScanCounting
