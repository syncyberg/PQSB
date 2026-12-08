/- A fixed released position determines a label-only scan skeleton from the
actual pre-observation. Replaying it under the patched table gives a virtual
raw prefix and the exact routing state used by the actual post compiler.
The post return, post raw log and final routing state are preserved. Virtual
scan answers are not identified with the real rejected signing words.

For a target absent from the prephase, own-target resampling fixes that whole
pre-observation and therefore its scan labels, physical release address and
post program. The virtual first-target raw prefix is then invariant, even if
the target first appears inside the uncharged scan skeleton. -/
import PQSBImprove.Security.RoutingPrefix
import PQSBImprove.Security.AdaptiveOfferedCounting

namespace PQSBImprove.Security.VirtualScanPrefix
open OracleComp OracleSpec Selection Sighash.CanonicalFields TypedHashChain ByteDoubleHash
open Curve.DigestSampling FixedQueries LazyDoubleHash PrivateBlockPrefix

noncomputable local instance : DecidableEq Fields := Classical.decEq Fields

abbrev Observation (bound : Nat) (Result : Type) :=
  (Result × QueryLog (splitSpec bound)) × PostRouting.State (Outside32 bound) Middle

variable {Result After : Type} (bound : Nat) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Word)
    (pre : OracleComp (splitSpec bound) Result)

noncomputable def before (answers : AdaptiveBlocks.Answers Fields) : Observation bound Result :=
  RoutingPrefix.observe alpha beta (PrefixCounting.flat bound pool first pub fits outside answers)
    pre (PostRouting.state (empty _ _))

theorem before_actual (answers : AdaptiveBlocks.Answers Fields) :
    before bound pool first pub fits alpha beta outside pre answers =
      let actual := PrefixCounting.observation alpha beta
        (PrefixCounting.flat bound pool first pub fits outside answers) pre (empty _ _)
      (actual.1, PostRouting.state actual.2) :=
  PostRouting.observations_eq alpha beta _ pre _ (DeferredPrivateTables.consistent_empty _ _ _)

noncomputable def Fresh (target : Fields) (answers : AdaptiveBlocks.Answers Fields) : Prop :=
  HybridRawPrefix.seen (nineMask (AlternativeSelector.targets pool first pub fits target))
    (before bound pool first pub fits alpha beta outside pre answers).1.2 = false

theorem fresh_update (target : Fields) (answers : AdaptiveBlocks.Answers Fields) (words : AllWords) :
    Fresh bound pool first pub fits alpha beta outside pre target (Function.update answers target words) ↔
      Fresh bound pool first pub fits alpha beta outside pre target answers := by
  simp only [Fresh, before_actual]
  rw [HybridRawPrefix.canonical_seen_update]

theorem fresh_free (target : Fields) (answers : AdaptiveBlocks.Answers Fields)
    (fresh : Fresh bound pool first pub fits alpha beta outside pre target answers) :
    ∀ entry ∈ (before bound pool first pub fits alpha beta outside pre answers).1.2,
      protectedQuery (nineMask (AlternativeSelector.targets pool first pub fits target)) entry.1 = false := by
  have absent := List.any_eq_false.mp fresh
  intro entry member
  exact Bool.eq_false_iff.mpr (absent entry member)

theorem before_update (target : Fields) (answers : AdaptiveBlocks.Answers Fields) (words : AllWords)
    (fresh : Fresh bound pool first pub fits alpha beta outside pre target answers) :
    before bound pool first pub fits alpha beta outside pre (Function.update answers target words) =
      before bound pool first pub fits alpha beta outside pre answers := by
  apply RoutingPrefix.fresh_same _ _ _ _ _ ?_ _ _ ?_
    (fresh_free bound pool first pub fits alpha beta outside pre target _
      ((fresh_update bound pool first pub fits alpha beta outside pre target answers words).mpr fresh))
  · intro input free
    exact PrefixCounting.flat_update_outside bound pool first pub fits outside answers target words input
      ((nineMask_false _ input).mp free)
  · intro middle outer impossible
    simp [PostRouting.state, empty] at impossible

theorem before_owners (target : Fields) (answers : AdaptiveBlocks.Answers Fields)
    (fresh : Fresh bound pool first pub fits alpha beta outside pre target answers) :
    RoutingPrefix.NoOwners (nineMask (AlternativeSelector.targets pool first pub fits target))
      (before bound pool first pub fits alpha beta outside pre answers).2 :=
  RoutingPrefix.fresh_no_owners _ alpha beta _ pre _
    (by intro middle outer impossible; simp [PostRouting.state, empty] at impossible)
    (fresh_free bound pool first pub fits alpha beta outside pre target answers fresh)

variable (labels : Observation bound Result → List (Outside32 bound ⊕ Middle))
    (released : Observation bound Result → Fields)
    (post : Observation bound Result → OracleComp (splitSpec bound) After)
    (offered : AllWords)

noncomputable def patched (answers : AdaptiveBlocks.Answers Fields) : AdaptiveBlocks.Answers Fields :=
  Function.update answers (released (before bound pool first pub fits alpha beta outside pre answers)) offered

noncomputable def after (answers : AdaptiveBlocks.Answers Fields) : Observation bound After :=
  let prior := before bound pool first pub fits alpha beta outside pre answers
  RoutingPrefix.observe alpha beta
    (PrefixCounting.flat bound pool first pub fits outside (patched bound pool first pub fits alpha beta outside pre released offered answers))
    (post prior) (PostRouting.replay alpha prior.2 (labels prior))

noncomputable def virtual (answers : AdaptiveBlocks.Answers Fields) : Observation bound After :=
  let prior := before bound pool first pub fits alpha beta outside pre answers
  RoutingPrefix.observe alpha beta
    (PrefixCounting.flat bound pool first pub fits outside (patched bound pool first pub fits alpha beta outside pre released offered answers))
    (RoutingPrefix.scan (labels prior) >>= fun _ => post prior) prior.2

/-- Only the explicitly virtual scan receipts are prepended. Actual post
observations and the replayed routing state are unchanged, without replaying
the scan in the post query budget. -/
theorem virtual_post (answers : AdaptiveBlocks.Answers Fields) :
    virtual bound pool first pub fits alpha beta outside pre labels released post offered answers =
      let prior := before bound pool first pub fits alpha beta outside pre answers
      let scanned := RoutingPrefix.observe alpha beta
        (PrefixCounting.flat bound pool first pub fits outside (patched bound pool first pub fits alpha beta outside pre released offered answers))
        (RoutingPrefix.scan (labels prior)) prior.2
      let actualPost := after bound pool first pub fits alpha beta outside pre labels released post offered answers
      ((actualPost.1.1, scanned.1.2 ++ actualPost.1.2), actualPost.2) :=
  RoutingPrefix.scan_then _ _ _ _ _ _

noncomputable def prefixOf (target : Fields) (answers : AdaptiveBlocks.Answers Fields) :
    QueryLog (splitSpec bound) :=
  PrefixCounting.before (nineMask (AlternativeSelector.targets pool first pub fits target))
    ((before bound pool first pub fits alpha beta outside pre answers).1.2 ++
      (virtual bound pool first pub fits alpha beta outside pre labels released post offered answers).1.2)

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

/-- The real prephase stays unpatched. Fixed labels replayed only for this
proof-event prefix give full receipt invariance, not just owner invariance. -/
theorem prefix_update (target : Fields) (answers : AdaptiveBlocks.Answers Fields) (words : AllWords)
    (fresh : Fresh bound pool first pub fits alpha beta outside pre target answers)
    (different : target ≠ released (before bound pool first pub fits alpha beta outside pre answers)) :
    prefixOf bound pool first pub fits alpha beta outside pre labels released post offered target
        (Function.update answers target words) =
      prefixOf bound pool first pub fits alpha beta outside pre labels released post offered target answers := by
  have same := before_update bound pool first pub fits alpha beta outside pre target answers words fresh
  have free := fresh_free bound pool first pub fits alpha beta outside pre target answers fresh
  simp only [prefixOf, virtual, patched, same]
  rw [before_append_free _ _ _ free, before_append_free _ _ _ free]
  apply congrArg (List.append _)
  change RoutingPrefix.prior _ _ _ _ _ _ = RoutingPrefix.prior _ _ _ _ _ _
  apply RoutingPrefix.prior_same _ _ _ _ _ ?_ _ _
    (before_owners bound pool first pub fits alpha beta outside pre target answers fresh)
  intro input outsideTarget
  rw [Function.update_comm different]
  exact PrefixCounting.flat_update_outside bound pool first pub fits outside
    (Function.update answers (released (before bound pool first pub fits alpha beta outside pre answers)) offered)
    target words input ((nineMask_false _ input).mp outsideTarget)

end PQSBImprove.Security.VirtualScanPrefix
