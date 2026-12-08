/- Prefix provenance for an unmodified raw prephase followed by an arbitrary
later raw transcript. A target already queried in the prephase keeps exactly
that first-query prefix, even if later programming depends on the complete
prephase return. For a fresh target, own-block resampling preserves the whole
prephase result, raw log and cache. No globally patched prephase is substituted
for the actual hybrid execution, and no sampling law is asserted here. -/
import PQSBImprove.Security.PrefixCounting

namespace PQSBImprove.Security.HybridRawPrefix
open OracleComp OracleSpec LazyDoubleHash PrivateBlockPrefix PrefixCounting

variable {Outer Middle Result : Type} [DecidableEq Outer] [DecidableEq Middle]

def seen (mask : Outer → Bool) (log : QueryLog (spec Outer Middle)) : Bool :=
  log.any (fun entry => protectedQuery mask entry.1)

theorem seen_same (mask : Outer → Bool) (alpha : Outer → Middle) (beta : Middle → Middle)
    (left right : Outer → Middle) (agree : AgreeOutside mask left right)
    (client : OracleComp (spec Outer Middle) Result) (cache : Cache Outer Middle)
    (owners : NoOwners mask cache) :
    seen mask (observation alpha beta left client cache).1.2 =
      seen mask (observation alpha beta right client cache).1.2 := by
  induction client using OracleComp.inductionOn generalizing cache with
  | pure result => rfl
  | query_bind query next ih =>
    simp only [observation_query, seen, List.any_cons]
    by_cases selected : protectedQuery mask query = true
    · simp only [selected, Bool.true_or]
    · have free : protectedQuery mask query = false := Bool.eq_false_iff.mpr selected
      simp only [free, Bool.false_or]
      rw [step_same mask alpha beta left right agree query cache owners]
      exact ih _ _ (step_no_owners mask alpha beta right query cache owners free)

omit [DecidableEq Outer] [DecidableEq Middle] in
theorem before_append (mask : Outer → Bool) (prior suffix : QueryLog (spec Outer Middle))
    (present : seen mask prior = true) :
    before mask (prior ++ suffix) = before mask prior := by
  induction prior with
  | nil => simp [seen] at present
  | cons head tail ih =>
    by_cases selected : protectedQuery mask head.1 = true
    · simp only [before, List.cons_append, List.takeWhile_cons, selected, Bool.not_true,
        Bool.false_eq_true, ite_false]
    · have free : protectedQuery mask head.1 = false := Bool.eq_false_iff.mpr selected
      have later : seen mask tail = true := by simpa only [seen, List.any_cons, free, Bool.false_or] using present
      simpa only [before, List.cons_append, List.takeWhile_cons, free, Bool.not_false,
        Bool.true_eq, ite_true] using congrArg (List.cons head) (ih later)

/-- Both later transcripts may be arbitrary functions of all original
responses. Neither can affect the already observed first-target prefix. -/
theorem old_before_same (mask : Outer → Bool) (alpha : Outer → Middle) (beta : Middle → Middle)
    (left right : Outer → Middle) (agree : AgreeOutside mask left right)
    (client : OracleComp (spec Outer Middle) Result) (cache : Cache Outer Middle)
    (owners : NoOwners mask cache)
    (leftAfter rightAfter : QueryLog (spec Outer Middle))
    (old : seen mask (observation alpha beta left client cache).1.2 = true) :
    before mask ((observation alpha beta left client cache).1.2 ++ leftAfter) =
      before mask ((observation alpha beta right client cache).1.2 ++ rightAfter) := by
  have rightOld : seen mask (observation alpha beta right client cache).1.2 = true :=
    (seen_same mask alpha beta left right agree client cache owners).symm.trans old
  rw [before_append mask _ leftAfter old, before_append mask _ rightAfter rightOld]
  exact prior_same mask alpha beta left right agree client cache owners

/-- Before a fresh target is ever queried, the exact whole raw execution
does not use its flat cells. This includes the hidden cache and all answers. -/
theorem fresh_observation_same (mask : Outer → Bool) (alpha : Outer → Middle) (beta : Middle → Middle)
    (left right : Outer → Middle) (agree : AgreeOutside mask left right)
    (client : OracleComp (spec Outer Middle) Result) (cache : Cache Outer Middle)
    (owners : NoOwners mask cache)
    (fresh : seen mask (observation alpha beta left client cache).1.2 = false) :
    observation alpha beta left client cache = observation alpha beta right client cache := by
  induction client using OracleComp.inductionOn generalizing cache with
  | pure result => rfl
  | query_bind query next ih =>
    simp only [observation_query, seen, List.any_cons, Bool.or_eq_false_iff] at fresh
    have free := fresh.1
    have same := step_same mask alpha beta left right agree query cache owners
    simp only [observation_query]
    rw [same]
    have rest := ih ((DeferredPrivateTables.answer alpha beta right query).run cache).1
      ((DeferredPrivateTables.answer alpha beta right query).run cache).2
      (step_no_owners mask alpha beta right query cache owners free)
    have later : seen mask (observation alpha beta left
        (next ((DeferredPrivateTables.answer alpha beta right query).run cache).1)
        ((DeferredPrivateTables.answer alpha beta right query).run cache).2).1.2 = false := by
      simpa only [seen, ← same] using fresh.2
    rw [rest later]

section Canonical
open Selection Sighash.CanonicalFields TypedHashChain ByteDoubleHash Curve.DigestSampling FixedQueries
noncomputable local instance : DecidableEq Fields := Classical.decEq Fields

variable (bound : Nat) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound)
    (alpha : Outside32 bound → TypedHashChain.Middle) (beta : TypedHashChain.Middle → TypedHashChain.Middle)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Word)
    (client : OracleComp (splitSpec bound) Result)

theorem canonical_seen_update (fields : Fields) (answers : AdaptiveBlocks.Answers Fields) (words : AllWords) :
    seen (nineMask (AlternativeSelector.targets pool first pub fits fields))
      (observation alpha beta (flat bound pool first pub fits outside (Function.update answers fields words))
        client (empty _ _)).1.2 =
    seen (nineMask (AlternativeSelector.targets pool first pub fits fields))
      (observation alpha beta (flat bound pool first pub fits outside answers) client (empty _ _)).1.2 := by
  apply seen_same _ _ _ _ _ ?_ _ _ (empty_no_owners _)
  intro input free
  exact flat_update_outside bound pool first pub fits outside answers fields words input
    ((nineMask_false _ input).mp free)

/-- The actual unpatched raw prephase, not a reexecution under the released
patch, fixes every old target's hybrid raw prefix under own-target resampling. -/
theorem canonical_old_prefix (fields : Fields) (answers : AdaptiveBlocks.Answers Fields) (words : AllWords)
    (afterUpdated afterOriginal : QueryLog (splitSpec bound))
    (old : seen (nineMask (AlternativeSelector.targets pool first pub fits fields))
      (observation alpha beta (flat bound pool first pub fits outside answers) client (empty _ _)).1.2 = true) :
    before (nineMask (AlternativeSelector.targets pool first pub fits fields))
      ((observation alpha beta (flat bound pool first pub fits outside (Function.update answers fields words))
        client (empty _ _)).1.2 ++ afterUpdated) =
    before (nineMask (AlternativeSelector.targets pool first pub fits fields))
      ((observation alpha beta (flat bound pool first pub fits outside answers) client (empty _ _)).1.2 ++ afterOriginal) := by
  apply old_before_same _ _ _ _ _ ?_ _ _ (empty_no_owners _)
    afterUpdated afterOriginal
    ((canonical_seen_update bound pool first pub fits alpha beta outside client fields answers words).trans old)
  intro input free
  exact flat_update_outside bound pool first pub fits outside answers fields words input
    ((nineMask_false _ input).mp free)

theorem canonical_fresh_observation (fields : Fields) (answers : AdaptiveBlocks.Answers Fields) (words : AllWords)
    (fresh : seen (nineMask (AlternativeSelector.targets pool first pub fits fields))
      (observation alpha beta (flat bound pool first pub fits outside answers) client (empty _ _)).1.2 = false) :
    observation alpha beta (flat bound pool first pub fits outside (Function.update answers fields words))
      client (empty _ _) =
    observation alpha beta (flat bound pool first pub fits outside answers) client (empty _ _) := by
  apply fresh_observation_same _ _ _ _ _ ?_ _ _ (empty_no_owners _)
    ((canonical_seen_update bound pool first pub fits alpha beta outside client fields answers words).trans fresh)
  intro input free
  exact flat_update_outside bound pool first pub fits outside answers fields words input
    ((nineMask_false _ input).mp free)

end Canonical
end PQSBImprove.Security.HybridRawPrefix
