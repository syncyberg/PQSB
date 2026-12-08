/- Programming a label absent from the actual enriched prephase preserves
its entire return, typed/raw cache state and block-query transcript. The
four physical component prereads are part of that same preprogram. The
released label may depend on its actual return; freshness is an explicit
event, whose probability accounting is separate from this equality. -/
import PQSBImprove.Security.SourceSigningPrephase
import PQSBImprove.Security.AdaptiveProgramming

namespace PQSBImprove.Security.FreshSourcePrefix
open OracleComp OracleSpec Introspection.Script Selection Sighash
open TypedHashChain ByteDoubleHash Generator.SigningWordFibers
open scoped Classical

variable {bound : Nat} {Before : Type}
variable (enough : 520 ≤ bound) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : CanonicalFields.blockBound pool first pub ≤ bound)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
    (terminal : Input bound → Terminal) (contexts : Before → Context)
    (components : ∀ before, FullChallengeProgram.ComponentFits bound (contexts before))
    (pre : OracleComp (SharedBaseQueries.RawSpec bound) Before)

local notation "preprogram" => SourceSigningPrephase.program enough pool first pub fits alpha beta outside terminal contexts components pre
local notation "prestrategy" => SourceSigningPrephase.preStrategy enough pool first pub fits alpha beta outside terminal contexts components pre

/-- Freshness is measured in the actual strategy's complete ordered
challenge labels, including owner-routed component reads and repeats. -/
theorem observation_update (oracle : UpstreamInput → Item)
    (answers : AdaptiveBlocks.Answers CanonicalFields.Fields) (released : CanonicalFields.Fields)
    (words : WordBlock) (fresh : released ∉ (prestrategy).labels oracle answers) :
    AdaptiveProgramming.observed preprogram (Function.update answers released words) =
      AdaptiveProgramming.observed preprogram answers := by
  apply AdaptiveProgramming.observed_update
  intro entry member same
  apply fresh
  rw [SourceSigningPrephase.preStrategy, SourceSigningPrephase.strategy_labels]
  exact List.mem_map.mpr ⟨entry, member, same⟩

/-- The return contains the actual original return, all component preread
values, the complete typed log and the actual physical prefix cache. -/
theorem return_update (oracle : UpstreamInput → Item)
    (answers : AdaptiveBlocks.Answers CanonicalFields.Fields) (released : CanonicalFields.Fields)
    (words : WordBlock) (fresh : released ∉ (prestrategy).labels oracle answers) :
    evalWithAnswerFn (QueryImpl.ofFn (Function.update answers released words)) preprogram =
      evalWithAnswerFn (QueryImpl.ofFn answers) preprogram :=
  congrArg Prod.fst (observation_update enough pool first pub fits alpha beta outside terminal contexts components pre
    oracle answers released words fresh)

/-- This is the physical deterministic cache run, not just the abstract
strategy result. It starts with the same empty cache and original client. -/
theorem physical_update (oracle : UpstreamInput → Item)
    (answers : AdaptiveBlocks.Answers CanonicalFields.Fields) (released : CanonicalFields.Fields)
    (words : WordBlock) (fresh : released ∉ (prestrategy).labels oracle answers) :
    (simulateQ (DeferredPrivateTables.answer alpha beta
      (PrefixCounting.flat bound pool first pub fits outside (Function.update answers released words)))
      (ByteDoubleHash.compile bound (by omega)
        (OracleScript.compile terminal (SourceSigningPrephase.enrich enough contexts components pre).withQueryLog))).run
      (LazyDoubleHash.empty (Outside32 bound) Middle) =
    (simulateQ (DeferredPrivateTables.answer alpha beta
      (PrefixCounting.flat bound pool first pub fits outside answers))
      (ByteDoubleHash.compile bound (by omega)
        (OracleScript.compile terminal (SourceSigningPrephase.enrich enough contexts components pre).withQueryLog))).run
      (LazyDoubleHash.empty (Outside32 bound) Middle) := by
  rw [← SourceSigningPrephase.program_run, ← SourceSigningPrephase.program_run]
  exact return_update enough pool first pub fits alpha beta outside terminal contexts components pre
    oracle answers released words fresh

/-- An adaptive release selector retains the same selected label after
programming, because its complete observed prephase return is unchanged. -/
theorem selected_update (oracle : UpstreamInput → Item)
    (answers : AdaptiveBlocks.Answers CanonicalFields.Fields)
    (released : SourceSigningPrephase.Return bound Before → CanonicalFields.Fields)
    (words : WordBlock)
    (fresh : released (evalWithAnswerFn (QueryImpl.ofFn answers) preprogram) ∉ (prestrategy).labels oracle answers) :
    released (evalWithAnswerFn (QueryImpl.ofFn (Function.update answers
      (released (evalWithAnswerFn (QueryImpl.ofFn answers) preprogram)) words)) preprogram) =
      released (evalWithAnswerFn (QueryImpl.ofFn answers) preprogram) :=
  congrArg released (return_update enough pool first pub fits alpha beta outside terminal contexts components pre
    oracle answers _ words fresh)

end PQSBImprove.Security.FreshSourcePrefix
