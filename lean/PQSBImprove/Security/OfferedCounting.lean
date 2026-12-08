/- Curve counting after programming exactly one offered released block.
All other challenge responses and actual non-ALL selectors are evaluated
against the same patched table. The tested block must differ from the fixed
released label. That semantic separation is supplied separately by the
actual transaction-context/collision theorem.

The released label and word are fixed parameters here. A production nonce
schedule whose component hashes select its canonical labels still requires
its own exact routing and signing-replacement law. -/
import PQSBImprove.Security.OfferedDisclosure
import PQSBImprove.Security.PrefixPuzzle

namespace PQSBImprove.Security.OfferedCounting
open OracleComp OracleSpec TypedHashChain Selection Sighash.CanonicalFields
open Curve.DigestSampling FixedQueries
open scoped ENNReal

attribute [local irreducible] PQSB.tagArrangementCount PQSB.TagAccepts PQSB.IsTagArrangement
  PQSB.RelaxedAccepts Curve.curveData PQSB.pairsD Generator.SigningSupport.choices Curve.TaggedDigestSet
  PrefixCounting.Hit OfferedDisclosure.parameters CurveForgerBound.alpha

section Programming
variable {Label Value Result : Type} [DecidableEq Label]

def handler (released : Label) (value : Value) : QueryImpl (Label →ₒ Value) (OracleComp (Label →ₒ Value)) :=
  ⟨fun label => if label = released then pure value else liftM ((Label →ₒ Value).query label)⟩

def program (released : Label) (value : Value) (client : OracleComp (Label →ₒ Value) Result) :=
  simulateQ (handler released value) client

theorem handler_answer (released : Label) (value : Value) (table : Label → Value) (label : Label) :
    evalWithAnswerFn (QueryImpl.ofFn table) (handler released value label) =
      Function.update table released value label := by
  by_cases same : label = released
  · subst label
    simp [handler]
  · simp [handler, same, evalWithAnswerFn_liftM_query, QueryImpl.ofFn_apply]

/-- Pure programming of the released label preserves the entire original
answer-selected computation. It does not spend an oracle query at that label. -/
theorem program_eval (released : Label) (value : Value) (client : OracleComp (Label →ₒ Value) Result)
    (table : Label → Value) :
    evalWithAnswerFn (QueryImpl.ofFn table) (program released value client) =
      evalWithAnswerFn (QueryImpl.ofFn (Function.update table released value)) client := by
  rw [program, evalWithAnswerFn_simulateQ]
  congr 1
  ext label
  exact handler_answer released value table label

/-- Original logging remains visible in the returned observation, including
all repeated reads of the programmed label. -/
theorem program_observation (released : Label) (value : Value) (client : OracleComp (Label →ₒ Value) Result)
    (table : Label → Value) :
    evalWithAnswerFn (QueryImpl.ofFn table) (program released value client.withQueryLog) =
      (evalWithAnswerFn (QueryImpl.ofFn (Function.update table released value)) client,
        tableQueryLog client (Function.update table released value)) := by
  rw [program_eval, evalWithAnswerFn_withQueryLog]
  rfl

theorem program_bound (released : Label) (value : Value) (client : OracleComp (Label →ₒ Value) Result)
    (queries : Nat) (bounded : IsTotalQueryBound client queries) :
    IsTotalQueryBound (program released value client) queries := by
  apply bounded.simulateQ_of_step
  intro label
  by_cases same : label = released <;> simp [handler, same, IsTotalQueryBound]

/-- Every actual query to a different label survives in the compiled
external log, with exactly the same response and occurrence membership. -/
theorem program_log_mem (released : Label) (value : Value) (client : OracleComp (Label →ₒ Value) Result)
    (table : Label → Value) (entry : (_ : Label) × Value)
    (present : entry ∈ tableQueryLog client (Function.update table released value))
    (different : entry.1 ≠ released) : entry ∈ tableQueryLog (program released value client) table := by
  rw [program, tableQueryLog_simulateQ]
  simp only [handler_answer]
  apply List.mem_flatMap.mpr
  refine ⟨entry, present, ?_⟩
  simp only [handler, different, ↓reduceIte, tableQueryLog_query]
  have response := PrefixPuzzle.log_answer client (Function.update table released value) entry present
  simp only [Function.update_of_ne different] at response
  exact List.mem_singleton.mpr (Sigma.ext rfl (heq_of_eq response))

end Programming

section Count
noncomputable local instance : DecidableEq Fields := Classical.decEq Fields

variable {Result Output : Type} (bound : Nat) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound) (enough : 32 ≤ bound)
    (alpha : ByteDoubleHash.Outside32 bound → Middle) (beta : Middle → Middle)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Word)
    (client : OracleComp (ByteDoubleHash.splitSpec bound) Result)
    (level : SourceSimulation.Level) (setup : GuardedSigning.Setup)
    (assignment : Generator.SigningFibers.Assignment) (supported : assignment ∈ Generator.SigningSupport.choices)
    (released : Fields) (value : AllWords)

noncomputable def Hit (target : Fields) (answers : AdaptiveBlocks.Answers Fields) : Prop :=
  target ≠ released ∧ PrefixCounting.Hit bound pool first pub fits enough alpha beta outside client
    (fun _ _ => OfferedDisclosure.parameters level setup assignment) target (Function.update answers released value)

include supported in
/-- Resampling a different target commutes with the fixed released update.
The actual raw prefix and non-ALL selector therefore obey their proved
own-target invariance under this very same programmed table. -/
theorem hit_resample (target : Fields) (answers : AdaptiveBlocks.Answers Fields) :
    Pr{let words ← $ᵗ AllWords}[
      Hit bound pool first pub fits enough alpha beta outside client level setup assignment released value
        target (Function.update answers target words)] ≤
      CurveForgerBound.alpha (SourceSimulation.lengths level) := by
  by_cases different : target ≠ released
  · simp only [Hit]
    have commutes (words : AllWords) :
        Function.update (Function.update answers target words) released value =
          Function.update (Function.update answers released value) target words :=
      Function.update_comm different words value answers
    simp only [commutes]
    have estimate := (PrefixCounting.hit_resample bound pool first pub fits enough alpha beta outside client
      (fun _ _ => OfferedDisclosure.parameters level setup assignment) target
      (Function.update answers released value)).trans
      (le_of_eq (OfferedDisclosure.parameters_charge level setup assignment supported))
    convert estimate using 1
    exact prEvent_congr _ _ _ (fun _ => and_iff_right different)
  · simp only [Hit, different, false_and, prEvent_false]
    exact zero_le

include supported in
/-- The original adaptive tester reads the programmed table. Only hits at
the semantically distinct forged block are counted, and all of its actual
non-ALL values come from that same table and strict raw prefix. -/
theorem queried_bound (tester : OracleComp (AdaptiveBlocks.spec Fields) Output) (queries : Nat)
    (bounded : IsTotalQueryBound tester queries) :
    Pr{let answers ← $ᵗ (AdaptiveBlocks.Answers Fields)}[
      ∃ entry ∈ tableQueryLog tester (Function.update answers released value),
        Hit bound pool first pub fits enough alpha beta outside client level setup assignment released value entry.1 answers] ≤
      queries * CurveForgerBound.alpha (SourceSimulation.lengths level) := by
  refine (prEvent_mono _ _ _ ?_).trans
    (prEvent_tableQueryLog_bad_le (program released value tester) queries
      (program_bound released value tester queries bounded)
      (Hit bound pool first pub fits enough alpha beta outside client level setup assignment released value)
      (CurveForgerBound.alpha (SourceSimulation.lengths level))
      (hit_resample bound pool first pub fits enough alpha beta outside client level setup assignment supported released value))
  rintro answers ⟨entry, present, hit⟩
  exact ⟨entry, program_log_mem released value tester answers entry present hit.1, hit⟩

end Count
end PQSBImprove.Security.OfferedCounting
