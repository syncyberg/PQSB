/- A released address may be selected from the complete adaptive prephase.
The compiler retains both original observations and programs only the
postphase. Fresh targets admit the same fixed-release counting bound because
their resampling leaves the entire pre-observation unchanged. Targets already
queried before release are deliberately excluded from that theorem; a fixed
release estimate alone does not justify counting those targets. -/
import PQSBImprove.Security.OfferedCounting

set_option maxRecDepth 4096

namespace PQSBImprove.Security.AdaptiveProgramming
open OracleComp OracleSpec
open scoped ENNReal

variable {Label Value Before After : Type} [DecidableEq Label]

abbrev Observation (Label Value Result : Type) := Result × QueryLog (Label →ₒ Value)

def observed (pre : OracleComp (Label →ₒ Value) Before) (table : Label → Value) :
    Observation Label Value Before :=
  (evalWithAnswerFn (QueryImpl.ofFn table) pre, tableQueryLog pre table)

def Fresh (target : Label) (pre : OracleComp (Label →ₒ Value) Before)
    (table : Label → Value) : Prop :=
  ∀ entry ∈ tableQueryLog pre table, entry.1 ≠ target

/-- Resampling an unvisited address preserves every original prephase reply,
the return value, the query order, and all repeated queries. -/
theorem observed_update (target : Label) (pre : OracleComp (Label →ₒ Value) Before)
    (table : Label → Value) (value : Value) (fresh : Fresh target pre table) :
    observed pre (Function.update table target value) = observed pre table := by
  induction pre using OracleComp.inductionOn with
  | pure result => rfl
  | query_bind query next ih =>
    have different : query ≠ target := fresh ⟨query, table query⟩ (by simp)
    have later : Fresh target (next (table query)) table := by
      intro entry member
      exact fresh entry (by simp only [tableQueryLog_query_bind, List.mem_cons]; exact Or.inr member)
    have rest := ih (table query) later
    simp only [observed, tableQueryLog_query_bind, evalWithAnswerFn_bind,
      evalWithAnswerFn_liftM_query, QueryImpl.ofFn_apply,
      Function.update_of_ne different] at rest ⊢
    obtain ⟨returned, logged⟩ := Prod.mk.inj rest
    rw [returned, logged]

theorem fresh_update (target : Label) (pre : OracleComp (Label →ₒ Value) Before)
    (table : Label → Value) (value : Value) :
    Fresh target pre (Function.update table target value) ↔ Fresh target pre table := by
  constructor
  · intro fresh
    have same := observed_update target pre (Function.update table target value) (table target) fresh
    have restored : Function.update (Function.update table target value) target (table target) = table := by
      funext label
      by_cases equal : label = target <;> simp [equal]
    rw [restored] at same
    have logs := congrArg Prod.snd same
    change tableQueryLog pre table = tableQueryLog pre (Function.update table target value) at logs
    intro entry member
    exact fresh entry (logs ▸ member)
  · intro fresh
    have same := congrArg Prod.snd (observed_update target pre table value fresh)
    change tableQueryLog pre (Function.update table target value) = tableQueryLog pre table at same
    intro entry member
    exact fresh entry (same ▸ member)

def program (pre : OracleComp (Label →ₒ Value) Before)
    (released : Observation Label Value Before → Label) (value : Value)
    (post : Observation Label Value Before → OracleComp (Label →ₒ Value) After) :
    OracleComp (Label →ₒ Value) (Observation Label Value Before × Observation Label Value After) := do
  let before ← pre.withQueryLog
  let after ← OfferedCounting.program (released before) value (post before).withQueryLog
  pure (before, after)

theorem program_eval (pre : OracleComp (Label →ₒ Value) Before)
    (released : Observation Label Value Before → Label) (value : Value)
    (post : Observation Label Value Before → OracleComp (Label →ₒ Value) After) (table : Label → Value) :
    evalWithAnswerFn (QueryImpl.ofFn table) (program pre released value post) =
      let before := observed pre table
      (before, observed (post before) (Function.update table (released before) value)) := by
  simp only [program, evalWithAnswerFn_bind, evalWithAnswerFn_withQueryLog,
    evalWithAnswerFn_pure, OfferedCounting.program_observation, observed]
  rfl

theorem program_bound (pre : OracleComp (Label →ₒ Value) Before)
    (released : Observation Label Value Before → Label) (value : Value)
    (post : Observation Label Value Before → OracleComp (Label →ₒ Value) After)
    (preQueries postQueries : Nat) (preBound : IsTotalQueryBound pre preQueries)
    (postBound : ∀ before, IsTotalQueryBound (post before) postQueries) :
    IsTotalQueryBound (program pre released value post) (preQueries + postQueries) := by
  apply isTotalQueryBound_bind ((isTotalQueryBound_withQueryLog_iff pre preQueries).mpr preBound)
  intro before
  apply isTotalQueryBound_bind
    (OfferedCounting.program_bound (released before) value (post before).withQueryLog postQueries
      ((isTotalQueryBound_withQueryLog_iff (post before) postQueries).mpr (postBound before))) (n₂ := 0)
  intro after
  trivial

/-- An actual postquery at any other address remains a query of the same
whole adaptive compiler, rather than a separate conditionally sampled game. -/
theorem post_log_mem (pre : OracleComp (Label →ₒ Value) Before)
    (released : Observation Label Value Before → Label) (value : Value)
    (post : Observation Label Value Before → OracleComp (Label →ₒ Value) After)
    (table : Label → Value) (entry : (_ : Label) × Value)
    (present : entry ∈ tableQueryLog (post (observed pre table))
      (Function.update table (released (observed pre table)) value))
    (different : entry.1 ≠ released (observed pre table)) :
    entry ∈ tableQueryLog (program pre released value post) table := by
  have compiled := OfferedCounting.program_log_mem (released (observed pre table)) value
    (post (observed pre table)).withQueryLog table entry
      (by simpa only [tableQueryLog, runLog_withQueryLog] using present) different
  simp only [program, tableQueryLog_bind, evalWithAnswerFn_withQueryLog,
    tableQueryLog_pure, List.append_nil]
  change entry ∈ tableQueryLog pre.withQueryLog table ++
    tableQueryLog (OfferedCounting.program (released (observed pre table)) value
      (post (observed pre table)).withQueryLog) table
  exact List.mem_append_right _ compiled

section Counting
variable [Fintype Label] [SampleableType Value]

omit [Fintype Label] in
/-- Here `test` may already include the fixed released-cell patch. Its
bound is universal over the fixed complete pre-observation, not conditional
on an observation of the random table. -/
theorem fresh_resample (pre : OracleComp (Label →ₒ Value) Before)
    (test : Observation Label Value Before → Label → (Label → Value) → Prop)
    (charge : ℝ≥0∞)
    (pointwise : ∀ before target table,
      Pr{let value ← $ᵗ Value}[test before target (Function.update table target value)] ≤ charge)
    (target : Label) (table : Label → Value) :
    Pr{let value ← $ᵗ Value}[
      Fresh target pre (Function.update table target value) ∧
        test (observed pre (Function.update table target value)) target
          (Function.update table target value)] ≤ charge := by
  by_cases fresh : Fresh target pre table
  · simp only [fresh_update, fresh, true_and, observed_update target pre table _ fresh]
    exact pointwise (observed pre table) target table
  · simp only [fresh_update, fresh, false_and, prEvent_false]
    exact zero_le

/-- Only newly queried forged targets are covered. The original adaptive
prephase remains inside the tester and is charged in its total query budget. -/
theorem fresh_post_bound (pre : OracleComp (Label →ₒ Value) Before)
    (released : Observation Label Value Before → Label) (value : Value)
    (post : Observation Label Value Before → OracleComp (Label →ₒ Value) After)
    (test : Observation Label Value Before → Label → (Label → Value) → Prop)
    (charge : ℝ≥0∞)
    (separated : ∀ before target table, test before target table → target ≠ released before)
    (pointwise : ∀ before target table,
      Pr{let answer ← $ᵗ Value}[test before target (Function.update table target answer)] ≤ charge)
    (preQueries postQueries : Nat) (preBound : IsTotalQueryBound pre preQueries)
    (postBound : ∀ before, IsTotalQueryBound (post before) postQueries) :
    Pr{let table ← $ᵗ (Label → Value)}[
      ∃ entry ∈ tableQueryLog (post (observed pre table))
          (Function.update table (released (observed pre table)) value),
        Fresh entry.1 pre table ∧ test (observed pre table) entry.1 table] ≤
      (preQueries + postQueries) * charge := by
  have estimate :=
    (prEvent_tableQueryLog_bad_le (program pre released value post) (preQueries + postQueries)
      (program_bound pre released value post preQueries postQueries preBound postBound)
      (fun target table => Fresh target pre table ∧ test (observed pre table) target table) charge
      (fresh_resample pre test charge pointwise))
  simp only [Nat.cast_add] at estimate
  refine (prEvent_mono _ _ _ ?_).trans estimate
  rintro table ⟨entry, present, fresh, tested⟩
  exact ⟨entry, post_log_mem pre released value post table entry present
    (separated (observed pre table) entry.1 table tested), fresh, tested⟩

end Counting

/-- This concatenates the two retained original logs. The external compiler
log can omit programmed reads, while this observation includes them. -/
def hybridLog (pre : OracleComp (Label →ₒ Value) Before)
    (released : Observation Label Value Before → Label) (value : Value)
    (post : Observation Label Value Before → OracleComp (Label →ₒ Value) After)
    (table : Label → Value) : QueryLog (Label →ₒ Value) :=
  (observed pre table).2 ++ tableQueryLog (post (observed pre table))
    (Function.update table (released (observed pre table)) value)

theorem strict_append (target : Label) (prior suffix : QueryLog (Label →ₒ Value))
    (present : ∃ entry ∈ prior, entry.1 = target) :
    (prior ++ suffix).takeWhile (fun entry => decide (entry.1 ≠ target)) =
      prior.takeWhile (fun entry => decide (entry.1 ≠ target)) := by
  induction prior with
  | nil => simp at present
  | cons head tail ih =>
    by_cases same : head.1 = target
    · simp [same]
    · obtain ⟨entry, member, selected⟩ := present
      have later : entry ∈ tail := by
        rcases List.mem_cons.mp member with equal | member
        · exact False.elim (same (equal ▸ selected))
        · exact member
      simpa only [List.cons_append, List.takeWhile_cons, decide_eq_true same, ite_true] using
        congrArg (List.cons head) (ih ⟨entry, later, selected⟩)

/-- For an old target, the hybrid's first-target prefix is exactly the
original prephase prefix, regardless of every later programming choice. -/
theorem old_prefix (target : Label) (pre : OracleComp (Label →ₒ Value) Before)
    (released : Observation Label Value Before → Label) (value : Value)
    (post : Observation Label Value Before → OracleComp (Label →ₒ Value) After)
    (table : Label → Value) (old : ¬ Fresh target pre table) :
    (hybridLog pre released value post table).takeWhile (fun entry => decide (entry.1 ≠ target)) =
      PrefixPuzzle.before target pre table := by
  classical
  have present : ∃ entry ∈ tableQueryLog pre table, entry.1 = target := by
    obtain ⟨entry, member⟩ := not_forall.mp old
    exact ⟨entry, (not_imp.mp member).1, by simpa using (not_imp.mp member).2⟩
  exact strict_append target _ _ present

theorem old_prefix_update (target : Label) (pre : OracleComp (Label →ₒ Value) Before)
    (released : Observation Label Value Before → Label) (value replacement : Value)
    (post : Observation Label Value Before → OracleComp (Label →ₒ Value) After)
    (table : Label → Value) (old : ¬ Fresh target pre table) :
    (hybridLog pre released value post (Function.update table target replacement)).takeWhile
      (fun entry => decide (entry.1 ≠ target)) =
      (hybridLog pre released value post table).takeWhile (fun entry => decide (entry.1 ≠ target)) := by
  rw [old_prefix target pre released value post table old,
    old_prefix target pre released value post (Function.update table target replacement)
      (fun fresh => old ((fresh_update target pre table replacement).mp fresh)),
    PrefixPuzzle.before_update]

section Offered
open TypedHashChain Selection Sighash.CanonicalFields Curve.DigestSampling FixedQueries
noncomputable local instance : DecidableEq Fields := Classical.decEq Fields

/-- Concrete specialization: the fresh-target mass is the already proved
curve count, with one fixed independent offered assignment and nine words.
No assumed security inequality or conditional table distribution is used. -/
theorem fresh_offered_bound {RawResult : Type} (bound : Nat) (pool : Bytecode.CommitmentPool)
    (first : Nat) (pub : Bytes) (fits : blockBound pool first pub ≤ bound) (enough : 32 ≤ bound)
    (alpha : ByteDoubleHash.Outside32 bound → Middle) (beta : Middle → Middle)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Word)
    (pre : OracleComp (AdaptiveBlocks.spec Fields) Before)
    (released : Observation Fields AllWords Before → Fields) (value : AllWords)
    (post : Observation Fields AllWords Before → OracleComp (AdaptiveBlocks.spec Fields) After)
    (rawClient : Observation Fields AllWords Before → OracleComp (ByteDoubleHash.splitSpec bound) RawResult)
    (level : SourceSimulation.Level) (setup : GuardedSigning.Setup)
    (assignment : Generator.SigningFibers.Assignment) (supported : assignment ∈ Generator.SigningSupport.choices)
    (preQueries postQueries : Nat) (preBound : IsTotalQueryBound pre preQueries)
    (postBound : ∀ before, IsTotalQueryBound (post before) postQueries) :
    Pr{let answers ← $ᵗ (AdaptiveBlocks.Answers Fields)}[
      ∃ entry ∈ tableQueryLog (post (observed pre answers))
          (Function.update answers (released (observed pre answers)) value),
        Fresh entry.1 pre answers ∧
        OfferedCounting.Hit bound pool first pub fits enough alpha beta outside
          (rawClient (observed pre answers)) level setup assignment
          (released (observed pre answers)) value entry.1 answers] ≤
      (preQueries + postQueries) * CurveForgerBound.alpha (SourceSimulation.lengths level) := by
  exact fresh_post_bound pre released value post
    (fun before target answers => OfferedCounting.Hit bound pool first pub fits enough alpha beta outside
      (rawClient before) level setup assignment (released before) value target answers)
    (CurveForgerBound.alpha (SourceSimulation.lengths level))
    (fun _ _ _ hit => hit.1)
    (fun before => OfferedCounting.hit_resample bound pool first pub fits enough alpha beta outside
      (rawClient before) level setup assignment supported (released before) value)
    preQueries postQueries preBound postBound

end Offered
end PQSBImprove.Security.AdaptiveProgramming
