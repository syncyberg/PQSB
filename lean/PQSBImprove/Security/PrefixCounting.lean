/- The first protected-block prefix is computed from the same deterministic
raw execution. Fixing private tables makes this exact prefix invariant under
resampling that block. This is the deterministic interface used after the
independent private-tree law; no transcript distribution is assumed. -/
import PQSBImprove.Security.ConditionedFlat
import PQSBImprove.Security.AllModeSelector
import PQSBImprove.Security.AlternativeSelector

namespace PQSBImprove.Security.PrefixCounting
open OracleComp OracleSpec LazyDoubleHash DeferredPrivateTables PrivateBlockPrefix

section Raw
variable {Outer Middle Result : Type} [DecidableEq Outer] [DecidableEq Middle]

def observation (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (client : OracleComp (spec Outer Middle) Result) (cache : Cache Outer Middle) :
    (Result × QueryLog (spec Outer Middle)) × Cache Outer Middle :=
  (simulateQ (answer alpha beta flat) client.withQueryLog).run cache

@[simp] theorem observation_pure (alpha : Outer → Middle) (beta : Middle → Middle)
    (flat : Outer → Middle) (result : Result) (cache : Cache Outer Middle) :
    observation alpha beta flat (pure result) cache = ((result, []), cache) := rfl

theorem observation_query (alpha : Outer → Middle) (beta : Middle → Middle)
    (flat : Outer → Middle) (query : Outer ⊕ Middle)
    (next : Middle → OracleComp (spec Outer Middle) Result) (cache : Cache Outer Middle) :
    observation alpha beta flat (liftM ((spec Outer Middle).query query) >>= next) cache =
      let replied := (answer alpha beta flat query).run cache
      let rest := observation alpha beta flat (next replied.1) replied.2
      ((rest.1.1, ⟨query, replied.1⟩ :: rest.1.2), rest.2) := by
  simp only [observation, FlatAgreement.logged_query, simulateQ_bind, simulateQ_spec_query,
    simulateQ_map, StateT.run_bind, StateT.run_map]
  rfl

def before (targetMask : Outer → Bool) (log : QueryLog (spec Outer Middle)) :
    QueryLog (spec Outer Middle) :=
  log.takeWhile (fun entry => !(protectedQuery targetMask entry.1))

def prior (targetMask : Outer → Bool) (alpha : Outer → Middle) (beta : Middle → Middle)
    (flat : Outer → Middle) (client : OracleComp (spec Outer Middle) Result)
    (cache : Cache Outer Middle) : QueryLog (spec Outer Middle) :=
  before targetMask (observation alpha beta flat client cache).1.2

/-- Equality includes every raw response before the first protected outer
request. It applies even to executions with a set failure flag. -/
theorem prior_same (targetMask : Outer → Bool) (alpha : Outer → Middle) (beta : Middle → Middle)
    (left right : Outer → Middle) (agree : AgreeOutside targetMask left right)
    (client : OracleComp (spec Outer Middle) Result) (cache : Cache Outer Middle)
    (owners : NoOwners targetMask cache) :
    prior targetMask alpha beta left client cache = prior targetMask alpha beta right client cache := by
  induction client using OracleComp.inductionOn generalizing cache with
  | pure result => rfl
  | query_bind query next ih =>
    simp only [prior, observation_query, before]
    by_cases selected : protectedQuery targetMask query = true
    · simp only [selected, Bool.not_true, List.takeWhile_cons_of_neg, Bool.false_eq_true, not_false_eq_true]
    · have free : protectedQuery targetMask query = false := Bool.eq_false_iff.mpr selected
      simp only [free, Bool.not_false, List.takeWhile_cons_of_pos]
      rw [step_same targetMask alpha beta left right agree query cache owners]
      exact congrArg (List.cons _) (ih _ _ (step_no_owners targetMask alpha beta right query cache owners free))

theorem prior_empty_same (targetMask : Outer → Bool) (alpha : Outer → Middle) (beta : Middle → Middle)
    (left right : Outer → Middle) (agree : AgreeOutside targetMask left right)
    (client : OracleComp (spec Outer Middle) Result) :
    prior targetMask alpha beta left client (empty Outer Middle) =
      prior targetMask alpha beta right client (empty Outer Middle) :=
  prior_same targetMask alpha beta left right agree client _ (empty_no_owners targetMask)

omit [DecidableEq Outer] [DecidableEq Middle] in
theorem before_free (targetMask : Outer → Bool) (log : QueryLog (spec Outer Middle)) :
    ∀ entry ∈ before targetMask log, protectedQuery targetMask entry.1 = false := by
  intro entry member
  induction log with
  | nil => cases member
  | cons head rest ih =>
    by_cases selected : protectedQuery targetMask head.1 = true
    · simp [before, selected] at member
    · have free : protectedQuery targetMask head.1 = false := Bool.eq_false_iff.mpr selected
      simp only [before, List.takeWhile_cons, free, Bool.not_false, ite_true,
        List.mem_cons] at member
      rcases member with rfl | member
      · exact free
      · exact ih member

omit [DecidableEq Outer] [DecidableEq Middle] in
theorem before_prefix (targetMask : Outer → Bool) (log : QueryLog (spec Outer Middle)) :
    List.IsPrefix (before targetMask log) log := List.takeWhile_prefix _

omit [DecidableEq Outer] [DecidableEq Middle] in
/-- If a protected raw request was made, the computed prefix is followed
by that actual first request, with its recorded answer and complete tail. -/
theorem before_first (targetMask : Outer → Bool) (log : QueryLog (spec Outer Middle))
    (present : ∃ entry ∈ log, protectedQuery targetMask entry.1 = true) :
    ∃ entry tail, log = before targetMask log ++ entry :: tail ∧
      protectedQuery targetMask entry.1 = true := by
  induction log with
  | nil => obtain ⟨_, impossible, _⟩ := present; cases impossible
  | cons head rest ih =>
    by_cases selected : protectedQuery targetMask head.1 = true
    · exact ⟨head, rest, by simp [before, selected], selected⟩
    · have free : protectedQuery targetMask head.1 = false := Bool.eq_false_iff.mpr selected
      have later : ∃ entry ∈ rest, protectedQuery targetMask entry.1 = true := by
        obtain ⟨entry, member, selectedEntry⟩ := present
        rcases List.mem_cons.mp member with rfl | member
        · exact False.elim (selected selectedEntry)
        · exact ⟨entry, member, selectedEntry⟩
      obtain ⟨entry, tail, split, tested⟩ := ih later
      refine ⟨entry, tail, ?_, tested⟩
      simpa only [before, List.takeWhile_cons, free, Bool.not_false, Bool.true_eq, ite_true,
        List.cons_append] using congrArg (List.cons head) split

omit [DecidableEq Middle] in
theorem before_nine_free (targets : Fin 9 → Outer) (log : QueryLog (spec Outer Middle)) :
    FirstCanonicalBlock.Free targets (before (nineMask targets) log) := by
  intro entry member gate equal
  have free := before_free (nineMask targets) log entry member
  rw [equal] at free
  simp [protectedQuery, nineMask] at free

end Raw

section Canonical
open Selection Sighash.CanonicalFields TypedHashChain ByteDoubleHash Curve.DigestSampling FixedQueries
open scoped ENNReal
noncomputable local instance : DecidableEq Fields := Classical.decEq Fields

variable (bound : Nat) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
  (fits : blockBound pool first pub ≤ bound)

noncomputable def flat (outside : CanonicalBlocks.Other bound pool first pub fits → Word)
    (answers : AdaptiveBlocks.Answers Fields) : Outside32 bound → Middle :=
  (CanonicalBlocks.wordTable bound).symm
    ((CanonicalBlocks.splitTable bound pool first pub fits).symm (outside, answers))

theorem flat_at (outside : CanonicalBlocks.Other bound pool first pub fits → Word)
    (answers : AdaptiveBlocks.Answers Fields) (fields : Fields) (gate : Fin 9) :
    flat bound pool first pub fits outside answers
      (CanonicalBlocks.input bound pool first pub fits (fields, gate)) =
      CanonicalBlocks.responseEquiv.symm (answers fields gate) := by
  change CanonicalBlocks.responseEquiv.symm
    (Sum.elim (Function.uncurry answers) outside
      ((CanonicalBlocks.labels bound pool first pub fits).symm
        ((CanonicalBlocks.labels bound pool first pub fits) (.inl (fields, gate))))) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- Replacing one nine-word block changes exactly its nine actual byte
cells. Repetitions in raw observations do not create extra coordinates. -/
theorem flat_update_outside (outside : CanonicalBlocks.Other bound pool first pub fits → Word)
    (answers : AdaptiveBlocks.Answers Fields) (fields : Fields) (words : AllWords)
    (input : Outside32 bound)
    (free : ∀ gate, input ≠ CanonicalBlocks.input bound pool first pub fits (fields, gate)) :
    flat bound pool first pub fits outside (Function.update answers fields words) input =
      flat bound pool first pub fits outside answers input := by
  classical
  change CanonicalBlocks.responseEquiv.symm
    (Sum.elim (Function.uncurry (Function.update answers fields words)) outside
      ((CanonicalBlocks.labels bound pool first pub fits).symm input)) =
    CanonicalBlocks.responseEquiv.symm
    (Sum.elim (Function.uncurry answers) outside
      ((CanonicalBlocks.labels bound pool first pub fits).symm input))
  cases label : (CanonicalBlocks.labels bound pool first pub fits).symm input with
  | inr other => rfl
  | inl coordinate =>
    have reconstructed := (CanonicalBlocks.labels bound pool first pub fits).apply_symm_apply input
    rw [label] at reconstructed
    have distinct : coordinate.1 ≠ fields := by
      intro same
      have pairEq : coordinate = (fields, coordinate.2) := Prod.ext same rfl
      apply free coordinate.2
      exact reconstructed.symm.trans (congrArg (CanonicalBlocks.input bound pool first pub fits) pairEq)
    simp only [Sum.elim_inl, Function.uncurry, Function.update_of_ne distinct]

noncomputable def blockPrior {Result : Type} (alpha : Outside32 bound → Middle) (beta : Middle → Middle)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Word)
    (client : OracleComp (splitSpec bound) Result) (fields : Fields) (answers : AdaptiveBlocks.Answers Fields) :
    QueryLog (splitSpec bound) :=
  prior (nineMask (AlternativeSelector.targets pool first pub fits fields)) alpha beta
    (flat bound pool first pub fits outside answers) client (empty (Outside32 bound) Middle)

theorem blockPrior_update {Result : Type} (alpha : Outside32 bound → Middle) (beta : Middle → Middle)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Word)
    (client : OracleComp (splitSpec bound) Result) (fields : Fields)
    (answers : AdaptiveBlocks.Answers Fields) (words : AllWords) :
    blockPrior bound pool first pub fits alpha beta outside client fields (Function.update answers fields words) =
      blockPrior bound pool first pub fits alpha beta outside client fields answers := by
  classical
  apply prior_empty_same
  intro input free
  apply flat_update_outside bound pool first pub fits outside answers fields words
  exact (nineMask_false _ input).mp free

noncomputable def blockAlternatives {Result : Type} (enough : 32 ≤ bound)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Word)
    (client : OracleComp (splitSpec bound) Result) (fields : Fields)
    (answers : AdaptiveBlocks.Answers Fields) : AlternativeWords :=
  AlternativeSelector.alternatives enough pool first pub fits beta
    (flat bound pool first pub fits outside answers)
    (blockPrior bound pool first pub fits alpha beta outside client fields answers) fields

/-- Both the selected history and the actual alternative-message function
are invariant; no separately sampled alternative table is used. -/
theorem blockAlternatives_update {Result : Type} (enough : 32 ≤ bound)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Word)
    (client : OracleComp (splitSpec bound) Result) (fields : Fields)
    (answers : AdaptiveBlocks.Answers Fields) (words : AllWords) :
    blockAlternatives bound pool first pub fits enough alpha beta outside client fields
      (Function.update answers fields words) =
      blockAlternatives bound pool first pub fits enough alpha beta outside client fields answers := by
  classical
  unfold blockAlternatives
  rw [blockPrior_update]
  apply AlternativeSelector.alternatives_congr
  exact flat_update_outside bound pool first pub fits outside answers fields words

noncomputable def Hit {Result : Type} {n : Nat} (enough : 32 ≤ bound)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Word)
    (client : OracleComp (splitSpec bound) Result)
    (parameters : Fields → QueryLog (splitSpec bound) → AdaptiveBlocks.Parameters n)
    (fields : Fields) (answers : AdaptiveBlocks.Answers Fields) : Prop :=
  reduceVector (answers fields) ∈ AdaptiveBlocks.event
    (parameters fields (blockPrior bound pool first pub fits alpha beta outside client fields answers))
    (blockAlternatives bound pool first pub fits enough alpha beta outside client fields answers)

/-- Actual pre-block history and all non-ALL messages may depend on every
other canonical block. Fixing those cells leaves the exact established
nine-word curve-counting bound at the selected block. -/
theorem hit_resample {Result : Type} {n : Nat} (enough : 32 ≤ bound)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Word)
    (client : OracleComp (splitSpec bound) Result)
    (parameters : Fields → QueryLog (splitSpec bound) → AdaptiveBlocks.Parameters n)
    (fields : Fields) (answers : AdaptiveBlocks.Answers Fields) :
    Pr{let words ← $ᵗ AllWords}[
      Hit bound pool first pub fits enough alpha beta outside client parameters fields
        (Function.update answers fields words)] ≤
      AdaptiveBlocks.charge (parameters fields
        (blockPrior bound pool first pub fits alpha beta outside client fields answers)) := by
  classical
  simp only [Hit, Function.update_self, blockPrior_update, blockAlternatives_update]
  exact AdaptiveBlocks.uniform_event_le _ _

/-- A separate block-query client can use this exact history-dependent
predicate. The only numeric premise bounds the explicit curve charge;
the per-cell probability estimate is derived above, not assumed. -/
theorem queried_bound {Result Output : Type} {n : Nat} (enough : 32 ≤ bound)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Word)
    (client : OracleComp (splitSpec bound) Result)
    (parameters : Fields → QueryLog (splitSpec bound) → AdaptiveBlocks.Parameters n)
    (tester : OracleComp (AdaptiveBlocks.spec Fields) Output) (queries : Nat)
    (bounded : IsTotalQueryBound tester queries) (error : ℝ≥0∞)
    (chargeBound : ∀ fields answers, AdaptiveBlocks.charge
      (parameters fields (blockPrior bound pool first pub fits alpha beta outside client fields answers)) ≤ error) :
    Pr{let answers ← $ᵗ (AdaptiveBlocks.Answers Fields)}[
      ∃ entry ∈ tableQueryLog tester answers,
        Hit bound pool first pub fits enough alpha beta outside client parameters entry.1 answers] ≤
      queries * error := by
  apply prEvent_tableQueryLog_bad_le tester queries bounded
  intro fields answers
  exact (hit_resample bound pool first pub fits enough alpha beta outside client parameters fields answers).trans
    (chargeBound fields answers)

end Canonical
end PQSBImprove.Security.PrefixCounting
