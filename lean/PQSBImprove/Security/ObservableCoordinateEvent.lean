/- Express the coordinate-window exception using only visible pre/post
observations. The predicate never inspects an unreleased canonical reply.
Its exact equivalence to the table event lets source simulation transport
it without transporting the full rejected signing history. -/
import PQSBImprove.Security.SourceErasureProbability

namespace PQSBImprove.Security.ObservableCoordinateEvent
open OracleComp OracleSpec LazyDoubleHash PostRouting RoutingCoordinatePrefix
open TypedHashChain Selection
open scoped ENNReal

section Generic
variable {Outer Value Result : Type} [DecidableEq Outer] [DecidableEq Value]

/-- Every observed access has a literal first accessing receipt. -/
theorem first_access (target : Outer) (alpha : Outer → Value)
    (routing : State Outer Value) (log : QueryLog (spec Outer Value))
    (seen : accessed target alpha routing log = true) :
    ∃ earlier query value later, log = earlier ++ ⟨query, value⟩ :: later ∧
      accessed target alpha routing earlier = false ∧
      reads target (replay alpha routing (earlier.map Sigma.fst)) query = true := by
  induction log generalizing routing with
  | nil => cases seen
  | cons entry rest ih =>
    by_cases selected : reads target routing entry.1 = true
    · exact ⟨[], entry.1, entry.2, rest, rfl, rfl, selected⟩
    · have free := Bool.eq_false_iff.mpr selected
      have tailSeen : accessed target alpha (advance alpha routing entry.1) rest = true := by
        simpa only [accessed, free, Bool.false_or] using seen
      obtain ⟨earlier, query, value, later, split, absent, current⟩ := ih _ tailSeen
      refine ⟨entry :: earlier, query, value, later, ?_, ?_, current⟩
      · rw [split]; rfl
      · simp only [accessed, free, absent, Bool.false_or]

/-- The reply of an owned read is the table coordinate at that same cut. -/
theorem observed_reply (target : Outer) (alpha : Outer → Value) (beta : Value → Value)
    (flat : Outer → Value) (client : OracleComp (spec Outer Value) Result)
    (routing : State Outer Value) (earlier later : QueryLog (spec Outer Value))
    (query : Outer ⊕ Value) (value : Value)
    (split : (RoutingPrefix.observe alpha beta flat client routing).1.2 = earlier ++ ⟨query, value⟩ :: later)
    (selected : reads target (replay alpha routing (earlier.map Sigma.fst)) query = true) :
    value = flat target := by
  induction client using OracleComp.inductionOn generalizing routing earlier with
  | pure result =>
    have impossible := congrArg List.length split
    simp only [RoutingPrefix.observe_pure, List.length_nil, List.length_append, List.length_cons] at impossible
    omega
  | query_bind head next ih =>
    rw [RoutingPrefix.observe_query] at split
    cases earlier with
    | nil =>
      have entryEq := (List.cons.inj split).1
      have queryEq := congrArg Sigma.fst entryEq
      have valueEq := congrArg (fun entry : Sigma (spec Outer Value) => entry.2) entryEq
      dsimp only at queryEq valueEq
      subst query
      change reads target routing head = true at selected
      rw [← valueEq]
      cases head with
      | inl outer => cases selected
      | inr middle =>
        have owned : routing.owner middle = some target := of_decide_eq_true selected
        simp only [response, owned]
    | cons entry rest =>
      have equal := List.cons.inj split
      have queryEq := congrArg Sigma.fst equal.1
      dsimp only at queryEq
      simp only [List.map_cons, replay, List.foldl_cons, ← queryEq] at selected
      exact ih _ _ rest equal.2 selected

end Generic

variable {Outer Before After : Type} [DecidableEq Outer]

/-- All inputs are fixed model parameters or visible execution records.
The witnessing value is the current post reply, not a hidden table lookup. -/
def Event (alpha : Outer → Middle) (initial : State Outer Middle)
    (scanLabels : Before → List (Outer ⊕ Middle)) (scanInputs : Before → List Bytes)
    (release : Before → Outer → Option Middle) (background : Outer → Option Middle)
    (inputBytes : Outer ⊕ Middle → Bytes)
    (before : (Before × QueryLog (spec Outer Middle)) × State Outer Middle)
    (postLog : QueryLog (spec Outer Middle)) : Prop :=
  let start := replay alpha before.2 (scanLabels before.1.1)
  ∃ target, background target = none ∧ accessed target alpha initial before.1.2 = false ∧
    release before.1.1 target = none ∧ ∃ earlier query value later,
      postLog = earlier ++ ⟨query, value⟩ :: later ∧
      accessed target alpha start earlier = false ∧
      reads target (replay alpha start (earlier.map Sigma.fst)) query = true ∧
      ∃ input ∈ before.1.2.map (fun entry => inputBytes entry.1) ++ scanInputs before.1.1 ++
        (earlier.map Sigma.fst ++ [query]).map inputBytes, (List.ofFn value).IsInfix input

variable (alpha : Outer → Middle) (beta : Middle → Middle)
    (pre : OracleComp (spec Outer Middle) Before) (initial : State Outer Middle)
    (scanLabels : Before → List (Outer ⊕ Middle)) (scanInputs : Before → List Bytes)
    (release : Before → Outer → Option Middle) (post : Before → OracleComp (spec Outer Middle) After)
    (background : Outer → Option Middle) (inputBytes : Outer ⊕ Middle → Bytes)

/-- The observable event and the adaptive table event agree on the actual
thin execution, without a hidden-history or good-cache hypothesis. -/
theorem event_iff (table : Outer → Middle) :
    let actual := CoordinateWindowGame.patched background table
    let before := RoutingPrefix.observe alpha beta actual pre initial
    let start := replay alpha before.2 (scanLabels before.1.1)
    let after := RoutingPrefix.observe alpha beta
      (CoordinateWindowGame.patched (release before.1.1) actual) (post before.1.1) start
    Event alpha initial scanLabels scanInputs release background inputBytes before after.1.2 ↔
      CoordinateBackground.Event alpha beta pre initial scanLabels scanInputs release post background inputBytes table := by
  dsimp only
  let actual := CoordinateWindowGame.patched background table
  let before := RoutingPrefix.observe alpha beta actual pre initial
  let start := replay alpha before.2 (scanLabels before.1.1)
  let after := RoutingPrefix.observe alpha beta
    (CoordinateWindowGame.patched (release before.1.1) actual) (post before.1.1) start
  have reply (target : Outer) (free : release before.1.1 target = none)
      (earlier later : QueryLog (spec Outer Middle)) (query : Outer ⊕ Middle) (value : Middle)
      (split : after.1.2 = earlier ++ ⟨query, value⟩ :: later)
      (selected : reads target (replay alpha start (earlier.map Sigma.fst)) query = true) :
      value = actual target := by
    have valueEq := observed_reply target alpha beta (CoordinateWindowGame.patched (release before.1.1) actual)
      (post before.1.1) start earlier later query value split selected
    simpa only [CoordinateWindowGame.patched, free, Option.getD_none] using valueEq
  constructor
  · rintro ⟨target, backgroundFresh, preFresh, releaseFresh, earlier, query, value, later,
      split, absent, selected, input, member, embedded⟩
    refine ⟨target, backgroundFresh, preFresh, releaseFresh, ?_, input, ?_, ?_⟩
    · change accessed target alpha start after.1.2 = true
      rw [split]
      exact CoordinateReadReceipt.accessed_at_split target alpha start earlier later query value selected
    · change input ∈ before.1.2.map (fun entry => inputBytes entry.1) ++ scanInputs before.1.1 ++
        (through target alpha start after.1.2).map inputBytes
      rw [split, through_prefix target alpha start earlier later query value absent selected]
      exact member
    · change (List.ofFn (actual target)).IsInfix input
      rw [← reply target releaseFresh earlier later query value split selected]
      exact embedded
  · rintro ⟨target, backgroundFresh, preFresh, releaseFresh, seen, input, member, embedded⟩
    obtain ⟨earlier, query, value, later, split, absent, selected⟩ := first_access target alpha start after.1.2 seen
    refine ⟨target, backgroundFresh, preFresh, releaseFresh, earlier, query, value, later,
      split, absent, selected, input, ?_, ?_⟩
    · change input ∈ before.1.2.map (fun entry => inputBytes entry.1) ++ scanInputs before.1.1 ++
        (through target alpha start after.1.2).map inputBytes at member
      rw [split, through_prefix target alpha start earlier later query value absent selected] at member
      exact member
    · rw [reply target releaseFresh earlier later query value split selected]
      exact embedded

section Source
open ByteDoubleHash Sighash Sighash.CanonicalFields CausalByteHistory
variable {bound : Nat} {Nonce : Type} [DecidableEq Nonce]
    (enough : 520 ≤ bound) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
    (firstLayer : Outside32 bound → Middle) (secondLayer : Middle → Middle)
    (contexts : Before → Context) (values : Before → Middle × Middle)
    (nonces : Before → Nonce → SourceByteBounds.Nonce) (attempted : Before → List Nonce)
    (selected : Before → Option Nonce) (words : Before → Generator.SigningWordFibers.WordBlock)
    (preClient : OracleComp (splitSpec bound) Before) (postClient : Before → OracleComp (splitSpec bound) After)

/-- The source predicate consumes only its visible phase records. -/
noncomputable def sourceEvent
    (before : (Before × QueryLog (splitSpec bound)) × State (Outside32 bound) Middle)
    (postLog : QueryLog (splitSpec bound)) : Prop :=
  Event firstLayer (state (empty (Outside32 bound) Middle))
    (SourceErasureProbability.scanLabels enough pool first pub fits outside firstLayer contexts values nonces attempted)
    (SourceCoordinateWindows.sourceInputs pool first pub fits outside firstLayer enough contexts values nonces attempted selected)
    (SourceErasureProbability.release enough pool first pub fits outside contexts values nonces selected words)
    (CanonicalBackground.cache bound pool first pub fits outside) (CausalByteHistory.inputBytes (by omega : 32 ≤ bound)) before postLog

/-- Exact interpretation of the visible source predicate. -/
theorem source_iff (answers : AdaptiveBlocks.Answers Fields) :
    let table := PrefixCounting.flat bound pool first pub fits outside answers
    let before := RoutingPrefix.observe firstLayer secondLayer table preClient (state (empty _ _))
    let labels := SourceErasureProbability.scanLabels enough pool first pub fits outside firstLayer contexts values nonces attempted before.1.1
    let after := RoutingPrefix.observe firstLayer secondLayer
      (CoordinateWindowGame.patched
        (SourceErasureProbability.release enough pool first pub fits outside contexts values nonces selected words before.1.1) table)
      (postClient before.1.1) (replay firstLayer before.2 labels)
    sourceEvent enough pool first pub fits outside firstLayer contexts values nonces attempted selected words before after.1.2 ↔
      CoordinateBackground.Event firstLayer secondLayer preClient (state (empty (Outside32 bound) Middle))
        (SourceErasureProbability.scanLabels enough pool first pub fits outside firstLayer contexts values nonces attempted)
        (SourceCoordinateWindows.sourceInputs pool first pub fits outside firstLayer enough contexts values nonces attempted selected)
        (SourceErasureProbability.release enough pool first pub fits outside contexts values nonces selected words) postClient
        (CanonicalBackground.cache bound pool first pub fits outside) (CausalByteHistory.inputBytes (by omega : 32 ≤ bound)) table := by
  simpa only [sourceEvent, CanonicalBackground.overwrite_outside] using event_iff firstLayer secondLayer preClient
    (state (empty (Outside32 bound) Middle))
    (SourceErasureProbability.scanLabels enough pool first pub fits outside firstLayer contexts values nonces attempted)
    (SourceCoordinateWindows.sourceInputs pool first pub fits outside firstLayer enough contexts values nonces attempted selected)
    (SourceErasureProbability.release enough pool first pub fits outside contexts values nonces selected words) postClient
    (CanonicalBackground.cache bound pool first pub fits outside) (CausalByteHistory.inputBytes (by omega : 32 ≤ bound))
    (PrefixCounting.flat bound pool first pub fits outside answers)

/-- The source-visible exception has the same finite raw-window charge.
No full hidden signing history is an input to the charged predicate. -/
theorem source_probability_bound (attemptLimit preQueries postQueries : Nat)
    (attemptBound : ∀ before, (attempted before).length ≤ attemptLimit)
    (preBound : IsTotalQueryBound preClient preQueries)
    (postBound : ∀ before, IsTotalQueryBound (postClient before) postQueries) :
    Pr{let answers ← $ᵗ (AdaptiveBlocks.Answers Fields)}[
      let table := PrefixCounting.flat bound pool first pub fits outside answers
      let before := RoutingPrefix.observe firstLayer secondLayer table preClient (state (empty _ _))
      let labels := SourceErasureProbability.scanLabels enough pool first pub fits outside firstLayer contexts values nonces attempted before.1.1
      let after := RoutingPrefix.observe firstLayer secondLayer
        (CoordinateWindowGame.patched
          (SourceErasureProbability.release enough pool first pub fits outside contexts values nonces selected words before.1.1) table)
        (postClient before.1.1) (replay firstLayer before.2 labels)
      sourceEvent enough pool first pub fits outside firstLayer contexts values nonces attempted selected words before after.1.2] ≤
      ((preQueries + postQueries : Nat) : ℝ≥0∞) *
        ((((20 * attemptLimit + (preQueries + postQueries)) * (bound + 1 - 32) : Nat) : ℝ≥0∞) / (2 : ℝ≥0∞)^256) := by
  rw [prEvent_congr _ _ _ (source_iff enough pool first pub fits outside firstLayer secondLayer contexts values nonces attempted selected words preClient postClient)]
  exact SourceCoordinateWindows.source_bound pool first pub fits outside firstLayer secondLayer preClient
    (state (empty (Outside32 bound) Middle))
    (SourceErasureProbability.scanLabels enough pool first pub fits outside firstLayer contexts values nonces attempted)
    (SourceErasureProbability.release enough pool first pub fits outside contexts values nonces selected words) postClient
    enough contexts values nonces attempted selected attemptLimit preQueries postQueries attemptBound preBound postBound

end Source
end PQSBImprove.Security.ObservableCoordinateEvent
