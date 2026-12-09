/- Average the concrete retained curve/window event over the literal public
request-tree offer. The offer and its actual returned payload/full challenge
are sampled before the canonical answer table. The adaptive prephase stays
inside that latter experiment, and post clients may depend on the full offer.
The generated specialization retains the original joint setup distribution. -/
import PQSBImprove.Security.OfferedRetainedProbability
import PQSBImprove.Security.GeneratedSourceAverage

namespace PQSBImprove.Security.OfferedRetainedAverage
open OracleComp OracleSpec Selection Segwit Sighash CanonicalFields Transaction
open TypedHashChain ByteOracleDomains ByteDoubleHash LazyDoubleHash CausalByteHistory
open Curve.DigestSampling FixedQueries Generator SigningWordFibers
open Introspection.Malleable Introspection.Script ConstructionRequests ReleasedContextHistory FirstSuccess
open OfferedRetainedProbability
open scoped ENNReal

variable {bound : Nat} {Before Value Nonce : Type} [DecidableEq Nonce]
    (large : 4000000 ≤ bound) (level : SourceSimulation.Level)
    (pool : Bytecode.CommitmentPool) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (fits : blockBound pool (55 + level.val) pub ≤ bound)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle)
    (outside : CanonicalBlocks.Other bound pool (55 + level.val) pub fits → Word)
    (terminal : Input bound → Terminal)
    (contexts : Before → Context) (builders : ∀ value, GeneratedSourceExecution.Builder (contexts value))
    (pre : OracleComp (SharedBaseQueries.RawSpec bound) Before)
    (nonces : PreValue bound Before → Nonce → SourceByteBounds.Nonce)
    (attempted : Nonce → PreValue bound Before → List Nonce)
    (coins : UtxoSet) (candidate : Value → RawAcceptedPrefix.Candidate)
    (clients : Nonce → GeneralPayload.Payload → WordBlock → PreValue bound Before → OracleComp (byteSpec bound) Value)
    (references : Fin 113 → ReferenceOpening)

/-- The full actual offer is retained, including its selected schedule index.
Both exceptional predicates use one and the same complete post execution. -/
noncomputable def event (released : Nonce × GeneralPayload.Payload × WordBlock)
    (answers : AdaptiveBlocks.Answers Fields) : Prop :=
  CurveEvent large level pool pub pubFits fits alpha beta outside terminal contexts builders pre
    nonces (attempted released.1) (fun _ => released.1) coins candidate
    (clients released.1 released.2.1 released.2.2) references released.2.1 released.2.2 answers ∨
  WindowEvent large level pool pub pubFits fits alpha beta outside terminal contexts builders pre
    nonces (attempted released.1) (fun _ => released.1) coins candidate
    (clients released.1 released.2.1 released.2.2) released.2.2 answers

variable (secrets : ProbComp (Fin 113 → Item))
    (checker : (Fin 113 → Item) → WordBlock → GeneralPayload.Payload → Bool)
    (tables : Tables) (key : Key) (schedule : List Nonce)

/-- The literal public sampler is outside the independent answers draw.
No prephase return or chosen transaction is sampled independently. -/
noncomputable def experiment : ProbComp Prop := do
  let choice ← FixedScheduleSimulation.simulator level schedule key.2
  let answers ← $ᵗ (AdaptiveBlocks.Answers Fields)
  pure (Picked (fun released => event large level pool pub pubFits fits alpha beta outside terminal contexts builders
    pre nonces attempted coins candidate clients references released answers)
    (GeometricRequests.execute ((SourceSimulation.construction secrets level checker).simOut (liftTable tables) key) choice))

noncomputable def charge (bound : Nat) (level : SourceSimulation.Level) (attemptLimit preQueries postQueries : Nat) : ℝ≥0∞ :=
  (3 * ((preQueries + 4 : Nat) : ℝ≥0∞) + (postQueries + 80068 : Nat)) * CurveForgerBound.alpha (SourceSimulation.lengths level) +
    windowCharge bound attemptLimit preQueries postQueries

/-- Actual support and actual partial request execution supply the prior
facts in every successful offer. Missing offers contribute zero. -/
theorem average_bound (attemptLimit preQueries postQueries : Nat)
    (attemptBound : ∀ nonce value, (attempted nonce value).length ≤ attemptLimit)
    (preBound : IsTotalQueryBound pre preQueries)
    (postBound : ∀ nonce payload words value, IsTotalQueryBound (clients nonce payload words value) postQueries) :
    prEvent (experiment large level pool pub pubFits fits alpha beta outside terminal contexts builders pre nonces attempted
      coins candidate clients references secrets checker tables key schedule) ≤ charge bound level attemptLimit preQueries postQueries := by
  unfold experiment
  apply prEvent_bind_le'
  intro choice present
  cases choice with
  | none =>
    simp only [GeometricRequests.execute, Option.bind_none, Picked, prEvent_norm, prEvent_false]
    exact zero_le
  | some pair =>
    obtain ⟨nonce, tree⟩ := pair
    have supported := GeometricRequests.offered_tree_support
      (SigningCoin.coin (SourceSimulation.lengths level)) (SourceSimulation.simulator level key.2) schedule nonce tree present
    cases returned : (SourceSimulation.construction secrets level checker).simOut (liftTable tables) key tree with
    | none =>
      simp only [GeometricRequests.execute, Option.bind_some, returned, Option.map_none, Picked, prEvent_norm, prEvent_false]
      exact zero_le
    | some output =>
      obtain ⟨payload, words⟩ := output
      have estimate := OfferedRetainedProbability.cell_bound large level pool pub pubFits fits alpha beta outside terminal contexts builders
        pre nonces (attempted nonce) (fun _ => nonce) coins candidate (clients nonce payload words) references
        secrets checker tables key tree supported payload words returned attemptLimit preQueries postQueries
        (attemptBound nonce) preBound (postBound nonce payload words)
      simpa only [GeometricRequests.execute, Option.bind_some, returned, Option.map_some, Picked, prEvent_norm, event, charge] using estimate


section Generated
variable {count : Nat} {After : Type}
    (universalFits : ∀ pool, blockBound pool (55 + level.val) pub ≤ bound)
    (publicPre : Bytecode.CommitmentPool → OracleComp (SharedBaseQueries.RawSpec bound) Before)
    (scheduleBound : count ≤ NonceSchedule.count)
    (publicPost : Bytecode.CommitmentPool → SourceExecution.Prior bound Before →
      SourceExecution.Release count GeneralPayload.Payload → OracleComp (SharedBaseQueries.RawSpec bound) After)
    (raw : After → Bytes) (index : After → Nat)

local notation "enough" => (Nat.le_trans (by decide : 520 ≤ 4000000) large)
local notation "Background" => GeneratedSourceAverage.Background large level pub universalFits

/-- The actual offered-prefix indices, retaining the accepted attempt. -/
def positions (selected : Fin count) : List (Fin count) :=
  (List.ofFn (id : Fin count → Fin count)).take (selected.val + 1)

theorem positions_bound (selected : Fin count) : (positions selected).length ≤ count := by
  exact (List.length_take_le (selected.val + 1) (List.ofFn (id : Fin count → Fin count))).trans (by omega)

/-- Public post receives the exact indexed release and the public prior;
the private 113-root loader is removed only from that prior's log. -/
def postClient (background : Background) (nonce : Fin count) (payload : GeneralPayload.Payload)
    (words : WordBlock) (prior : PreValue bound Before) : OracleComp (byteSpec bound) After :=
  OracleScript.compile background.1.2.2
    (publicPost (GeneratedSourceExecution.pool enough background.1.2.1 background.1.2.2 background.1.1.cells background.1.1.noise)
      (GeneratedSourcePrephase.publicPrior 113 prior) (some (nonce, payload, words)))

/-- This is literally the already verified one-completion physical post,
not another verifier appended after source comparison. -/
theorem completed_program (background : Background) (nonce : Fin count) (payload : GeneralPayload.Payload)
    (words : WordBlock) (prior : PreValue bound Before) :
    OfferedRetainedProbability.completed large level
      (GeneratedSourceExecution.pool enough background.1.2.1 background.1.2.2 background.1.1.cells background.1.1.noise)
      pub pubFits background.1.2.2 coins (fun value => ⟨raw value, index value⟩)
      (postClient large level pub universalFits publicPost background nonce payload words) prior =
    SourceExecution.compileTyped enough background.1.2.2
      (GeneratedCompletedSource.post large level pub pubFits publicPost coins raw index background.1.2.1 background.1.2.2
        background.1.1 prior (some (nonce, payload, words))) := by
  unfold OfferedRetainedProbability.completed SourceExecution.compileTyped GeneratedCompletedSource.post
    GeneratedPhysicalCompletion.checkedPost postClient
  rw [SourcePostCompletion.checked_compile]

/-- The actual generated loader, public pre/post, production nonce prefix,
and joint alpha/terminal-derived public key are all retained. -/
noncomputable def generated (background : Background) : ProbComp Prop :=
  experiment large level
    (GeneratedSourceExecution.pool enough background.1.2.1 background.1.2.2 background.1.1.cells background.1.1.noise)
    pub pubFits (universalFits _) background.1.2.1 background.2.1 background.2.2 background.1.2.2 contexts builders
    (GeneratedCompletedSource.pre large publicPre background.1.2.2 background.1.1)
    (fun _ => DeterministicSchedule.productionSchedule scheduleBound)
    (fun nonce _ => positions nonce) coins (fun value => ⟨raw value, index value⟩)
    (postClient large level pub universalFits publicPost background)
    (ReferenceKeys.references background.1.1.cells background.1.1.noise) secrets checker
    (HonestOracleLocality.view enough background.1.2.1 (GeneratedRecovered.terminalBytes background.1.2.2))
    (HonestOracleLocality.key enough background.1.2.1 (GeneratedRecovered.terminalBytes background.1.2.2) background.1.1.cells background.1.1.noise)
    (List.ofFn (id : Fin count → Fin count))

/-- Setup queries are charged inside the adaptive prephase. No public-key
injectivity guard is needed for either finite exceptional-event estimate. -/
theorem generated_bound (background : Background) (preQueries postQueries : Nat)
    (preBound : ∀ pool, IsTotalQueryBound (publicPre pool) preQueries)
    (postBound : ∀ pool prior released, IsTotalQueryBound (publicPost pool prior released) postQueries) :
    prEvent (generated large level pub pubFits contexts builders coins secrets checker universalFits publicPre scheduleBound publicPost raw index background) ≤
      charge bound level count (113 + preQueries) postQueries := by
  unfold generated
  apply average_bound
  · intro nonce _
    exact positions_bound nonce
  · exact GeneratedSourcePrephase.generated_bound (by omega) background.1.1.cells background.1.1.noise
      background.1.2.2 publicPre preQueries preBound
  · intro nonce payload words prior
    exact OracleScript.compile_budget background.1.2.2 _ postQueries (postBound _ _ _)

/-- Average over the original setup/alpha/terminal draw and its subsequent
independent beta/outside tables. No generated guard is conditioned on. -/
theorem joint_bound (setups : ProbComp GuardedSigning.Setup) (preQueries postQueries : Nat)
    (preBound : ∀ pool, IsTotalQueryBound (publicPre pool) preQueries)
    (postBound : ∀ pool prior released, IsTotalQueryBound (publicPost pool prior released) postQueries) :
    prEvent (GeneratedSourceAverage.backgrounds (count := count) large level pub universalFits setups >>=
      generated large level pub pubFits contexts builders coins secrets checker universalFits publicPre scheduleBound publicPost raw index) ≤
      charge bound level count (113 + preQueries) postQueries := by
  apply prEvent_bind_le'
  intro background _
  exact generated_bound large level pub pubFits contexts builders coins secrets checker universalFits publicPre scheduleBound publicPost raw index
    background preQueries postQueries preBound postBound

/-- The valid-public-pool event remains an ordinary event in the same
joint experiment, so retaining it never divides by its probability. -/
theorem guarded_joint_bound (setups : ProbComp GuardedSigning.Setup) (preQueries postQueries : Nat)
    (preBound : ∀ pool, IsTotalQueryBound (publicPre pool) preQueries)
    (postBound : ∀ pool prior released, IsTotalQueryBound (publicPost pool prior released) postQueries) :
    Pr{let background ← GeneratedSourceAverage.backgrounds (count := count) large level pub universalFits setups;
       let result ← generated large level pub pubFits contexts builders coins secrets checker universalFits publicPre scheduleBound publicPost raw index background}[
      GeneratedSetupCharge.Good enough background.1 ∧ result] ≤
      charge bound level count (113 + preQueries) postQueries := by
  apply prEvent_bind_le'
  intro background _
  refine (prEvent_mono _ _ _ (fun _ present => present.2)).trans ?_
  simpa only [prEvent_norm] using (generated_bound large level pub pubFits contexts builders coins secrets checker universalFits publicPre scheduleBound publicPost raw index
      background preQueries postQueries preBound postBound)

end Generated

end PQSBImprove.Security.OfferedRetainedAverage
