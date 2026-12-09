/- Concrete per-offer curve and visible-window charges. The supported
public request tree determines its actual full payload and challenge before
the independent canonical answer table is sampled. The prephase remains
adaptive inside that table experiment; its observed return is never fixed
as independent randomness. All events use the same retained/source post,
including one charged verifier and completion. -/
import PQSBImprove.Security.ReleasedSpendClassification
import PQSBImprove.Security.RecoveredOfferedRequests

set_option maxRecDepth 4096

namespace PQSBImprove.Security.OfferedRetainedProbability
open OracleComp OracleSpec Selection Segwit Sighash CanonicalFields Transaction
open TypedHashChain ByteOracleDomains ByteDoubleHash LazyDoubleHash CausalByteHistory
open Curve.DigestSampling FixedQueries Generator SigningWordFibers
open Introspection.Malleable Introspection.Script ConstructionRequests ReleasedContextHistory
open scoped ENNReal

/-- Actual supported source-tree execution supplies the complete prior
facts for the exact returned payload, not an existential replacement. -/
theorem output_facts (secrets : ProbComp (Fin 113 → Item)) (level : SourceSimulation.Level)
    (checker : (Fin 113 → Item) → WordBlock → GeneralPayload.Payload → Bool)
    (tables : Tables) (key : Key) (tree : FixedScheduleSimulation.RequestTree)
    (supported : tree ∈ support (SourceSimulation.simulator level key.2))
    (payload : GeneralPayload.Payload) (words : WordBlock)
    (returned : (SourceSimulation.construction secrets level checker).simOut (liftTable tables) key tree = some (payload, words)) :
    RecoveredOfferedRequests.Facts tables key.1 payload := by
  obtain ⟨assignment, present, family, origin⟩ := OfferedDisclosure.source_origin level key.2 tree supported
  change (tree.run (base secrets) (liftTable tables) key Requests.empty).map Prod.fst = _ at returned
  rw [origin, GeneralPayload.mapTree_run, DisclosedFibers.requestTree_run] at returned
  have equal := congrArg Prod.fst (Option.some.inj returned)
  dsimp only at equal
  have prior : RecoveredOfferedRequests.Facts tables key.1
      (GeneralPayload.embed (honestPayload secrets (liftTable tables) key assignment)) :=
    OfferedDisclosure.origin_prior secrets tables key assignment present
  exact equal ▸ prior

theorem first_supported (level : SourceSimulation.Level) : 55 + level.val ∈ [55, 56, 57, 58] := by
  have bounded := level.isLt
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  omega

/-- The literal count-one prior collapses the general adaptive disclosure
charge, including its derivable-tag union, to the exact fixed-level alpha. -/
theorem parameter_charge (references : Fin 113 → ReferenceOpening) (level : SourceSimulation.Level)
    (tables : Tables) (roots : Fin 113 → Item) (payload : GeneralPayload.Payload)
    (facts : RecoveredOfferedRequests.Facts tables roots payload) :
    AdaptiveBlocks.charge (countingParameters references (first_supported level)
      (CurveForgerBound.openingSet payload) (CurveForgerBound.tagSet payload)) =
      CurveForgerBound.alpha (SourceSimulation.lengths level) := by
  exact OfferedDisclosure.charge_one _ facts.2.1 facts.2.2.2.2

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
    (attempted : PreValue bound Before → List Nonce) (selected : PreValue bound Before → Nonce)
    (coins : UtxoSet) (candidate : Value → RawAcceptedPrefix.Candidate)
    (clients : PreValue bound Before → OracleComp (byteSpec bound) Value)

local notation "enough" => (Nat.le_trans (by decide : 520 ≤ 4000000) large)
local notation "preProgram" => ReleasedSpendClassification.split enough terminal contexts builders pre
local notation "marks" => ReleasedSpendClassification.labels enough pool (55 + level.val) pub fits alpha outside contexts nonces attempted selected
local notation "releaseLabel" => ReleasedSpendClassification.released enough pool (55 + level.val) pub fits outside contexts nonces selected

noncomputable def completed : PreValue bound Before → OracleComp (splitSpec bound) (RawAcceptedPrefix.Result bound candidate coins) :=
  fun value => compile bound (by omega : 32 ≤ bound)
    (RawAcceptedPrefix.complete large terminal pool (55 + level.val) pub pubFits coins candidate (clients value))

local notation "postProgram" => completed large level pool pub pubFits terminal coins candidate clients

theorem pre_bound (queries : Nat) (bounded : IsTotalQueryBound pre queries) :
    IsTotalQueryBound preProgram (queries + 4) := by
  apply ByteDoubleHash.compile_budget
  apply OracleScript.compile_budget
  rw [isTotalQueryBound_withQueryLog_iff]
  exact SourceSigningPrephase.enrich_bound enough contexts _ pre queries bounded

theorem post_bound (queries : Nat) (bounded : ∀ value, IsTotalQueryBound (clients value) queries)
    (value : PreValue bound Before) : IsTotalQueryBound (postProgram value) (queries + 80068) := by
  exact ByteDoubleHash.compile_budget bound (by omega) _ _
    (RawAcceptedPrefix.complete_budget large terminal pool (55 + level.val) pub pubFits coins candidate (clients value) queries (bounded value))

/-- Exactly the ReturnedHit discharged by the accepted-spend classifier,
with the actual offered payload's prior sets and original complete post. -/
noncomputable def CurveEvent (references : Fin 113 → ReferenceOpening) (payload : GeneralPayload.Payload)
    (words : WordBlock) (answers : AdaptiveBlocks.Answers Fields) : Prop :=
  RetainedScanCounting.ReturnedHit bound pool (55 + level.val) pub fits (by omega : 32 ≤ bound) alpha beta outside
    preProgram marks releaseLabel (fun prior => postProgram prior.1.1) words
    (countingParameters references (first_supported level) (CurveForgerBound.openingSet payload) (CurveForgerBound.tagSet payload)) answers

/-- The only security charge supplied here is the proved finite count.
The supported offer is fixed outside the independently sampled answer table. -/
theorem curve_bound (references : Fin 113 → ReferenceOpening)
    (secrets : ProbComp (Fin 113 → Item))
    (checker : (Fin 113 → Item) → WordBlock → GeneralPayload.Payload → Bool)
    (tables : Tables) (key : Key) (tree : FixedScheduleSimulation.RequestTree)
    (supported : tree ∈ support (SourceSimulation.simulator level key.2))
    (payload : GeneralPayload.Payload) (words : WordBlock)
    (returned : (SourceSimulation.construction secrets level checker).simOut (liftTable tables) key tree = some (payload, words))
    (preQueries postQueries : Nat) (preBound : IsTotalQueryBound pre preQueries)
    (postBound : ∀ value, IsTotalQueryBound (clients value) postQueries) :
    Pr{let answers ← $ᵗ (AdaptiveBlocks.Answers Fields)}[
      CurveEvent large level pool pub pubFits fits alpha beta outside terminal contexts builders pre nonces attempted selected coins candidate clients references payload words answers] ≤
      (3 * ((preQueries + 4 : Nat) : ℝ≥0∞) + (postQueries + 80068 : Nat)) * CurveForgerBound.alpha (SourceSimulation.lengths level) := by
  have facts := output_facts secrets level checker tables key tree supported payload words returned
  have estimate := RetainedScanCounting.joint_bound bound pool (55 + level.val) pub fits (by omega : 32 ≤ bound) alpha beta outside
    preProgram marks releaseLabel (fun prior => postProgram prior.1.1) words
    (ReleasedSpendClassification.labels_keep enough pool (55 + level.val) pub fits alpha outside contexts nonces attempted selected)
    (countingParameters references (first_supported level) (CurveForgerBound.openingSet payload) (CurveForgerBound.tagSet payload))
    (preQueries + 4) (postQueries + 80068) (pre_bound large terminal contexts builders pre preQueries preBound)
    (fun prior => post_bound large level pool pub pubFits terminal coins candidate clients postQueries postBound prior.1.1)
  unfold CurveEvent
  rw [parameter_charge references level tables key.1 payload facts] at estimate
  exact estimate


/-- The curve tester and source-window tester have the identical complete
post return, chronological raw log, and final routing state. -/
theorem after_eq (words : WordBlock) (answers : AdaptiveBlocks.Answers Fields) :
    RetainedScanCounting.after bound pool (55 + level.val) pub fits alpha beta outside
      preProgram marks releaseLabel (fun prior => postProgram prior.1.1) words answers =
    SourceVisiblePrediction.later enough pool (55 + level.val) pub fits outside alpha beta
      (fun value : PreValue bound Before => contexts value.1.1) (fun value => value.1.2)
      nonces attempted (fun value => some (selected value)) (fun _ => words) preProgram postProgram answers := by
  unfold RetainedScanCounting.after VirtualScanPrefix.after SourceVisiblePrediction.later
  have flatEq := ReleasedSpendClassification.flat_eq enough pool (55 + level.val) pub fits alpha beta outside
    terminal contexts builders pre nonces selected words answers
  change PrefixCounting.flat bound pool (55 + level.val) pub fits outside
    (VirtualScanPrefix.patched bound pool (55 + level.val) pub fits alpha beta outside preProgram releaseLabel words answers) = _ at flatEq
  rw [flatEq]
  dsimp only
  apply congrArg (RoutingPrefix.observe alpha beta _ _)
  apply congrArg (PostRouting.replay alpha _)
  exact SourceRetainedHistory.source_labels enough pool (55 + level.val) pub fits alpha outside
    (contexts (VirtualScanPrefix.before bound pool (55 + level.val) pub fits alpha beta outside preProgram answers).1.1.1.1)
    (VirtualScanPrefix.before bound pool (55 + level.val) pub fits alpha beta outside preProgram answers).1.1.1.2
    (nonces (VirtualScanPrefix.before bound pool (55 + level.val) pub fits alpha beta outside preProgram answers).1.1)
    (attempted (VirtualScanPrefix.before bound pool (55 + level.val) pub fits alpha beta outside preProgram answers).1.1)
    (some (selected (VirtualScanPrefix.before bound pool (55 + level.val) pub fits alpha beta outside preProgram answers).1.1))

/-- Only the visible prior and the actual complete post log enter the
window event. The source scan's hidden rejected replies are not inputs. -/
noncomputable def WindowEvent (words : WordBlock) (answers : AdaptiveBlocks.Answers Fields) : Prop :=
  ObservableCoordinateEvent.sourceEvent enough pool (55 + level.val) pub fits outside alpha
    (fun value : PreValue bound Before => contexts value.1.1) (fun value => value.1.2)
    nonces attempted (fun value => some (selected value)) (fun _ => words)
    (VirtualScanPrefix.before bound pool (55 + level.val) pub fits alpha beta outside preProgram answers)
    (RetainedScanCounting.after bound pool (55 + level.val) pub fits alpha beta outside
      preProgram marks releaseLabel (fun prior => postProgram prior.1.1) words answers).1.2

noncomputable def windowCharge (bound attempts preQueries postQueries : Nat) : ℝ≥0∞ :=
  (((preQueries + 4) + (postQueries + 80068) : Nat) : ℝ≥0∞) *
    ((((20 * attempts + ((preQueries + 4) + (postQueries + 80068))) * (bound + 1 - 32) : Nat) : ℝ≥0∞) /
      (2 : ℝ≥0∞)^256)

theorem window_bound (words : WordBlock) (attemptLimit preQueries postQueries : Nat)
    (attemptBound : ∀ value, (attempted value).length ≤ attemptLimit)
    (preBound : IsTotalQueryBound pre preQueries)
    (postBound : ∀ value, IsTotalQueryBound (clients value) postQueries) :
    Pr{let answers ← $ᵗ (AdaptiveBlocks.Answers Fields)}[
      WindowEvent large level pool pub pubFits fits alpha beta outside terminal contexts builders pre
        nonces attempted selected coins candidate clients words answers] ≤
      windowCharge bound attemptLimit preQueries postQueries := by
  have estimate := ObservableCoordinateEvent.source_probability_bound enough pool (55 + level.val) pub fits outside alpha beta
    (fun value : PreValue bound Before => contexts value.1.1) (fun value => value.1.2)
    nonces attempted (fun value => some (selected value)) (fun _ => words) preProgram postProgram
    attemptLimit (preQueries + 4) (postQueries + 80068) attemptBound
    (pre_bound large terminal contexts builders pre preQueries preBound)
    (post_bound large level pool pub pubFits terminal coins candidate clients postQueries postBound)
  have same (answers : AdaptiveBlocks.Answers Fields) :
      WindowEvent large level pool pub pubFits fits alpha beta outside terminal contexts builders pre
        nonces attempted selected coins candidate clients words answers ↔
      ObservableCoordinateEvent.sourceEvent enough pool (55 + level.val) pub fits outside alpha
        (fun value : PreValue bound Before => contexts value.1.1) (fun value => value.1.2)
        nonces attempted (fun value => some (selected value)) (fun _ => words)
        (SourceVisiblePrediction.prior pool (55 + level.val) pub fits outside alpha beta preProgram answers)
        (SourceVisiblePrediction.later enough pool (55 + level.val) pub fits outside alpha beta
          (fun value : PreValue bound Before => contexts value.1.1) (fun value => value.1.2)
          nonces attempted (fun value => some (selected value)) (fun _ => words) preProgram postProgram answers).1.2 := by
    unfold WindowEvent
    rw [after_eq large level pool pub pubFits fits alpha beta outside terminal contexts builders pre
      nonces attempted selected coins candidate clients words answers]
    rfl
  rw [prEvent_congr _ _ _ same]
  exact estimate

/-- The concrete two exceptional events are bounded together in one
answer-table experiment. No independence between these events is used. -/
theorem cell_bound (references : Fin 113 → ReferenceOpening)
    (secrets : ProbComp (Fin 113 → Item))
    (checker : (Fin 113 → Item) → WordBlock → GeneralPayload.Payload → Bool)
    (tables : Tables) (key : Key) (tree : FixedScheduleSimulation.RequestTree)
    (supported : tree ∈ support (SourceSimulation.simulator level key.2))
    (payload : GeneralPayload.Payload) (words : WordBlock)
    (returned : (SourceSimulation.construction secrets level checker).simOut (liftTable tables) key tree = some (payload, words))
    (attemptLimit preQueries postQueries : Nat)
    (attemptBound : ∀ value, (attempted value).length ≤ attemptLimit)
    (preBound : IsTotalQueryBound pre preQueries)
    (postBound : ∀ value, IsTotalQueryBound (clients value) postQueries) :
    Pr{let answers ← $ᵗ (AdaptiveBlocks.Answers Fields)}[
      CurveEvent large level pool pub pubFits fits alpha beta outside terminal contexts builders pre
        nonces attempted selected coins candidate clients references payload words answers ∨
      WindowEvent large level pool pub pubFits fits alpha beta outside terminal contexts builders pre
        nonces attempted selected coins candidate clients words answers] ≤
      (3 * ((preQueries + 4 : Nat) : ℝ≥0∞) + (postQueries + 80068 : Nat)) * CurveForgerBound.alpha (SourceSimulation.lengths level) +
        windowCharge bound attemptLimit preQueries postQueries := by
  exact (prEvent_or_le _ _ _).trans (add_le_add
    (curve_bound large level pool pub pubFits fits alpha beta outside terminal contexts builders pre nonces attempted selected
      coins candidate clients references secrets checker tables key tree supported payload words returned preQueries postQueries preBound postBound)
    (window_bound large level pool pub pubFits fits alpha beta outside terminal contexts builders pre nonces attempted selected
      coins candidate clients words attemptLimit preQueries postQueries attemptBound preBound postBound))

end PQSBImprove.Security.OfferedRetainedProbability
