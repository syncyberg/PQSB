/- The actual offered accepted-spend classifier and the finite per-offer
probability bound use exactly the same completed post and two bad events.
The offer remains fixed outside the independently sampled answer table;
the original prephase remains adaptive inside that table experiment. -/
import PQSBImprove.Security.OfferedFreshClassification

namespace PQSBImprove.Security.OfferedFreshEvents
open OracleComp OracleSpec Selection Segwit Sighash CanonicalFields Transaction
open TypedHashChain ByteOracleDomains ByteDoubleHash LazyDoubleHash CausalByteHistory
open Generator SigningWordFibers Introspection.Malleable Introspection.Script ConstructionRequests ReleasedContextHistory
open scoped ENNReal

variable {bound count : Nat} {Before Value : Type}
    (large : 4000000 ≤ bound) (level : SourceSimulation.Level)
    (pool : Bytecode.CommitmentPool) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (fits : blockBound pool (55 + level.val) pub ≤ bound)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle)
    (outside : CanonicalBlocks.Other bound pool (55 + level.val) pub fits → Curve.DigestSampling.Word)
    (terminal : Input bound → Terminal) (contexts : Before → Context)
    (builders : ∀ before, GeneratedSourceExecution.Builder (contexts before))
    (pre : OracleComp (SharedBaseQueries.RawSpec bound) Before)
    (nonces : Fin count → SourceByteBounds.Nonce)
    (publicPost : SourceExecution.Prior bound Before → SourceExecution.Release count GeneralPayload.Payload →
      OracleComp (SharedBaseQueries.RawSpec bound) Value)
    (coins : UtxoSet) (raw : Value → Bytes) (index : Value → Nat)
    (selected : Fin count) (payload : GeneralPayload.Payload) (words : WordBlock)

local notation "candidate" => (fun value => RawAcceptedPrefix.Candidate.mk (raw value) (index value))
local notation "clients" => (fun preceding => OracleScript.compile terminal (publicPost preceding (some (selected, payload, words))))
local notation "attempted" => (fun _ : PreValue bound Before => OfferedRetainedAverage.positions selected)
local notation "selectedAt" => (fun _ : PreValue bound Before => selected)
local notation "nonceAt" => (fun _ : PreValue bound Before => nonces)

/-- Both paths append the identical verifier and completion exactly once. -/
theorem completed_eq :
    OfferedFreshClassification.completed large pool (55 + level.val) pub pubFits terminal publicPost coins raw index selected payload words =
      OfferedRetainedProbability.completed large level pool pub pubFits terminal coins candidate clients := rfl

/-- The classifier's counted branch is the actual per-offer curve event. -/
theorem counted_iff (references : Fin 113 → ReferenceOpening) (answers : AdaptiveBlocks.Answers Fields) :
    OfferedFreshClassification.Counted large pool (55 + level.val) pub pubFits fits alpha beta outside terminal contexts builders pre
      nonces publicPost coins raw index answers selected payload words references (OfferedRetainedProbability.first_supported level)
      (CurveForgerBound.openingSet payload) (CurveForgerBound.tagSet payload) ↔
    OfferedRetainedProbability.CurveEvent large level pool pub pubFits fits alpha beta outside terminal contexts builders pre
      nonceAt attempted selectedAt coins candidate clients references payload words answers := Iff.rfl

/-- The visible exception uses that same complete post log, not another
run or an independent window experiment. -/
theorem window_iff (answers : AdaptiveBlocks.Answers Fields) :
    OfferedFreshClassification.Window large pool (55 + level.val) pub pubFits fits alpha beta outside terminal contexts builders pre
      nonces publicPost coins raw index answers selected payload words ↔
    OfferedRetainedProbability.WindowEvent large level pool pub pubFits fits alpha beta outside terminal contexts builders pre
      nonceAt attempted selectedAt coins candidate clients words answers := by
  unfold OfferedRetainedProbability.WindowEvent
  rw [OfferedRetainedProbability.after_eq large level pool pub pubFits fits alpha beta outside terminal contexts builders pre
    nonceAt attempted selectedAt coins candidate clients words answers]
  rfl

/-- A concrete supported offer bounds the exact two branches returned by
actual accepted-spend classification. No event implication is a premise. -/
theorem probability_bound (references : Fin 113 → ReferenceOpening)
    (secrets : ProbComp (Fin 113 → Item))
    (checker : (Fin 113 → Item) → WordBlock → GeneralPayload.Payload → Bool)
    (tables : Tables) (key : Key) (tree : FixedScheduleSimulation.RequestTree)
    (supported : tree ∈ support (SourceSimulation.simulator level key.2))
    (returned : (SourceSimulation.construction secrets level checker).simOut (liftTable tables) key tree = some (payload, words))
    (preQueries postQueries : Nat) (preBound : IsTotalQueryBound pre preQueries)
    (postBound : ∀ preceding release, IsTotalQueryBound (publicPost preceding release) postQueries) :
    Pr{let answers ← $ᵗ (AdaptiveBlocks.Answers Fields)}[
      OfferedFreshClassification.Window large pool (55 + level.val) pub pubFits fits alpha beta outside terminal contexts builders pre
        nonces publicPost coins raw index answers selected payload words ∨
      OfferedFreshClassification.Counted large pool (55 + level.val) pub pubFits fits alpha beta outside terminal contexts builders pre
        nonces publicPost coins raw index answers selected payload words references (OfferedRetainedProbability.first_supported level)
        (CurveForgerBound.openingSet payload) (CurveForgerBound.tagSet payload)] ≤
      (3 * ((preQueries + 4 : Nat) : ℝ≥0∞) + (postQueries + 80068 : Nat)) * CurveForgerBound.alpha (SourceSimulation.lengths level) +
        OfferedRetainedProbability.windowCharge bound count preQueries postQueries := by
  have comparison := OfferedRetainedProbability.cell_bound large level pool pub pubFits fits alpha beta outside terminal contexts builders pre
    nonceAt attempted selectedAt coins candidate clients references secrets checker tables key tree supported payload words returned
    count preQueries postQueries (fun _ => OfferedRetainedAverage.positions_bound selected) preBound
    (fun preceding => OracleScript.compile_budget terminal _ _ (postBound preceding (some (selected, payload, words))))
  refine le_trans (le_of_eq (prEvent_congr _ _ _ (fun answers => ?_))) comparison
  rw [window_iff large level pool pub pubFits fits alpha beta outside terminal contexts builders pre nonces publicPost coins raw index selected payload words answers,
    counted_iff large level pool pub pubFits fits alpha beta outside terminal contexts builders pre nonces publicPost coins raw index selected payload words references answers]
  exact or_comm

end PQSBImprove.Security.OfferedFreshEvents
