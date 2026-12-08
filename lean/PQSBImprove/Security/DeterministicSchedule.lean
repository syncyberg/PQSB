/- The Step 1 exchange for a fixed signing schedule. No nonce is sampled in
these experiments. The exact upstream bad-event probability is retained;
injectivity removes only repeated schedule entries, not queries to scheduled
labels before signing or to unsuccessful labels after the reply.

The production schedule corollary uses its proved sequence/locktime
injectivity. This is a reduction to an explicit exposure event, not a small
probability bound for that event and not the uniform-nonce security theorem.
A query-limited coupling for conditioned rejected challenges remains a
separate obligation. -/
import PQSBImprove.Security.ConcreteSimulation

namespace PQSBImprove.Security.DeterministicSchedule
open OracleComp OracleSpec Introspection.Script
open scoped ENNReal

variable {X V K P N S Message Nonce Challenge Payload : Type} {components rounds : Nat}
  [DecidableEq Message] [DecidableEq Nonce]

variable (construction : Construction X V K P N S components Challenge Payload)

/-- A query to any fixed signing label before the signing request. -/
def PreExposure (oracle : X → V) (table : Message × Nonce → Challenge)
    (adversary : Tree X V Message Nonce Challenge Payload) (schedule : Fin rounds → Nonce) : Prop :=
  match adversary.run oracle table with
  | .output _ _ _ => False
  | .request message _ =>
    ∃ label ∈ adversary.labels oracle table, ∃ index, label = (message, schedule index)

/-- A query after the reply to a scheduled label other than the returned
label. Exhaustion leaves every scheduled label in this event. -/
def PostExposure (oracle : X → V) (table : Message × Nonce → Challenge) (key : K)
    (adversary : Tree X V Message Nonce Challenge Payload) (schedule : Fin rounds → Nonce)
    (challenges : Fin rounds → Challenge) : Prop :=
  match adversary.run oracle table with
  | .output _ _ _ => False
  | .request message next =>
    let result := construction.rounds oracle key (List.ofFn fun index => (schedule index, challenges index))
    ∃ label ∈ (next (pub result)).labels oracle (patch table message result),
      (∃ index, label = (message, schedule index)) ∧
        ∀ nonce payload challenge, result = some (nonce, payload, challenge) → label ≠ (message, nonce)

theorem bad_iff_exposure (oracle : X → V) (table : Message × Nonce → Challenge) (key : K)
    (adversary : Tree X V Message Nonce Challenge Payload) (schedule : Fin rounds → Nonce)
    (distinct : Function.Injective schedule) (challenges : Fin rounds → Challenge) :
    construction.bad oracle table key adversary schedule challenges ↔
      PreExposure oracle table adversary schedule ∨
        PostExposure construction oracle table key adversary schedule challenges := by
  cases run : adversary.run oracle table <;>
    simp only [Construction.bad, PreExposure, PostExposure, run, distinct, not_true_eq_false,
      false_or]

omit [DecidableEq Nonce] in
/-- A successful schedule entry cannot be one whose one-round search
failed. This uses only the returned nonce and schedule injectivity. -/
theorem rejected_nonce_ne_returned (oracle : X → V) (key : K)
    (schedule : Fin rounds → Nonce) (distinct : Function.Injective schedule)
    (challenges : Fin rounds → Challenge) (index : Fin rounds)
    (rejected : construction.search oracle key (challenges index) = none)
    (nonce : Nonce) (payload : Payload) (challenge : Challenge)
    (returned : construction.rounds oracle key
      (List.ofFn fun position => (schedule position, challenges position)) = some (nonce, payload, challenge)) :
    schedule index ≠ nonce := by
  intro same
  obtain ⟨position, atPosition⟩ := List.mem_ofFn.mp
    (construction.rounds_mem oracle key _ nonce payload challenge returned)
  have positionEq : position = index := distinct ((congrArg Prod.fst atPosition).trans same.symm)
  subst position
  have challengeEq : challenges index = challenge := congrArg Prod.snd atPosition
  have found := construction.rounds_search oracle key _ nonce payload challenge returned
  rw [← challengeEq, rejected] at found
  cases found

/-- Any queried failed scheduled attempt contributes to the exact post
exposure event, even if all attempts were exhausted. The failure predicate
concerns that attempt's actual ideal challenge; no guessing assumption is
substituted for this deterministic fact. -/
theorem rejected_postquery (oracle : X → V) (table : Message × Nonce → Challenge) (key : K)
    (adversary : Tree X V Message Nonce Challenge Payload) (schedule : Fin rounds → Nonce)
    (distinct : Function.Injective schedule) (challenges : Fin rounds → Challenge)
    (message : Message)
    (next : Option (Nonce × Payload) → Strategy X V (Message × Nonce) Challenge (Message × Nonce × Payload))
    (requested : adversary.run oracle table = .request message next) (index : Fin rounds)
    (rejected : construction.search oracle key (challenges index) = none)
    (queried : (message, schedule index) ∈
      (next (pub (construction.rounds oracle key
        (List.ofFn fun position => (schedule position, challenges position))))).labels oracle
      (patch table message (construction.rounds oracle key
        (List.ofFn fun position => (schedule position, challenges position))))) :
    PostExposure construction oracle table key adversary schedule challenges := by
  simp only [PostExposure, requested]
  refine ⟨(message, schedule index), queried, ⟨index, rfl⟩, ?_⟩
  intro nonce payload challenge returned same
  exact rejected_nonce_ne_returned construction oracle key schedule distinct challenges index
    rejected nonce payload challenge returned (congrArg Prod.snd same)

theorem rejected_postquery_bad (oracle : X → V) (table : Message × Nonce → Challenge) (key : K)
    (adversary : Tree X V Message Nonce Challenge Payload) (schedule : Fin rounds → Nonce)
    (distinct : Function.Injective schedule) (challenges : Fin rounds → Challenge)
    (message : Message)
    (next : Option (Nonce × Payload) → Strategy X V (Message × Nonce) Challenge (Message × Nonce × Payload))
    (requested : adversary.run oracle table = .request message next) (index : Fin rounds)
    (rejected : construction.search oracle key (challenges index) = none)
    (queried : (message, schedule index) ∈
      (next (pub (construction.rounds oracle key
        (List.ofFn fun position => (schedule position, challenges position))))).labels oracle
      (patch table message (construction.rounds oracle key
        (List.ofFn fun position => (schedule position, challenges position))))) :
    construction.bad oracle table key adversary schedule challenges :=
  (bad_iff_exposure construction oracle table key adversary schedule distinct challenges).mpr
    (Or.inr (rejected_postquery construction oracle table key adversary schedule distinct challenges
      message next requested index rejected queried))

section Probability
variable [Fintype Message] [Fintype Nonce] [SampleableType Challenge]

/-- The exchange is measure preserving for every fixed schedule. No
injectivity or freshness probability is needed for this exact reduction;
all failed coupling conditions remain in the explicit bad event. -/
theorem step1_exact (oracle : X → V) (key : K)
    (adversary : Tree X V Message Nonce Challenge Payload) (schedule : Fin rounds → Nonce) :
    Pr{let table ← $ᵗ (Message × Nonce → Challenge)}[construction.wins oracle table key schedule adversary] ≤
      Pr{let table ← $ᵗ (Message × Nonce → Challenge); let challenges ← $ᵗ (Fin rounds → Challenge)}[
        construction.idealWin oracle table key adversary
          (construction.rounds oracle key (List.ofFn fun index => (schedule index, challenges index)))] +
      Pr{let table ← $ᵗ (Message × Nonce → Challenge); let challenges ← $ᵗ (Fin rounds → Challenge)}[
        construction.bad oracle table key adversary schedule challenges] := by
  calc
    _ = Pr{let table ← $ᵗ (Message × Nonce → Challenge); let challenges ← $ᵗ (Fin rounds → Challenge)}[
          construction.wins oracle (exchange oracle adversary schedule (table, challenges)).1 key schedule adversary] := by
      have bijective : Function.Bijective (Function.uncurry fun (table : Message × Nonce → Challenge)
          (challenges : Fin rounds → Challenge) => exchange oracle adversary schedule (table, challenges)) :=
        exchange_bijective oracle adversary schedule
      rw [← SampleableType.prEvent_uniformSample_fst (β := Fin rounds → Challenge)
        (fun table => construction.wins oracle table key schedule adversary)]
      exact (SampleableType.prEvent_uniformSample_pair_of_bijective bijective
        (fun pair => construction.wins oracle pair.1 key schedule adversary)).symm
    _ ≤ Pr{let table ← $ᵗ (Message × Nonce → Challenge); let challenges ← $ᵗ (Fin rounds → Challenge)}[
          construction.idealWin oracle table key adversary
            (construction.rounds oracle key (List.ofFn fun index => (schedule index, challenges index))) ∨
          construction.bad oracle table key adversary schedule challenges] :=
      prEvent_bind_mono' _ _ _ fun table _ => prEvent_mono _ _ _ fun challenges won =>
        construction.wins_exchange oracle key adversary schedule table challenges won
    _ ≤ _ := by
      have bound := prEvent_or_le
        (do
          let table ← $ᵗ (Message × Nonce → Challenge)
          let challenges ← $ᵗ (Fin rounds → Challenge)
          pure (table, challenges) : ProbComp _)
        (fun pair => construction.idealWin oracle pair.1 key adversary
          (construction.rounds oracle key (List.ofFn fun index => (schedule index, pair.2 index))))
        (fun pair => construction.bad oracle pair.1 key adversary schedule pair.2)
      simpa only [prEvent_norm] using bound

/-- For an injective fixed schedule, the remaining error is exactly the
union of pre-request and non-returned post-request label exposures. -/
theorem step1_exposure (oracle : X → V) (key : K)
    (adversary : Tree X V Message Nonce Challenge Payload) (schedule : Fin rounds → Nonce)
    (distinct : Function.Injective schedule) :
    Pr{let table ← $ᵗ (Message × Nonce → Challenge)}[construction.wins oracle table key schedule adversary] ≤
      Pr{let table ← $ᵗ (Message × Nonce → Challenge); let challenges ← $ᵗ (Fin rounds → Challenge)}[
        construction.idealWin oracle table key adversary
          (construction.rounds oracle key (List.ofFn fun index => (schedule index, challenges index)))] +
      Pr{let table ← $ᵗ (Message × Nonce → Challenge); let challenges ← $ᵗ (Fin rounds → Challenge)}[
        PreExposure oracle table adversary schedule ∨
          PostExposure construction oracle table key adversary schedule challenges] := by
  have eventEq :
      Pr{let table ← $ᵗ (Message × Nonce → Challenge); let challenges ← $ᵗ (Fin rounds → Challenge)}[
        construction.bad oracle table key adversary schedule challenges] =
      Pr{let table ← $ᵗ (Message × Nonce → Challenge); let challenges ← $ᵗ (Fin rounds → Challenge)}[
        PreExposure oracle table adversary schedule ∨
          PostExposure construction oracle table key adversary schedule challenges] := by
    apply prEvent_bind_congr'
    intro table
    exact prEvent_congr _ _ _ fun challenges =>
      bad_iff_exposure construction oracle table key adversary schedule distinct challenges
  rw [← eventEq]
  exact step1_exact construction oracle key adversary schedule

end Probability

/-- The exact prefix of the pinned sequence/locktime nested enumeration. -/
def productionSchedule {count : Nat} (bounded : count ≤ Sighash.NonceSchedule.count)
    (index : Fin count) : UInt32 × UInt32 :=
  let attempt : Sighash.NonceSchedule.Attempt := ⟨index.val, index.isLt.trans_le bounded⟩
  (Sighash.NonceSchedule.sequence attempt, Sighash.NonceSchedule.locktime attempt)

theorem productionSchedule_injective {count : Nat} (bounded : count ≤ Sighash.NonceSchedule.count) :
    Function.Injective (productionSchedule bounded) := by
  intro first second same
  have indices := Sighash.NonceSchedule.nonce_injective same
  exact Fin.ext (congrArg (fun index : Sighash.NonceSchedule.Attempt => index.val) indices)

/-- Actual guarded source search and the complete arbitrary-forgery curve
checker, now with the production fixed nonce vector. The explicit exposure
term is the obligation left by this reduction. -/
theorem production_step1 {Message : Type} [Fintype Message] [DecidableEq Message]
    (secrets : ProbComp (Fin 113 → TypedHashChain.Item)) (level : SourceSimulation.Level)
    (oracle : TypedHashChain.UpstreamTable) (key : ConstructionRequests.Key)
    (adversary : Tree TypedHashChain.UpstreamInput TypedHashChain.Item Message
      (UInt32 × UInt32) FixedQueries.Table GeneralPayload.Payload)
    {count : Nat} (bounded : count ≤ Sighash.NonceSchedule.count) :
    let construction := CurveForgerBound.construction secrets level
    let schedule := productionSchedule bounded
    Pr{let table ← $ᵗ (Message × (UInt32 × UInt32) → FixedQueries.Table)}[
      construction.wins oracle table key schedule adversary] ≤
      Pr{let table ← $ᵗ (Message × (UInt32 × UInt32) → FixedQueries.Table); let challenges ← $ᵗ (Fin count → FixedQueries.Table)}[
        construction.idealWin oracle table key adversary
          (construction.rounds oracle key (List.ofFn fun index => (schedule index, challenges index)))] +
      Pr{let table ← $ᵗ (Message × (UInt32 × UInt32) → FixedQueries.Table); let challenges ← $ᵗ (Fin count → FixedQueries.Table)}[
        PreExposure oracle table adversary schedule ∨
          PostExposure construction oracle table key adversary schedule challenges] :=
  step1_exposure (CurveForgerBound.construction secrets level) oracle key adversary
    (productionSchedule bounded) (productionSchedule_injective bounded)

end PQSBImprove.Security.DeterministicSchedule
