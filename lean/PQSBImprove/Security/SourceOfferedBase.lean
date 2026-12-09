/- Connect the guarded original source-offer residual to the complete
public offered program. The same supported source request draw, exact
returned payload and full request record are retained before answer-table
sampling. No inverse of the lifted request tree is needed. -/
import PQSBImprove.Security.OfferedPublicMarginal
import PQSBImprove.Security.OfferedVerifiedEvidence
import PQSBImprove.Security.GeneratedOfferedReduction
import PQSBImprove.Security.OfferedProgramAlignment
import PQSBImprove.Security.GeneratedOfferedAcceptance

noncomputable section
namespace PQSBImprove.Security.SourceOfferedBase
open OracleComp OracleSpec Selection Segwit Transaction Sighash CanonicalFields
open TypedHashChain ByteOracleDomains ByteDoubleHash LazyDoubleHash Generator
open SigningWordFibers FirstSuccess Introspection.Malleable Introspection.Script WitnessBaseReduction

/-- A supported successful offered event contains the actual original
request tree and its complete request transcript. Aborts contribute no
residual event and are not assigned an invented payload. -/
theorem selected {count : Nat} (secrets : ProbComp (Fin 113 → Item)) (level : SourceSimulation.Level)
    (checker : (Fin 113 → Item) → WordBlock → GeneralPayload.Payload → Bool)
    (oracle : UpstreamTable) (key : ConstructionRequests.Key)
    (event : Fin count → GeneralPayload.Payload → WordBlock → Prop)
    (choice : Option (Fin count × FixedScheduleSimulation.RequestTree))
    (present : choice ∈ support (FixedScheduleSimulation.simulator level (List.ofFn (id : Fin count → Fin count)) key.2))
    (occurs : Picked (fun released => event released.1 released.2.1 released.2.2)
      (GeometricRequests.execute ((SourceSimulation.construction secrets level checker).simOut oracle key) choice)) :
    ∃ position tree payload words,
      choice = some (position, tree) ∧ tree.Within 0 ∧
      tree.run (ConstructionRequests.base secrets) oracle key Requests.empty = some ((payload, words), payload.full) ∧
      event position payload words := by
  cases choice with
  | none => simp only [GeometricRequests.execute, Option.bind_none, Picked] at occurs
  | some pair =>
      obtain ⟨position, tree⟩ := pair
      have bounded := FixedScheduleSimulation.simulator_within level (List.ofFn (id : Fin count → Fin count)) key.2 position tree present
      obtain ⟨payload, words, returned⟩ := FixedScheduleSimulation.simulator_requests secrets level checker oracle key
        (List.ofFn (id : Fin count → Fin count)) position tree present
      have output : (SourceSimulation.construction secrets level checker).simOut oracle key tree = some (payload, words) := by
        simp only [Construction.simOut, returned, Option.map_some]
      simp only [GeometricRequests.execute, Option.bind_some, output, Option.map_some, Picked] at occurs
      exact ⟨position, tree, payload, words, rfl, bounded, returned, occurs⟩

/-- Tagging the physical outcome by its actual generated key does not
change its final source or good-cache condition. Raw receipts remain in the
public observation even though this event reads only result and cache. -/
theorem accepted_tagged {bound : Nat} (enough : 520 ≤ bound)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (terminal : Input bound → Terminal) (key : ByteChainSecurity.Key)
    (client : OracleComp (SharedBaseQueries.RawSpec bound) HonestRequestGame.Outcome)
    (secrets : ProbComp (Fin 113 → Item)) :
    BaseClassifierOffered.Accepted enough secrets terminal
      (GeneratedSourceComparison.rawObservation (by omega : 32 ≤ bound)
        (PrefixCounting.observation alpha beta flat
          (SourceExecution.compileTyped enough terminal ((fun result => (key, result)) <$> client)) (empty _ _))) ↔
    let result := (simulateQ (DeferredPrivateTables.answer alpha beta flat)
      (SourceExecution.compileTyped enough terminal client)).run (empty _ _)
    BaseClassifier.accepted enough secrets
      (liftFull (CompletionExecution.byteSource (by omega : 32 ≤ bound) result.2, terminal)) (key, result.1) ∧
      result.2.failed = false := by
  dsimp only
  have programMap : SourceExecution.compileTyped enough terminal ((fun result => (key, result)) <$> client) =
      (fun result => (key, result)) <$> SourceExecution.compileTyped enough terminal client := by
    simp only [SourceExecution.compileTyped, OracleScript.compile, ByteDoubleHash.compile, simulateQ_map]
  have runMap : (simulateQ (DeferredPrivateTables.answer alpha beta flat)
      (SourceExecution.compileTyped enough terminal ((fun result => (key, result)) <$> client))).run (empty _ _) =
      let result := (simulateQ (DeferredPrivateTables.answer alpha beta flat)
        (SourceExecution.compileTyped enough terminal client)).run (empty _ _)
      ((key, result.1), result.2) := by
    rw [programMap, simulateQ_map, StateT.run_map]
    rfl
  have pairEq := (SourceExecution.forget_observation alpha beta flat
    (SourceExecution.compileTyped enough terminal ((fun result => (key, result)) <$> client)) (empty _ _)).symm.trans runMap
  have resultEq := congrArg Prod.fst pairEq
  have cacheEq := congrArg Prod.snd pairEq
  dsimp only at resultEq cacheEq

  unfold BaseClassifierOffered.Accepted GeneratedSourceComparison.rawObservation
  dsimp only
  rw [resultEq, cacheEq]

variable {bound count : Nat} {Before Value : Type}
    (large : 4000000 ≤ bound) (level : SourceSimulation.Level) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (fits : ∀ pool, blockBound pool (55 + level.val) pub ≤ bound)
    (contexts : Before → Context) (builders : ∀ before, GeneratedSourceExecution.Builder (contexts before))
    (publicPre : Bytecode.CommitmentPool → OracleComp (SharedBaseQueries.RawSpec bound) Before)
    (scheduleBound : count ≤ NonceSchedule.count)
    (publicPost : Bytecode.CommitmentPool → SourceExecution.Prior bound Before →
      SourceExecution.Release count GeneralPayload.Payload → OracleComp (SharedBaseQueries.RawSpec bound) Value)
    (coins : UtxoSet) (raw : Value → Bytes) (index : Value → Nat)
    (background : GeneratedSourceAverage.Background large level pub fits)
    (answers : AdaptiveBlocks.Answers Fields)

local notation "enough" => (Nat.le_trans (by decide : 520 ≤ 4000000) large)
local notation "components" => GeneratedSourceExecution.components enough contexts builders
local notation "nonces" => DeterministicSchedule.productionSchedule scheduleBound
local notation "key" => GeneratedSourceExecution.key enough (Prod.fst (Prod.snd (Sigma.fst background))) (Prod.snd (Prod.snd (Sigma.fst background))) (GuardedSigning.Setup.cells (Prod.fst (Sigma.fst background))) (GuardedSigning.Setup.noise (Prod.fst (Sigma.fst background)))
local notation "pool" => GeneratedSourceExecution.pool enough (Prod.fst (Prod.snd (Sigma.fst background))) (Prod.snd (Prod.snd (Sigma.fst background))) (GuardedSigning.Setup.cells (Prod.fst (Sigma.fst background))) (GuardedSigning.Setup.noise (Prod.fst (Sigma.fst background)))
local notation "flat" => PrefixCounting.flat bound pool (55 + level.val) pub (fits _) (Prod.snd (Sigma.snd background)) answers
local notation "pre" => GeneratedSourcePrephase.generated (by omega : 60 ≤ bound) (GuardedSigning.Setup.cells (Prod.fst (Sigma.fst background))) (GuardedSigning.Setup.noise (Prod.fst (Sigma.fst background))) (Prod.snd (Prod.snd (Sigma.fst background))) publicPre
local notation "output" => (fun commitments prior release => CompletedWitnessBase.output large (Prod.snd (Prod.snd (Sigma.fst background))) commitments
  (55 + level.val) pub pubFits coins raw index (publicPost commitments prior release))

/-- The canonical public descriptor executes the same physical offered
program, with only its returned outcome tagged by the actual generated key.
Every loader, service, scan, preparation and post receipt is retained. -/
theorem observation (choice : Option (Fin count × FixedScheduleSimulation.RequestTree)) :
    OfferedPublicMarginal.observed large level pub pubFits fits nonces coins raw index background answers
      (OfferedPublicMarginal.descriptor large contexts builders publicPre publicPost key.2 choice) =
    GeneratedSourceComparison.rawObservation (by omega : 32 ≤ bound)
      (PrefixCounting.observation background.1.2.1 background.2.1 flat
        (SourceExecution.compileTyped enough background.1.2.2
          ((fun result => (key, result)) <$> OfferedBaseProgram.physical enough pool (55 + level.val) pub (fits _)
            contexts components pre nonces
            (fun prior release => output pool (GeneratedSourcePrephase.publicPrior 113 prior) release)
            key (choice.map (fun pair => (pair.1, FullSourceSimulation.liftTree enough pair.2))) Requests.empty))
        (empty _ _)) := by
  have coordinate := OfferedPublicMarginal.observed_coordinate large level pub pubFits fits nonces coins raw index
    (fun publicKey => OfferedPublicMarginal.descriptor large contexts builders publicPre publicPost publicKey choice) background answers
  rw [← coordinate]
  unfold GeneratedBaseSampling.observed GeneratedBaseBounds.offeredProgram
  apply congrArg (GeneratedSourceComparison.rawObservation (by omega : 32 ≤ bound))
  have sameFamily : (fun publicKey => CheckedOfferedTrees.instrumented large level pub pubFits (fun publicKey => fits (FullChallengeProgram.publicPool publicKey)) nonces coins raw index
      background.1.2.2 publicKey (OfferedPublicMarginal.descriptor large contexts builders publicPre publicPost publicKey choice)) =
      OfferedBaseProgram.family enough (55 + level.val) pub contexts components nonces publicPre output fits
        (fun _ => choice.map (fun pair => (pair.1, FullSourceSimulation.liftTree enough pair.2))) := by
    funext publicKey
    rfl
  dsimp only
  rw [sameFamily]
  exact OfferedProgramAlignment.program_observation enough (55 + level.val) pub fits contexts components publicPre nonces output
    (fun _ => choice.map (fun pair => (pair.1, FullSourceSimulation.liftTree enough pair.2)))
    background.1.2.1 background.2.1 flat background.1.2.2 background.1.1

attribute [local irreducible] OfferedBaseProgram.physical

/-- The literal guarded original source residual is an accepted outcome
of the complete public program at the same background and answer table.
All source/witness/cache premises are derived by the executed generated
prefix and the actual supported offer. -/
theorem cell (secrets : ProbComp (Fin 113 → Item))
    (checker : (Fin 113 → Item) → WordBlock → GeneralPayload.Payload → Bool)
    (choice : Option (Fin count × FixedScheduleSimulation.RequestTree))
    (present : choice ∈ support (FixedScheduleSimulation.simulator level (List.ofFn (id : Fin count → Fin count)) key.2))
    (occurs : Picked (fun released => GeneratedOfferedReduction.baseEvent large secrets level pub pubFits fits contexts builders
      publicPre scheduleBound publicPost coins raw index background released.1 released.2.1 released.2.2 answers)
      (GeometricRequests.execute ((SourceSimulation.construction secrets level checker).simOut
        (GeneratedSourceExecution.oracle enough background.1.2.1 background.1.2.2) key) choice)) :
    BaseClassifierOffered.Accepted enough secrets background.1.2.2
      (OfferedPublicMarginal.observed large level pub pubFits fits nonces coins raw index background answers
        (OfferedPublicMarginal.descriptor large contexts builders publicPre publicPost key.2 choice)) := by
  obtain ⟨position, tree, payload, words, rfl, bounded, returned, occurs⟩ := selected secrets level checker
    (GeneratedSourceExecution.oracle enough background.1.2.1 background.1.2.2) key
    (fun position payload words => GeneratedOfferedReduction.baseEvent large secrets level pub pubFits fits contexts builders
      publicPre scheduleBound publicPost coins raw index background position payload words answers)
    choice present occurs
  rw [observation large level pub pubFits fits contexts builders publicPre scheduleBound publicPost coins raw index background answers]
  simp only [Option.map_some]
  apply (accepted_tagged enough background.1.2.1 background.2.1 flat background.1.2.2 key _ secrets).mpr
  have accepted := GeneratedOfferedAcceptance.accepted large level pool pub pubFits background.1.1.cells background.1.1.noise
    background.1.2.1 background.2.1 background.1.2.2 (fits _) background.2.2 contexts builders pre nonces
    (fun prior release => publicPost pool (GeneratedSourcePrephase.publicPrior 113 prior) release)
    coins raw index answers position payload words rfl publicPre rfl secrets tree bounded returned occurs
  exact and_comm.mp accepted

end PQSBImprove.Security.SourceOfferedBase
