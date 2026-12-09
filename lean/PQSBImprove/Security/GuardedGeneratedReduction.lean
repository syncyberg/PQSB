/- The guarded public suffix changes only the original raw-oracle loss.
The literal generated loader, physical nonce scan, actual caller return and
full logical completion are retained before setup and table averaging. -/
import PQSBImprove.Security.GuardedRawReduction
import PQSBImprove.Security.GeneratedPhysicalTables
import PQSBImprove.Security.GeneratedPhysicalNovelty

noncomputable section
namespace PQSBImprove.Security.GuardedGeneratedReduction
open OracleComp OracleSpec Selection Segwit Transaction Sighash CanonicalFields
open TypedHashChain ByteDoubleHash ByteOracleDomains LazyDoubleHash
open scoped ENNReal

variable {bound count : Nat} {Before After : Type}
    (large : 4000000 ≤ bound) (level : SourceSimulation.Level) (pub : Bytes)
    (fits : ∀ pool, blockBound pool (55 + level.val) pub ≤ bound)
    (contexts : Before → Context) (components : ∀ before, FullChallengeProgram.ComponentFits bound (contexts before))
    (publicPre : Bytecode.CommitmentPool → OracleComp (SharedBaseQueries.RawSpec bound) Before)
    (nonces : Fin count → SourceByteBounds.Nonce)
    (publicPost : Bytecode.CommitmentPool → SourceExecution.Prior bound Before →
      SourceExecution.Release count GeneralPayload.Payload → OracleComp (SharedBaseQueries.RawSpec bound) After)

abbrev Value := GeneratedPhysicalAcceptance.Value bound count Before After

/-- The tagged tree charges the actual 113 root reads, every attempted
candidate, and the original public pre/post programs. -/
theorem tree_bound (setup : GuardedSigning.Setup) (terminal : Input bound → Terminal)
    (preQueries postQueries : Nat) (preBound : ∀ pool, IsTotalQueryBound (publicPre pool) preQueries)
    (postBound : ∀ pool prior released, IsTotalQueryBound (publicPost pool prior released) postQueries) :
    IsTotalQueryBound (GeneratedPhysicalTables.tree large level pub fits contexts components publicPre nonces publicPost setup terminal)
      (113 + (preQueries + 4 + 20 * count + postQueries)) := by
  unfold GeneratedPhysicalTables.tree GeneratedRecovered.client
  apply isTotalQueryBound_bind
    (show IsTotalQueryBound (GeneratedPool.rawScan _) 113 from by
      simpa only [List.length_ofFn] using GeneratedRawReduction.scan_budget
        (List.ofFn fun i => (GeneratedPool.root (by omega : 60 ≤ bound) setup.cells setup.noise i).val))
  intro roots
  apply (isQueryBound_map_iff _ _ _ _ _).mpr
  exact OracleScript.compile_budget terminal _ _
    (GeneratedPhysicalProgram.continuation_bound (by omega) level pub fits contexts components publicPre nonces publicPost
      terminal setup roots preQueries postQueries preBound postBound)

/-- Tagging does not change the physical source value. The retained root
list is the actual original byte-table response list. -/
theorem tree_eval (setup : GuardedSigning.Setup) (terminal : Input bound → Terminal) (source : Input bound → Middle) :
    evalWithAnswerFn (QueryImpl.ofFn source)
      (GeneratedPhysicalTables.tree large level pub fits contexts components publicPre nonces publicPost setup terminal) =
      ((List.ofFn fun i => (GeneratedPool.root (by omega : 60 ≤ bound) setup.cells setup.noise i).val).map source,
        evalWithAnswerFn (QueryImpl.ofFn (liftFull (source, terminal)))
          (GeneratedPhysicalProgram.program (by omega) level pub fits contexts components publicPre nonces publicPost terminal setup)) := by
  rw [← OracleScript.compile_eval source terminal,
    GeneratedPhysicalProgram.program_compile]
  simp only [GeneratedPhysicalTables.tree, GeneratedRecovered.client, evalWithAnswerFn_bind,
    GeneratedRawReduction.scan_eval, evalWithAnswerFn_map]

noncomputable local instance innerSampler : SampleableType (Middle → Middle) := instSampleableTypePiFintype

variable (coins : UtxoSet) (raw : After → Bytes) (index : After → Nat)

/-- The residual independent-table run is exactly the old completed
physical client. The dynamic pool is replaced only after its actual loader. -/
theorem independent_law (pubFits : pub.length ≤ 75) (setup : GuardedSigning.Setup) (terminal : Input bound → Terminal) :
    RawTableReduction.independent (by omega : 32 ≤ bound)
      (GuardedPostCompletion.ordinary large terminal (GeneratedRawReduction.publicPool terminal)
        (55 + level.val) pub pubFits coins
        (fun value : List Middle × Value (bound := bound) (count := count) (Before := Before) (After := After) => raw value.2.2.2)
        (fun value => index value.2.2.2)
        (GeneratedPhysicalTables.tree large level pub fits contexts components publicPre nonces publicPost setup terminal)) =
      (do let alpha ← $ᵗ (Outside32 bound → Middle)
          GeneratedSecurityPrefix.afterSetup large (55 + level.val) pub pubFits coins
            (fun value : Value (bound := bound) (count := count) (Before := Before) (After := After) => raw value.2.2)
            (fun value => index value.2.2)
            (GeneratedPhysicalAcceptance.continuation large level pub fits contexts components publicPre nonces publicPost)
            (setup, alpha, terminal)) := by
  unfold RawTableReduction.independent
  apply bind_congr
  intro alpha
  rw [GeneratedPhysicalTables.afterSetup_eq]
  apply bind_congr
  intro beta
  apply bind_congr
  intro flat
  apply congrArg pure
  rw [← BytePrivateCompletion.byte_observe]
  exact GeneratedRawReduction.dynamic_fixed large terminal setup.cells setup.noise (55 + level.val) pub pubFits coins
    (fun value : Value (bound := bound) (count := count) (Before := Before) (After := After) => raw value.2.2)
    (fun value => index value.2.2)
    (fun roots => OracleScript.compile terminal (GeneratedPhysicalProgram.continuation (by omega) level pub fits contexts
      components publicPre nonces publicPost terminal setup roots)) alpha beta flat

attribute [local irreducible] GeneratedPhysicalTables.tree GeneratedRecovered.client
  GeneratedPool.rawScan GeneratedPool.root GeneratedPhysicalProgram.program
  GeneratedPhysicalProgram.continuation RawCheckedMetadata.complete RawCheckedMetadata.program
  DynamicRawSpend.complete DynamicRawSpend.post GuardedPostCompletion.ordinary

/-- One original setup and terminal-table cell, before any SHA table is
replaced by the three-table experiment. -/
def originalCell (setup : GuardedSigning.Setup) (terminal : Input bound → Terminal) :
    ProbComp (Value (bound := bound) (count := count) (Before := Before) (After := After) × Bool) := do
  let source ← $ᵗ (Input bound → Middle)
  let value := evalWithAnswerFn (QueryImpl.ofFn (liftFull (source, terminal)))
    (GeneratedPhysicalProgram.program (by omega) level pub fits contexts components publicPre nonces publicPost terminal setup)
  pure (value, OracleSoundness.verifyGenerated (OraclePrimitives.algorithms (source, terminal))
    (referencePool (OraclePrimitives.algorithms (source, terminal)).scriptHash
      (Generator.ReferenceKeys.references setup.cells setup.noise)) (55 + level.val) pub
    (raw value.2.2) (index value.2.2) coins)

/-- The original fresh accepted event reaches exactly the old completed
residual, with the smaller external raw-query exception bound. -/
theorem cell_bound (pubFits : pub.length ≤ 75) (setup : GuardedSigning.Setup) (terminal : Input bound → Terminal)
    (preQueries postQueries : Nat) (preBound : ∀ pool, IsTotalQueryBound (publicPre pool) preQueries)
    (postBound : ∀ pool prior released, IsTotalQueryBound (publicPost pool prior released) postQueries) :
    Pr{let result ← originalCell large level pub fits contexts components publicPre nonces publicPost coins raw index setup terminal}[
      result.2 = true ∧ GeneratedPhysicalNovelty.Fresh contexts nonces coins raw index result.1] ≤
    Pr{let alpha ← $ᵗ (Outside32 bound → Middle)
       let result ← GeneratedSecurityPrefix.afterSetup large (55 + level.val) pub pubFits coins
         (fun value : Value (bound := bound) (count := count) (Before := Before) (After := After) => raw value.2.2)
         (fun value => index value.2.2)
         (GeneratedPhysicalAcceptance.continuation large level pub fits contexts components publicPre nonces publicPost)
         (setup, alpha, terminal)}[
      (result.1.1.2.1 = true ∧ GeneratedPhysicalNovelty.Fresh contexts nonces coins raw index result.1.1.1.2) ∧
        ¬ CausalBadBound.Bad result.1.2 ∧ result.2.failed = false] +
      RawTableReduction.birthday (113 + (preQueries + 4 + 20 * count + postQueries) + 102) +
      CausalBadBound.charge bound (113 + (preQueries + 4 + 20 * count + postQueries) + 102) := by
  have direct := GuardedRawReduction.qualified_bound large terminal (GeneratedRawReduction.publicPool terminal)
    (GeneratedPhysicalAcceptance.supported level) pub pubFits coins
    (fun value : List Middle × Value (bound := bound) (count := count) (Before := Before) (After := After) => raw value.2.2.2)
    (fun value => index value.2.2.2)
    (GeneratedPhysicalTables.tree large level pub fits contexts components publicPre nonces publicPost setup terminal)
    (113 + (preQueries + 4 + 20 * count + postQueries))
    (tree_bound large level pub fits contexts components publicPre nonces publicPost setup terminal preQueries postQueries preBound postBound)
    (fun value => GeneratedPhysicalNovelty.Fresh contexts nonces coins raw index value.2)
  rw [independent_law large level pub fits contexts components publicPre nonces publicPost coins raw index pubFits] at direct
  simpa only [originalCell, prEvent_norm, tree_eval, GeneratedRawReduction.publicPool,
    GeneratedRawReduction.source_pool, and_assoc] using direct

/-- The alpha/terminal reorder uses independent samplers and preserves the
same original setup and completed physical execution. -/
theorem setup_law (pubFits : pub.length ≤ 75) (setup : GuardedSigning.Setup) :
    (do let terminal ← $ᵗ (Input bound → Terminal)
        let alpha ← $ᵗ (Outside32 bound → Middle)
        GeneratedSecurityPrefix.afterSetup large (55 + level.val) pub pubFits coins
          (fun value : Value (bound := bound) (count := count) (Before := Before) (After := After) => raw value.2.2)
          (fun value => index value.2.2)
          (GeneratedPhysicalAcceptance.continuation large level pub fits contexts components publicPre nonces publicPost)
          (setup, alpha, terminal)) =ᵈ
    (do let alpha ← $ᵗ (Outside32 bound → Middle)
        let terminal ← $ᵗ (Input bound → Terminal)
        GeneratedSecurityPrefix.afterSetup large (55 + level.val) pub pubFits coins
          (fun value : Value (bound := bound) (count := count) (Before := Before) (After := After) => raw value.2.2)
          (fun value => index value.2.2)
          (GeneratedPhysicalAcceptance.continuation large level pub fits contexts components publicPre nonces publicPost)
          (setup, alpha, terminal)) := EvalDistEq.bind_bind_swap _ _ _

/-- Average the actual fixed-cell reduction without conditioning on setup
success or any adaptive generated pool. -/
theorem causal_bound (pubFits : pub.length ≤ 75) (setups : ProbComp GuardedSigning.Setup)
    (preQueries postQueries : Nat) (preBound : ∀ pool, IsTotalQueryBound (publicPre pool) preQueries)
    (postBound : ∀ pool prior released, IsTotalQueryBound (publicPost pool prior released) postQueries) :
    Pr{let result ← GeneratedPhysicalNovelty.original large level pub fits contexts components publicPre nonces publicPost coins raw index setups}[
      result.2 = true ∧ GeneratedPhysicalNovelty.Fresh contexts nonces coins raw index result.1] ≤
    Pr{let state ← GeneratedSetupCharge.experiment setups
       let result ← GeneratedSecurityPrefix.afterSetup large (55 + level.val) pub pubFits coins
         (fun value : Value (bound := bound) (count := count) (Before := Before) (After := After) => raw value.2.2)
         (fun value => index value.2.2)
         (GeneratedPhysicalAcceptance.continuation large level pub fits contexts components publicPre nonces publicPost) state}[
      (result.1.1.2.1 = true ∧ GeneratedPhysicalNovelty.Fresh contexts nonces coins raw index result.1.1.1.2) ∧
        ¬ CausalBadBound.Bad result.1.2 ∧ result.2.failed = false] +
      RawTableReduction.birthday (113 + (preQueries + 4 + 20 * count + postQueries) + 102) +
      CausalBadBound.charge bound (113 + (preQueries + 4 + 20 * count + postQueries) + 102) := by
  let initial := do
    let setup ← setups
    let terminal ← $ᵗ (Input bound → Terminal)
    pure (setup, terminal)
  let left := fun pair : GuardedSigning.Setup × (Input bound → Terminal) =>
    originalCell large level pub fits contexts components publicPre nonces publicPost coins raw index pair.1 pair.2
  let right := fun pair : GuardedSigning.Setup × (Input bound → Terminal) => do
    let alpha ← $ᵗ (Outside32 bound → Middle)
    GeneratedSecurityPrefix.afterSetup large (55 + level.val) pub pubFits coins
      (fun value : Value (bound := bound) (count := count) (Before := Before) (After := After) => raw value.2.2)
      (fun value => index value.2.2)
      (GeneratedPhysicalAcceptance.continuation large level pub fits contexts components publicPre nonces publicPost)
      (pair.1, alpha, pair.2)
  let event := fun result : GeneratedSecurityPrefix.Observation bound
      (fun value : Value (bound := bound) (count := count) (Before := Before) (After := After) => raw value.2.2)
      (fun value => index value.2.2) coins × Cache (Outside32 bound) Middle =>
    (result.1.1.2.1 = true ∧ GeneratedPhysicalNovelty.Fresh contexts nonces coins raw index result.1.1.1.2) ∧
      ¬ CausalBadBound.Bad result.1.2 ∧ result.2.failed = false
  have average := PrivateRawReduction.average initial left right
    (fun result => result.2 = true ∧ GeneratedPhysicalNovelty.Fresh contexts nonces coins raw index result.1) event
    (RawTableReduction.birthday (113 + (preQueries + 4 + 20 * count + postQueries) + 102) +
      CausalBadBound.charge bound (113 + (preQueries + 4 + 20 * count + postQueries) + 102))
    (fun pair _ => by
      simpa only [left, right, event, prEvent_norm, add_assoc] using
        cell_bound large level pub fits contexts components publicPre nonces publicPost coins raw index
          pubFits pair.1 pair.2 preQueries postQueries preBound postBound)
  have law := EvalDistEq.bind_right setups (fun setup =>
    setup_law large level pub fits contexts components publicPre nonces publicPost coins raw index pubFits setup)
  have events := law.prEvent_eq event
  simp only [prEvent_norm] at events
  simp only [initial, left, right, prEvent_norm] at average
  rw [events] at average
  simpa only [event, GeneratedPhysicalNovelty.original, originalCell,
    GeneratedSetupCharge.experiment, prEvent_norm, add_assoc] using average

/-- The exact original fresh-acceptance experiment and old useful residual.
Only raw birthday and causal terms use the public 102-query suffix. -/
theorem guarded_bound (pubFits : pub.length ≤ 75) (setups : ProbComp GuardedSigning.Setup)
    (preQueries postQueries : Nat) (preBound : ∀ pool, IsTotalQueryBound (publicPre pool) preQueries)
    (postBound : ∀ pool prior released, IsTotalQueryBound (publicPost pool prior released) postQueries) :
    Pr{let result ← GeneratedPhysicalNovelty.original large level pub fits contexts components publicPre nonces publicPost coins raw index setups}[
      result.2 = true ∧ GeneratedPhysicalNovelty.Fresh contexts nonces coins raw index result.1] ≤
      Pr{let state ← GeneratedSetupCharge.experiment setups
         let result ← GeneratedSecurityPrefix.afterSetup large (55 + level.val) pub pubFits coins
           (fun value : Value (bound := bound) (count := count) (Before := Before) (After := After) => raw value.2.2)
           (fun value => index value.2.2)
           (GeneratedPhysicalAcceptance.continuation large level pub fits contexts components publicPre nonces publicPost) state}[
        GeneratedSetupCharge.Good (by omega) state ∧
          (result.1.1.2.1 = true ∧ GeneratedPhysicalNovelty.Fresh contexts nonces coins raw index result.1.1.1.2) ∧
          ¬ CausalBadBound.Bad result.1.2 ∧ result.2.failed = false] + GeneratedChain.collisionBound +
      RawTableReduction.birthday (113 + (preQueries + 4 + 20 * count + postQueries) + 102) +
      CausalBadBound.charge bound (113 + (preQueries + 4 + 20 * count + postQueries) + 102) := by
  have rawBound := causal_bound large level pub fits contexts components publicPre nonces publicPost coins raw index
    pubFits setups preQueries postQueries preBound postBound
  have setupBound := GeneratedSetupCharge.continuation_charge (by omega : 520 ≤ bound) setups
    (GeneratedSecurityPrefix.afterSetup large (55 + level.val) pub pubFits coins
      (fun value : Value (bound := bound) (count := count) (Before := Before) (After := After) => raw value.2.2)
      (fun value => index value.2.2)
      (GeneratedPhysicalAcceptance.continuation large level pub fits contexts components publicPre nonces publicPost))
    (fun _ result => (result.1.1.2.1 = true ∧ GeneratedPhysicalNovelty.Fresh contexts nonces coins raw index result.1.1.1.2) ∧
      ¬ CausalBadBound.Bad result.1.2 ∧ result.2.failed = false)
  exact rawBound.trans (add_le_add (add_le_add setupBound le_rfl) le_rfl)

end PQSBImprove.Security.GuardedGeneratedReduction
