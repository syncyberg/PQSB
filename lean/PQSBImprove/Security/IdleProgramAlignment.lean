/- Exact public idle interpreter versus the absorbed generated source.
The generated replies specialize the dynamic public pool only after the
actual loader executes. The whole raw log, output and cache are retained. -/
import PQSBImprove.Security.IdleRecoveredRoots
import PQSBImprove.Security.GeneratedPhysicalExecution

noncomputable section
namespace PQSBImprove.Security.IdleProgramAlignment
open OracleComp OracleSpec Selection Segwit Transaction Sighash CanonicalFields
open TypedHashChain ByteOracleDomains ByteDoubleHash LazyDoubleHash DeferredPrivateTables
open Generator SigningWordFibers Introspection.Malleable WitnessBaseReduction

variable {bound count : Nat} {Initial Before Value Aux : Type}

/-- Loader absorption is an oracle-program identity, including the exact
public prior supplied to the post client and its proof-only suffix. -/
theorem instrumented_absorb (enough : 520 ≤ bound) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound) (contexts : Before → Context)
    (components : ∀ before, FullChallengeProgram.ComponentFits bound (contexts before))
    (loader : OracleComp (SharedBaseQueries.RawSpec bound) Initial)
    (publicClient : Initial → OracleComp (SharedBaseQueries.RawSpec bound) Before)
    (setupQueries : Nat) (lengths : ∀ result ∈ support loader.withQueryLog, result.2.length = setupQueries)
    (nonces : Fin count → SourceByteBounds.Nonce)
    (post : SourceExecution.Prior bound Before → OracleComp (SharedBaseQueries.RawSpec bound) Value)
    (project : SourceExecution.Prior bound Before → Value → WitnessBaseReduction.Output)
    (suffix : SourceExecution.Prior bound Before → Value → OracleComp (SharedBaseQueries.RawSpec bound) Aux) :
    IdleBaseProgram.instrumented enough pool first pub fits contexts components (loader >>= publicClient) nonces
      (fun prior => post (GeneratedSourcePrephase.publicPrior setupQueries prior))
      (fun prior => project (GeneratedSourcePrephase.publicPrior setupQueries prior))
      (fun prior => suffix (GeneratedSourcePrephase.publicPrior setupQueries prior)) =
      (loader >>= fun initial => IdleBaseProgram.instrumented enough pool first pub fits contexts components
        (publicClient initial) nonces post project suffix) := by
  have enriched : SourceSigningPrephase.enrich enough contexts components (loader >>= publicClient) =
      loader >>= fun initial => SourceSigningPrephase.enrich enough contexts components (publicClient initial) := by
    simp only [SourceSigningPrephase.enrich, bind_assoc]
  unfold IdleBaseProgram.instrumented
  rw [enriched, withQueryLog_bind]
  conv_rhs => rw [← FlatQueryLog.forget_log loader, bind_map_left]
  simp only [bind_assoc, bind_map_left]
  apply bind_congr_of_forall_mem_support
  intro loaded present
  have length := lengths loaded present
  apply bind_congr
  rintro ⟨value, log⟩
  have visible : GeneratedSourcePrephase.publicPrior setupQueries (value, loaded.2 ++ log) = (value, log) := by
    rw [GeneratedSourcePrephase.publicPrior, ← length, List.drop_left]
  simp only [Prod.map_apply, id_eq, visible]

private theorem bind_observation {A B : Type}
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (client : OracleComp (splitSpec bound) A) (left right : A → OracleComp (splitSpec bound) B)
    (same : left (PrefixCounting.observation alpha beta flat client (empty _ _)).1.1 =
      right (PrefixCounting.observation alpha beta flat client (empty _ _)).1.1) :
    PrefixCounting.observation alpha beta flat (client >>= left) (empty _ _) =
      PrefixCounting.observation alpha beta flat (client >>= right) (empty _ _) := by
  rw [SourceExecution.observation_bind, SourceExecution.observation_bind]
  dsimp only
  rw [same]

variable (large : 4000000 ≤ bound) (first : Nat) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (fits : ∀ pool, blockBound pool first pub ≤ bound) (contexts : Before → Context)
    (components : ∀ before, FullChallengeProgram.ComponentFits bound (contexts before))
    (publicPre : Bytecode.CommitmentPool → OracleComp (SharedBaseQueries.RawSpec bound) Before)
    (nonces : Fin count → SourceByteBounds.Nonce)
    (publicPost : Bytecode.CommitmentPool → SourceExecution.Prior bound Before → OracleComp (SharedBaseQueries.RawSpec bound) Value)
    (coins : UtxoSet) (raw : Value → Bytes) (index : Value → Nat)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (terminal : Input bound → Terminal) (setup : GuardedSigning.Setup)

local notation "enough" => (Nat.le_trans (by decide : 520 ≤ 4000000) large)
local notation "pool" => GeneratedSourceExecution.pool enough alpha terminal setup.cells setup.noise
local notation "roots" => HonestOracleLocality.roots setup.cells setup.noise
local notation "key" => HonestOracleLocality.key enough alpha (GeneratedRecovered.terminalBytes terminal) setup.cells setup.noise
local notation "pre" => GeneratedSourcePrephase.generated (by omega : 60 ≤ bound) setup.cells setup.noise terminal publicPre
local notation "project" => (fun (selectedPool : Bytecode.CommitmentPool) (_ : SourceExecution.Prior bound Before) =>
  RawWitnessAdapter.output selectedPool coins (fun value => RawAcceptedPrefix.Candidate.mk (raw value) (index value)))
local notation "suffix" => (fun (selectedTerminal : Input bound → Terminal) (selectedPool : Bytecode.CommitmentPool)
  (_ : SourceExecution.Prior bound Before) => CheckedIdleTrees.suffix large first pub pubFits coins raw index selectedTerminal selectedPool)
local notation "source" => IdleBaseProgram.instrumented enough pool first pub (fits pool) contexts components pre nonces
  (fun prior => publicPost pool (GeneratedSourcePrephase.publicPrior 113 prior)) (project pool) (suffix terminal pool)

/-- Exact full observation, including the generated internal key and the
empty request record. No good-cache or cryptographic premise is used. -/
theorem program_observation :
    PrefixCounting.observation alpha beta flat (SourceExecution.compileTyped enough terminal
      (HonestRequestGame.program enough terminal roots
        (IdleGeneratedProgram.family enough first pub fits contexts components publicPre nonces publicPost project suffix terminal)
        Requests.empty)) (empty _ _) =
      PrefixCounting.observation alpha beta flat (SourceExecution.compileTyped enough terminal
        ((fun pair => (key, some (pair.1, pair.2, Requests.empty))) <$> source)) (empty _ _) := by
  rw [IdleGeneratedProgram.loaded_program]
  have inputs : (List.ofFn fun position => widen enough (roots position)) =
      GeneratedSourcePrephase.rootInputs (by omega : 60 ≤ bound) setup.cells setup.noise := rfl
  rw [inputs]
  have absorbed := instrumented_absorb enough pool first pub (fits pool) contexts components
    (GeneratedSourcePrephase.load (GeneratedSourcePrephase.rootInputs (by omega) setup.cells setup.noise))
    (fun values => publicPre (GeneratedSetup.publicPool (GeneratedRecovered.terminalBytes terminal) values))
    113 (by
      intro result present
      exact (SourcePrephaseProgram.load_length _ result present).trans
        (GeneratedSourcePrephase.rootInputs_length (by omega) setup.cells setup.noise))
    nonces (publicPost pool) (project pool) (suffix terminal pool)
  change source = _ at absorbed
  rw [absorbed, map_bind]
  simp only [SourceExecution.compileTyped_bind]
  apply bind_observation
  rw [GeneratedPhysicalExecution.loader_values enough alpha beta flat terminal setup (empty _ _) (consistent_empty _ _ _)]
  simp only [GeneratedSetup.publicPool_ofFn, HonestRequestGame.tags_ofFn]
  have keyEq : (roots, HonestRequestGame.publicKey enough terminal
      (GeneratedPool.tags (by omega : 60 ≤ bound) setup.cells setup.noise alpha)) = key := by
    unfold HonestOracleLocality.key
    congr 1
    funext position
    apply congrArg embedTerminal
    exact (GeneratedSourceExecution.terminalBytes_input terminal
      (widen enough (embedMiddle (GeneratedPool.tags (by omega : 60 ≤ bound) setup.cells setup.noise alpha position)))).symm
  rw [keyEq]
  simp only [SourceExecution.compileTyped, OracleScript.compile, ByteDoubleHash.compile,
    simulateQ_pure, simulateQ_map, bind_pure_comp]
  rfl

end PQSBImprove.Security.IdleProgramAlignment
