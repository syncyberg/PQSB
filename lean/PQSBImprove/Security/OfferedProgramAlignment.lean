/- The full offered honest-service interpreter retains the generated
loader and public-key-selected offer. Actual loader replies specialize the
pool/key only on the observed path. Setup absorption exposes only the
public client's own log; all request and scan queries remain in the full
observation. No good-cache or distributional premise is needed here. -/
import PQSBImprove.Security.OfferedBaseProgram
import PQSBImprove.Security.GeneratedPhysicalExecution

noncomputable section
namespace PQSBImprove.Security.OfferedProgramAlignment
open OracleComp OracleSpec Selection Segwit Transaction Sighash CanonicalFields
open TypedHashChain ByteOracleDomains ByteDoubleHash LazyDoubleHash DeferredPrivateTables
open Generator SigningWordFibers Introspection.Malleable WitnessBaseReduction

variable {bound count : Nat} {Before : Type}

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

variable (enough : 520 ≤ bound) (first : Nat) (pub : Bytes)
    (fits : ∀ pool, blockBound pool first pub ≤ bound) (contexts : Before → Context)
    (components : ∀ before, FullChallengeProgram.ComponentFits bound (contexts before))
    (publicPre : Bytecode.CommitmentPool → OracleComp (SharedBaseQueries.RawSpec bound) Before)
    (nonces : Fin count → SourceByteBounds.Nonce)
    (publicPost : Bytecode.CommitmentPool → SourceExecution.Prior bound Before →
      SourceExecution.Release count GeneralPayload.Payload → WitnessBaseReduction.Program bound)
    (choices : HonestRequestGame.PublicKey → PublicOfferedWitness.Choice bound count)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (terminal : Input bound → Terminal) (setup : GuardedSigning.Setup)

local notation "pool" => GeneratedSourceExecution.pool enough alpha terminal setup.cells setup.noise
local notation "roots" => HonestOracleLocality.roots setup.cells setup.noise
local notation "key" => HonestOracleLocality.key enough alpha (GeneratedRecovered.terminalBytes terminal) setup.cells setup.noise
local notation "pre" => GeneratedSourcePrephase.generated (by omega : 60 ≤ bound) setup.cells setup.noise terminal publicPre
local notation "source" => OfferedBaseProgram.physical enough pool first pub (fits pool) contexts components pre nonces
  (fun prior release => publicPost pool (GeneratedSourcePrephase.publicPrior 113 prior) release)
  key (choices key.2) Requests.empty

/-- The actual public-key-selected offer, its response-dependent branches,
complete request transcript, and whole cache/log are the same execution. -/
theorem program_observation :
    PrefixCounting.observation alpha beta flat (SourceExecution.compileTyped enough terminal
      (HonestRequestGame.program enough terminal roots
        (OfferedBaseProgram.family enough first pub contexts components nonces publicPre publicPost fits choices)
        Requests.empty)) (empty _ _) =
      PrefixCounting.observation alpha beta flat (SourceExecution.compileTyped enough terminal
        ((fun result => (key, result)) <$> source)) (empty _ _) := by
  rw [OfferedBaseProgram.loaded_program]
  have inputs : (List.ofFn fun position => widen enough (roots position)) =
      GeneratedSourcePrephase.rootInputs (by omega : 60 ≤ bound) setup.cells setup.noise := rfl
  rw [inputs]
  have absorbed := OfferedBaseProgram.generated_absorb enough pool first pub (fits pool) contexts components
    nonces (publicPost pool) publicPre setup.cells setup.noise terminal key (choices key.2) Requests.empty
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
  have publicEq := congrArg Prod.snd keyEq
  dsimp only at publicEq
  rw [keyEq, publicEq]
  simp only [SourceExecution.compileTyped, OracleScript.compile, ByteDoubleHash.compile,
    simulateQ_pure, simulateQ_map, bind_pure_comp]
  rfl

end PQSBImprove.Security.OfferedProgramAlignment
