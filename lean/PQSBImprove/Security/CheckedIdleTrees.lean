/- A concrete original-byte base bound for the no-release branch. The
proof tree retains the complete dummy scan and one actual verifier/completion;
the public tree retains only its own pre/post work and the ordinary decoder.
Static exact erasure is applied before averaging over generated secrets and
full heterogeneous oracle tables. No scan-length loss or conditioning on a
particular generated public key is introduced. -/
import PQSBImprove.Security.IdleGeneratedProgram
import PQSBImprove.Security.CheckedOfferedTrees

noncomputable section
namespace PQSBImprove.Security.CheckedIdleTrees
open OracleComp OracleSpec Selection Segwit Transaction Sighash CanonicalFields
open TypedHashChain ByteOracleDomains ByteDoubleHash Generator SigningWordFibers
open WitnessBaseReduction Introspection.Malleable
open scoped ENNReal

variable {bound count : Nat} {Before Value : Type}
    (large : 4000000 ≤ bound) (first : Nat) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (fits : ∀ pool, blockBound pool first pub ≤ bound)
    (nonces : Fin count → SourceByteBounds.Nonce) (coins : UtxoSet)
    (raw : Value → Bytes) (index : Value → Nat)

abbrev Client (bound count : Nat) (Before Value : Type) := CheckedOfferedTrees.Client bound count Before Value

def suffix (terminal : Input bound → Terminal) (pool : Bytecode.CommitmentPool) (value : Value) :
    OracleComp (SharedBaseQueries.RawSpec bound) Unit := do
  let _ ← SourcePostCompletion.rawLift (RawCheckedMetadata.complete large terminal pool first pub pubFits
    (raw value) (index value) coins)
  pure ()

def original (publicKey : HonestRequestGame.PublicKey) (client : Client bound count Before Value) : BaseTree bound :=
  PublicOfferedWitness.finish (IdleBaseProgram.ordinary (Nat.le_trans (by decide : 520 ≤ 4000000) large) client.contexts client.components client.pre
    (fun prior => client.post prior none)
    (fun _ => RawWitnessAdapter.output (FullChallengeProgram.publicPool publicKey) coins (fun value => ⟨raw value, index value⟩)))

def instrumented (terminal : Input bound → Terminal) (publicKey : HonestRequestGame.PublicKey)
    (client : Client bound count Before Value) : BaseTree bound :=
  let pool := FullChallengeProgram.publicPool publicKey
  PublicOfferedWitness.finish (IdleBaseProgram.instrumented (by omega) pool first pub (fits pool)
    client.contexts client.components client.pre nonces (fun prior => client.post prior none)
    (fun _ => RawWitnessAdapter.output pool coins (fun value => ⟨raw value, index value⟩))
    (fun _ => suffix large first pub pubFits coins raw index terminal pool))

/-- The discarded suffix is literally the same checker/completion used
by the source game, followed by the same pure raw-witness extraction. -/
theorem checked_output (terminal : Input bound → Terminal) (pool : Bytecode.CommitmentPool)
    (client : OracleComp (SharedBaseQueries.RawSpec bound) Value) :
    (do let value ← client
        let _ ← suffix large first pub pubFits coins raw index terminal pool value
        pure (RawWitnessAdapter.output pool coins (fun value => ⟨raw value, index value⟩) value)) =
      CompletedWitnessBase.output large terminal pool first pub pubFits coins raw index client := by
  simp only [suffix, CompletedWitnessBase.output, SourcePostCompletion.checked,
    bind_assoc, pure_bind, map_bind, map_pure]

theorem run_eq {K P : Type} (scheme : Scheme (FullInput bound) Item K P Selections Values 11)
    (terminal : Input bound → Terminal) (publicKey : HonestRequestGame.PublicKey)
    (client : Client bound count Before Value) (oracle : FullInput bound → Item) (key : K) (prior : Transcript) :
    run scheme oracle key (instrumented large first pub pubFits fits nonces coins raw index terminal publicKey client) prior =
      run scheme oracle key (original large coins raw index publicKey client) prior :=
  IdleBaseProgram.run_eq (by omega) _ first pub (fits _) client.contexts client.components client.pre nonces
    _ _ _ scheme oracle key prior

theorem final_reads (secrets : ProbComp (Fin 113 → Item)) (terminal : Input bound → Terminal)
    (tables : FullTables bound) (key : ByteChainSecurity.Key) (client : Client bound count Before Value) :
    BaseClassifierPublicReads.FinalReads (by omega) secrets tables key
      (instrumented large first pub pubFits fits nonces coins raw index terminal key.2 client) :=
  IdleBaseProgram.final_reads (by omega) _ first pub (fits _) client.contexts client.components client.pre nonces
    _ _ _ secrets tables key

theorem original_bound (publicKey : HonestRequestGame.PublicKey) (client : Client bound count Before Value)
    (preQueries postQueries : Nat) (preBound : IsTotalQueryBound client.pre preQueries)
    (postBound : ∀ prior, IsTotalQueryBound (client.post prior none) postQueries) :
    (original large coins raw index publicKey client).Within (preQueries + postQueries + 23) :=
  IdleBaseProgram.ordinary_bound (by omega) client.contexts client.components client.pre _ _
    preQueries postQueries preBound postBound

/-- The client descriptor is drawn only from the public key. The actual
loader, proof suffix, full oracle draws, and generated secret sampler remain
inside the same unconditional experiment. -/
theorem advantage_le (permutations : ProbComp (Equiv.Perm KeyMaterial.Cell))
    (clients : HonestRequestGame.PublicKey → ProbComp (Client bound count Before Value))
    (preQueries postQueries : Nat)
    (preBound : ∀ publicKey client, client ∈ support (clients publicKey) → IsTotalQueryBound client.pre preQueries)
    (postBound : ∀ publicKey client, client ∈ support (clients publicKey) →
      ∀ prior, IsTotalQueryBound (client.post prior none) postQueries) :
    Pr{let terminal ← $ᵗ (Input bound → Terminal);
       let roots ← KeySampling.idealSecrets permutations;
       let family ← Fintype.mPi clients;
       let result ← RawTableReduction.independent (by omega : 32 ≤ bound)
         (OracleScript.compile terminal (HonestRequestGame.program (by omega) terminal roots
           (fun publicKey => instrumented large first pub pubFits fits nonces coins raw index terminal publicKey (family publicKey))
           Requests.empty))}[
      BaseClassifierOffered.Accepted (by omega) (KeySampling.idealSecrets permutations) terminal result] ≤
      ByteChainSecurity.securityBound (preQueries + postQueries + 23) := by
  apply InstrumentedBaseReverse.descriptor_advantage_le (by omega) permutations clients
    (original large coins raw index)
    (instrumented large first pub pubFits fits nonces coins raw index)
  · intro tables key client _
    exact run_eq large first pub pubFits fits nonces coins raw index _ tables.2 key.2 client _ key Requests.empty
  · intro terminal tables key client _
    exact final_reads large first pub pubFits fits nonces coins raw index _ terminal tables key client
  · intro publicKey client present
    exact original_bound large coins raw index publicKey client preQueries postQueries
      (preBound publicKey client present) (postBound publicKey client present)

end PQSBImprove.Security.CheckedIdleTrees
