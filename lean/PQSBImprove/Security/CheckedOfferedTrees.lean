/- Concrete public raw-client/offer descriptions for the instrumented reverse
bound. The bounded tree parses the actual raw output only. The proof tree
adds the discarded physical scan and real verifier/completion before decoding.
Only its static output/transcript is erased; final-good remains on the actual
instrumented execution. -/
import PQSBImprove.Security.CompletedWitnessBase
import PQSBImprove.Security.InstrumentedBaseReverse

noncomputable section
namespace PQSBImprove.Security.CheckedOfferedTrees
open OracleComp OracleSpec Selection Segwit Transaction Sighash CanonicalFields
open TypedHashChain ByteOracleDomains ByteDoubleHash Generator SigningWordFibers
open PublicOfferedWitness WitnessBaseReduction Introspection.Malleable
open BaseClassifierPublicReads
open scoped ENNReal

variable {bound count : Nat} {Before After : Type}

/-- Public client data contain neither a complete hash table nor a secret
root vector. The post returns the original raw-transaction-bearing value. -/
structure Client (bound count : Nat) (Before After : Type) where
  contexts : Before → Context
  components : ∀ before, FullChallengeProgram.ComponentFits bound (contexts before)
  pre : OracleComp (SharedBaseQueries.RawSpec bound) Before
  post : PublicOfferedWitness.Prior bound Before → PublicOfferedWitness.Release count →
    OracleComp (SharedBaseQueries.RawSpec bound) After

abbrev Descriptor (bound count : Nat) (Before After : Type) :=
  Client bound count Before After × PublicOfferedWitness.Choice bound count

variable (large : 4000000 ≤ bound) (level : SourceSimulation.Level) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (fits : ∀ publicKey, blockBound (FullChallengeProgram.publicPool publicKey) (55 + level.val) pub ≤ bound)
    (schedule : Fin count → SourceByteBounds.Nonce) (coins : UtxoSet)
    (raw : After → Bytes) (index : After → Nat)

def original (publicKey : HonestRequestGame.PublicKey) (description : Descriptor bound count Before After) : BaseTree bound :=
  PublicOfferedWitness.tree (by omega) (FullChallengeProgram.publicPool publicKey) (55 + level.val) pub
    (fits publicKey) description.1.contexts description.1.components description.1.pre schedule
    (fun before released => RawWitnessAdapter.program (FullChallengeProgram.publicPool publicKey) coins
      (fun value => ⟨raw value, index value⟩) (description.1.post before released)) description.2

def instrumented (terminal : Input bound → Terminal) (publicKey : HonestRequestGame.PublicKey)
    (description : Descriptor bound count Before After) : BaseTree bound :=
  DummyOfferedWitness.tree (by omega) (FullChallengeProgram.publicPool publicKey) (55 + level.val) pub
    (fits publicKey) description.1.contexts description.1.components description.1.pre schedule
    (fun before released => CompletedWitnessBase.output large terminal (FullChallengeProgram.publicPool publicKey)
      (55 + level.val) pub pubFits coins raw index (description.1.post before released)) description.2

/-- Exact static equality includes the actual honest request answers,
abort behavior, final values and complete request transcript. -/
theorem run_eq {K P : Type} (base : Scheme (FullInput bound) Item K P Selections Values 11)
    (terminal : Input bound → Terminal) (publicKey : HonestRequestGame.PublicKey)
    (description : Descriptor bound count Before After) (tables : FullTables bound) (key : K) (prior : Transcript) :
    run base (liftFull tables) key (instrumented large level pub pubFits fits schedule coins raw index terminal publicKey description) prior =
      run base (liftFull tables) key (original large level pub fits schedule coins raw index publicKey description) prior := by
  simp only [instrumented, original, DummyOfferedWitness.tree_run, PublicOfferedWitness.tree_run]
  cases selected : description.2 with
  | none => simp only [PublicOfferedWitness.idle_eval (by omega : 520 ≤ bound), CompletedWitnessBase.output_eval]
  | some choice =>
    rcases choice with ⟨position, offered⟩
    simp only [PublicOfferedWitness.released_eval (by omega : 520 ≤ bound), CompletedWitnessBase.output_eval]

theorem final_reads (secrets : ProbComp (Fin 113 → Item)) (terminal : Input bound → Terminal)
    (tables : FullTables bound) (key : ByteChainSecurity.Key) (description : Descriptor bound count Before After) :
    FinalReads (by omega) secrets tables key
      (instrumented large level pub pubFits fits schedule coins raw index terminal key.2 description) :=
  BaseClassifierPublicReads.dummy_tree (by omega) secrets tables key _ _ _ _ _ _ _ _ _ _

/-- The original adversary pays only actual public pre/post calls plus
four prereads, eleven preparation calls and nineteen decoder calls. -/
theorem original_bound (publicKey : HonestRequestGame.PublicKey) (description : Descriptor bound count Before After)
    (preQueries postQueries : Nat) (preBound : IsTotalQueryBound description.1.pre preQueries)
    (postBound : ∀ before released, IsTotalQueryBound (description.1.post before released) postQueries)
    (offeredBound : ∀ position tree, description.2 = some (position, tree) → tree.Within 0) :
    (original large level pub fits schedule coins raw index publicKey description).Within (preQueries + postQueries + 34) := by
  apply PublicOfferedWitness.tree_bound _ _ _ _ _ _ _ _ _ _ _ preQueries postQueries preBound
  · intro before released
    exact RawWitnessAdapter.program_bound _ _ _ _ postQueries (postBound before released)
  · exact offeredBound

/-- The source offer is drawn independently from its public key, retaining
the original raw client as part of the same descriptor. -/
def descriptions (clients : HonestRequestGame.PublicKey → ProbComp (Client bound count Before After))
    (publicKey : HonestRequestGame.PublicKey) : ProbComp (Descriptor bound count Before After) := do
  let client ← clients publicKey
  let choice ← FullSourceSimulation.offered (Nat.le_trans (by decide : 520 ≤ 4000000) large) level (List.ofFn (id : Fin count → Fin count)) publicKey
  pure (client, choice)

theorem description_support (clients : HonestRequestGame.PublicKey → ProbComp (Client bound count Before After))
    (publicKey : HonestRequestGame.PublicKey) (description : Descriptor bound count Before After)
    (present : description ∈ support (descriptions large level clients publicKey)) :
    description.1 ∈ support (clients publicKey) ∧ description.2 ∈ support
      (FullSourceSimulation.offered (Nat.le_trans (by decide : 520 ≤ 4000000) large) level (List.ofFn (id : Fin count → Fin count)) publicKey) := by
  simp only [descriptions, support_bind, Set.mem_iUnion, support_pure, Set.mem_singleton_iff] at present
  obtain ⟨client, supported, choice, chosen, same⟩ := present
  cases same
  exact ⟨supported, chosen⟩

/-- This is an unconditional original full-byte base bound. The terminal
parameter belongs only to the proof service, and the public descriptor draw
is unchanged on both sides of static erasure. -/
theorem advantage_le (permutations : ProbComp (Equiv.Perm KeyMaterial.Cell))
    (clients : HonestRequestGame.PublicKey → ProbComp (Client bound count Before After))
    (preQueries postQueries : Nat)
    (preBound : ∀ publicKey client, client ∈ support (clients publicKey) → IsTotalQueryBound client.pre preQueries)
    (postBound : ∀ publicKey client, client ∈ support (clients publicKey) →
      ∀ before released, IsTotalQueryBound (client.post before released) postQueries) :
    Pr{let terminal ← $ᵗ (Input bound → Terminal);
       let roots ← KeySampling.idealSecrets permutations;
       let family ← Fintype.mPi (descriptions large level clients);
       let result ← RawTableReduction.independent (by omega : 32 ≤ bound)
         (OracleScript.compile terminal (HonestRequestGame.program (by omega) terminal roots
           (fun publicKey => instrumented large level pub pubFits fits schedule coins raw index terminal publicKey (family publicKey))
           Requests.empty))}[
      BaseClassifierOffered.Accepted (by omega) (KeySampling.idealSecrets permutations) terminal result] ≤
      ByteChainSecurity.securityBound (preQueries + postQueries + 34) := by
  apply InstrumentedBaseReverse.descriptor_advantage_le (by omega) permutations (descriptions large level clients)
    (original large level pub fits schedule coins raw index)
    (instrumented large level pub pubFits fits schedule coins raw index)
  · intro tables key description _
    exact run_eq large level pub pubFits fits schedule coins raw index _ tables.2 key.2 description tables key Requests.empty
  · intro terminal tables key description _
    exact final_reads large level pub pubFits fits schedule coins raw index _ terminal tables key description
  · intro publicKey description present
    obtain ⟨clientPresent, choicePresent⟩ := description_support large level clients publicKey description present
    apply original_bound large level pub fits schedule coins raw index publicKey description preQueries postQueries
      (preBound publicKey description.1 clientPresent) (postBound publicKey description.1 clientPresent)
    intro position tree selected
    rw [selected] at choicePresent
    exact FullSourceSimulation.offered_within (by omega) level _ publicKey position tree choicePresent

end PQSBImprove.Security.CheckedOfferedTrees
