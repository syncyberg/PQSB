/- The concrete offered public tree has one executable honest-service
interpretation. Its public prephase, every request reply and abort, the
physical discarded prefix, and the overlap-aware final decoder are retained.
Generated roots occur only in the honest service; the public program receives
its public key and its own prequery log. No stateful dummy erasure or oracle
sampling law is asserted by these structural equalities. -/
import PQSBImprove.Security.CheckedOfferedTrees
import PQSBImprove.Security.OfferedRequestCache
import PQSBImprove.Security.IdleGeneratedProgram

noncomputable section
namespace PQSBImprove.Security.OfferedBaseProgram
open OracleComp OracleSpec Selection Segwit Sighash CanonicalFields
open TypedHashChain ByteOracleDomains ByteDoubleHash Generator SigningWordFibers
open Introspection.Malleable WitnessBaseReduction

variable {bound count : Nat} {Before Initial : Type}
    (enough : 520 ≤ bound) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound) (contexts : Before → Context)
    (components : ∀ before, FullChallengeProgram.ComponentFits bound (contexts before))
    (pre : OracleComp (SharedBaseQueries.RawSpec bound) Before)
    (nonces : Fin count → SourceByteBounds.Nonce)
    (post : PublicOfferedWitness.Prior bound Before → PublicOfferedWitness.Release count →
      WitnessBaseReduction.Program bound)

abbrev Outcome := Option ((Fin 11 → Selections) × (Fin 11 → Values) × Transcript)

/-- The actual public continuation after a successful honest request tree.
The chosen position, payload and complete word block are its actual reply. -/
def released (before : PublicOfferedWitness.Prior bound Before) (position : Fin count)
    (result : GeneralPayload.Payload × WordBlock) : PublicOfferedWitness.PairProgram bound := do
  let _ ← DummyPrefix.source enough pool first pub fits (contexts before.1.1) before.1.2
    (DummyOfferedWitness.noncePrefix nonces position)
  PublicOfferedWitness.released enough pool first pub fits (contexts before.1.1) before.1.2
    (nonces position) result.2 (post before (some (position, result.1, result.2)))

/-- Only the game service sees the honest key. Repeated or disallowed
requests abort exactly as in the literal upstream interpreter. -/
def physical (key : ByteChainSecurity.Key) (choice : PublicOfferedWitness.Choice bound count)
    (prior : Transcript) : OracleComp (SharedBaseQueries.RawSpec bound) Outcome := do
  let before ← (SourceSigningPrephase.enrich enough contexts components pre).withQueryLog
  match choice with
  | none =>
    let pair ← PublicOfferedWitness.idle (post before none)
    pure (some (pair.1, pair.2, prior))
  | some (position, offered) =>
    let reply ← HonestRequestProgram.offered enough key offered prior
    match reply with
    | none => pure none
    | some (result, updated) =>
      let pair ← released enough pool first pub fits contexts nonces post before position result
      pure (some (pair.1, pair.2, updated))

private theorem finish_interpreted (key : ByteChainSecurity.Key)
    (program : PublicOfferedWitness.PairProgram bound) (prior : Transcript) :
    HonestRequestProgram.adversary enough key (PublicOfferedWitness.finish program) prior =
      (do let pair ← program; pure (some (pair.1, pair.2, prior))) := by
  unfold HonestRequestProgram.adversary PublicOfferedWitness.finish
  rw [HonestRequestProgram.base_append]
  rfl

/-- Exact program identity before selecting any oracle handler. It retains
all honest replies, the entire transcript, and both abort branches. -/
theorem interpreted (key : ByteChainSecurity.Key) (choice : PublicOfferedWitness.Choice bound count)
    (prior : Transcript) :
    HonestRequestProgram.adversary enough key
      (DummyOfferedWitness.tree enough pool first pub fits contexts components pre nonces post choice) prior =
      physical enough pool first pub fits contexts components pre nonces post key choice prior := by
  unfold HonestRequestProgram.adversary DummyOfferedWitness.tree physical
  rw [HonestRequestProgram.base_append]
  apply bind_congr
  intro before
  cases choice with
  | none => exact finish_interpreted enough key _ prior
  | some selected =>
    rcases selected with ⟨position, offered⟩
    rw [HonestRequestProgram.base_toBase]
    apply bind_congr
    intro response
    cases response with
    | none => rfl
    | some response =>
      rcases response with ⟨result, updated⟩
      simp only
      rw [HonestRequestProgram.base_append]
      simp only [released, bind_assoc]
      apply bind_congr
      intro ignored
      exact finish_interpreted enough key _ updated

section Absorb
variable (loader : OracleComp (SharedBaseQueries.RawSpec bound) Initial)
    (publicClient : Initial → OracleComp (SharedBaseQueries.RawSpec bound) Before)
    (setupQueries : Nat)
    (lengths : ∀ result ∈ support loader.withQueryLog, result.2.length = setupQueries)

include lengths in
/-- Absorbing setup does not expose its secret query labels to the public
post. Its actual log is removed by the proved exact setup length only. -/
theorem physical_absorb (key : ByteChainSecurity.Key) (choice : PublicOfferedWitness.Choice bound count)
    (prior : Transcript) :
    physical enough pool first pub fits contexts components (loader >>= publicClient) nonces
      (fun before release => post (GeneratedSourcePrephase.publicPrior setupQueries before) release)
      key choice prior =
      (loader >>= fun initial => physical enough pool first pub fits contexts components
        (publicClient initial) nonces post key choice prior) := by
  have enriched : SourceSigningPrephase.enrich enough contexts components (loader >>= publicClient) =
      loader >>= fun initial => SourceSigningPrephase.enrich enough contexts components (publicClient initial) := by
    simp only [SourceSigningPrephase.enrich, bind_assoc]
  unfold physical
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
  simp only [Prod.map_apply, id_eq]
  cases choice with
  | none => simp only [visible]
  | some selected =>
    rcases selected with ⟨position, offered⟩
    apply bind_congr
    intro response
    cases response with
    | none => rfl
    | some response =>
      rcases response with ⟨result, updated⟩
      simp only [released, visible]

end Absorb

section Generated
variable (publicPre : Bytecode.CommitmentPool → OracleComp (SharedBaseQueries.RawSpec bound) Before)
    (publicPost : Bytecode.CommitmentPool → PublicOfferedWitness.Prior bound Before →
      PublicOfferedWitness.Release count → WitnessBaseReduction.Program bound)
    (allFits : ∀ selectedPool, blockBound selectedPool first pub ≤ bound)
    (choices : HonestRequestGame.PublicKey → PublicOfferedWitness.Choice bound count)

/-- The public family sees only the public key. Honest root values remain
inside the separate service interpreter. -/
def family (publicKey : HonestRequestGame.PublicKey) : BaseTree bound :=
  let selectedPool := FullChallengeProgram.publicPool publicKey
  DummyOfferedWitness.tree enough selectedPool first pub (allFits selectedPool)
    contexts components (publicPre selectedPool) nonces (publicPost selectedPool) (choices publicKey)

/-- The actual113 loader replies determine the public key and pool used
by this same offered execution, before choosing any stateful handler. -/
theorem loaded_program (terminal : Input bound → Terminal) (roots : Fin 113 → Item) (prior : Transcript) :
    HonestRequestGame.program enough terminal roots
      (family enough first pub contexts components nonces publicPre publicPost allFits choices) prior =
      (do let replies ← GeneratedSourcePrephase.load (List.ofFn fun index => widen enough (roots index))
          let publicKey := HonestRequestGame.publicKey enough terminal (HonestRequestGame.tags replies)
          let selectedPool := GeneratedSetup.publicPool (GeneratedRecovered.terminalBytes terminal) replies
          let result ← physical enough selectedPool first pub (allFits selectedPool) contexts components
            (publicPre selectedPool) nonces (publicPost selectedPool) (roots, publicKey) (choices publicKey) prior
          pure ((roots, publicKey), result)) := by
  unfold HonestRequestGame.program
  apply bind_congr
  intro replies
  simp only [family, IdleGeneratedProgram.pool_eq]
  rw [interpreted]

/-- Generated setup can be absorbed into the actual prephase while the
post receives exactly its own public log, without the113 root receipts. -/
theorem generated_absorb (cells : Equiv.Perm KeyMaterial.Cell)
    (offsets : KeyMaterial.Cell → KeyMaterial.Offset) (terminal : Input bound → Terminal)
    (key : ByteChainSecurity.Key) (choice : PublicOfferedWitness.Choice bound count) (prior : Transcript) :
    physical enough pool first pub fits contexts components
      (GeneratedSourcePrephase.generated (by omega) cells offsets terminal publicPre) nonces
      (fun before release => post (GeneratedSourcePrephase.publicPrior 113 before) release) key choice prior =
      (GeneratedSourcePrephase.load (GeneratedSourcePrephase.rootInputs (by omega) cells offsets) >>= fun replies =>
        physical enough pool first pub fits contexts components
          (publicPre (GeneratedSetup.publicPool (GeneratedRecovered.terminalBytes terminal) replies))
          nonces post key choice prior) := by
  have result := physical_absorb enough pool first pub fits contexts components nonces post
    (GeneratedSourcePrephase.load (GeneratedSourcePrephase.rootInputs (by omega) cells offsets))
    (fun replies => publicPre (GeneratedSetup.publicPool (GeneratedRecovered.terminalBytes terminal) replies))
    (GeneratedSourcePrephase.rootInputs (by omega) cells offsets).length
    (SourcePrephaseProgram.load_length _) key choice prior
  rw [GeneratedSourcePrephase.rootInputs_length] at result
  exact result

end Generated

end PQSBImprove.Security.OfferedBaseProgram
