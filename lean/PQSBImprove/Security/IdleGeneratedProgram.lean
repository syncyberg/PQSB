/- The idle public base interpreter retains the actual generated-root
loader. Its public key and commitment pool are two encodings of the same
actual replies. Absorbing that loader into the physical prephase preserves
the whole oracle program while exposing only the public client's own log.
No private table, root vector, or setup transcript enters the public tree. -/
import PQSBImprove.Security.IdleBaseProgram
import PQSBImprove.Security.SourcePrephaseProgram

noncomputable section
namespace PQSBImprove.Security.IdleGeneratedProgram
open OracleComp OracleSpec Selection Segwit Sighash CanonicalFields
open TypedHashChain ByteOracleDomains ByteDoubleHash Generator SigningWordFibers
open Introspection.Malleable WitnessBaseReduction

variable {bound count : Nat} {Initial Before Value Aux After : Type}

/-- The public key used by the base game decodes to the exact physical
commitment pool, even for a malformed-length reply list. -/
theorem pool_eq (enough : 520 ≤ bound) (terminal : Input bound → Terminal) (values : List Middle) :
    FullChallengeProgram.publicPool (HonestRequestGame.publicKey enough terminal (HonestRequestGame.tags values)) =
      GeneratedSetup.publicPool (GeneratedRecovered.terminalBytes terminal) values := by
  funext index
  simp only [FullChallengeProgram.publicPool, HonestRequestGame.publicKey,
    FullChallengeProgram.decodeTerminal_embed, GeneratedSetup.publicPool]
  have tags : HonestRequestGame.tags values index = GeneratedSetup.tagValues values index := rfl
  rw [tags]
  exact (GeneratedSourceExecution.terminalBytes_input terminal
    (widen enough (embedMiddle (GeneratedSetup.tagValues values index)))).symm

section Absorb
variable (enough : 520 ≤ bound) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound) (contexts : Before → Context)
    (components : ∀ before, FullChallengeProgram.ComponentFits bound (contexts before))
    (loader : OracleComp (SharedBaseQueries.RawSpec bound) Initial)
    (publicClient : Initial → OracleComp (SharedBaseQueries.RawSpec bound) Before)
    (setupQueries : Nat)
    (lengths : ∀ result ∈ support loader.withQueryLog, result.2.length = setupQueries)
    (nonces : Fin count → SourceByteBounds.Nonce)
    (post : SourceExecution.Prior bound Before → SourceExecution.Release count GeneralPayload.Payload →
      OracleComp (SharedBaseQueries.RawSpec bound) After)

include lengths in
/-- This is an equality before choosing any stateful oracle handler. The
loader is executed once and its exact log length is proved on all paths. -/
theorem physical_absorb :
    (fun result => (GeneratedSourcePrephase.publicPrior setupQueries result.1, result.2)) <$>
      IdlePhysicalExecution.physical enough pool first pub fits contexts components (loader >>= publicClient) nonces
        (fun prior release => post (GeneratedSourcePrephase.publicPrior setupQueries prior) release) =
      (loader >>= fun initial => IdlePhysicalExecution.physical enough pool first pub fits contexts components
        (publicClient initial) nonces post) := by
  have enriched : SourceSigningPrephase.enrich enough contexts components (loader >>= publicClient) =
      loader >>= fun initial => SourceSigningPrephase.enrich enough contexts components (publicClient initial) := by
    simp only [SourceSigningPrephase.enrich, bind_assoc]
  unfold IdlePhysicalExecution.physical
  rw [enriched, withQueryLog_bind]
  conv_rhs => rw [← FlatQueryLog.forget_log loader, bind_map_left]
  simp only [map_bind, bind_assoc, bind_map_left, map_pure]
  apply bind_congr_of_forall_mem_support
  intro loaded present
  have length := lengths loaded present
  apply bind_congr
  rintro ⟨value, log⟩
  have visible : GeneratedSourcePrephase.publicPrior setupQueries (value, loaded.2 ++ log) = (value, log) := by
    rw [GeneratedSourcePrephase.publicPrior, ← length, List.drop_left]
  simp only [Prod.map_apply, id_eq, visible]

end Absorb

section Generated
variable (enough : 520 ≤ bound) (first : Nat) (pub : Bytes)
    (fits : ∀ pool, blockBound pool first pub ≤ bound) (contexts : Before → Context)
    (components : ∀ before, FullChallengeProgram.ComponentFits bound (contexts before))
    (pre : Bytecode.CommitmentPool → OracleComp (SharedBaseQueries.RawSpec bound) Before)
    (nonces : Fin count → SourceByteBounds.Nonce)
    (post : Bytecode.CommitmentPool → SourceExecution.Prior bound Before → OracleComp (SharedBaseQueries.RawSpec bound) Value)
    (project : Bytecode.CommitmentPool → SourceExecution.Prior bound Before → Value → WitnessBaseReduction.Output)
    (suffix : (Input bound → Terminal) → Bytecode.CommitmentPool → SourceExecution.Prior bound Before → Value →
      OracleComp (SharedBaseQueries.RawSpec bound) Aux)

def family (terminal : Input bound → Terminal) (publicKey : HonestRequestGame.PublicKey) : BaseTree bound :=
  let pool := FullChallengeProgram.publicPool publicKey
  PublicOfferedWitness.finish
    (IdleBaseProgram.instrumented enough pool first pub (fits pool) contexts components (pre pool) nonces
      (post pool) (project pool) (suffix terminal pool))

/-- The interpreter's executable suffix is determined by actual loader
replies. The roots occur solely in the internal key, never in the family. -/
theorem loaded_program (terminal : Input bound → Terminal) (roots : Fin 113 → Item) (prior : Transcript) :
    HonestRequestGame.program enough terminal roots
      (family enough first pub fits contexts components pre nonces post project suffix terminal) prior =
      (do let replies ← GeneratedSourcePrephase.load (List.ofFn fun index => widen enough (roots index))
          let pool := GeneratedSetup.publicPool (GeneratedRecovered.terminalBytes terminal) replies
          let pair ← IdleBaseProgram.instrumented enough pool first pub (fits pool) contexts components (pre pool) nonces
            (post pool) (project pool) (suffix terminal pool)
          pure ((roots, HonestRequestGame.publicKey enough terminal (HonestRequestGame.tags replies)),
            some (pair.1, pair.2, prior))) := by
  unfold HonestRequestGame.program
  apply bind_congr
  intro replies
  simp only [family, pool_eq]
  rw [IdleBaseProgram.interpreted]
  simp only [bind_assoc, pure_bind]

/-- Concrete generated roots preserve the exact 113-query setup prefix. -/
theorem generated_physical (pool : Bytecode.CommitmentPool) (cells : Equiv.Perm KeyMaterial.Cell)
    (offsets : KeyMaterial.Cell → KeyMaterial.Offset) (terminal : Input bound → Terminal)
    (after : SourceExecution.Prior bound Before → SourceExecution.Release count GeneralPayload.Payload →
      OracleComp (SharedBaseQueries.RawSpec bound) After) :
    (fun result => (GeneratedSourcePrephase.publicPrior 113 result.1, result.2)) <$>
      IdlePhysicalExecution.physical enough pool first pub (fits pool) contexts components
        (GeneratedSourcePrephase.generated (by omega) cells offsets terminal pre) nonces
        (fun prior release => after (GeneratedSourcePrephase.publicPrior 113 prior) release) =
      (GeneratedSourcePrephase.load (GeneratedSourcePrephase.rootInputs (by omega) cells offsets) >>= fun replies =>
        IdlePhysicalExecution.physical enough pool first pub (fits pool) contexts components
          (pre (GeneratedSetup.publicPool (GeneratedRecovered.terminalBytes terminal) replies)) nonces after) := by
  have result := physical_absorb enough pool first pub (fits pool) contexts components
    (GeneratedSourcePrephase.load (GeneratedSourcePrephase.rootInputs (by omega) cells offsets))
    (fun replies => pre (GeneratedSetup.publicPool (GeneratedRecovered.terminalBytes terminal) replies))
    (GeneratedSourcePrephase.rootInputs (by omega) cells offsets).length
    (SourcePrephaseProgram.load_length _) nonces after
  rw [GeneratedSourcePrephase.rootInputs_length] at result
  exact result

end Generated
end PQSBImprove.Security.IdleGeneratedProgram
