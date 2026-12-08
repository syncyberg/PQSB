/- Absorbing setup into a source prephase is an equality of oracle programs,
not merely a fixed-table observation. Internal logs and any stateful handler
therefore agree, while the public post client sees only its own prior log. -/
import PQSBImprove.Security.GeneratedSourcePrephase

namespace PQSBImprove.Security.SourcePrephaseProgram
open OracleComp OracleSpec Selection Sighash Sighash.CanonicalFields TypedHashChain ByteDoubleHash

variable {bound count : Nat} {Initial Before After Payload : Type}

theorem load_length (inputs : List (Input bound)) (result : List Middle × QueryLog (SharedBaseQueries.RawSpec bound))
    (present : result ∈ support (GeneratedSourcePrephase.load inputs).withQueryLog) : result.2.length = inputs.length := by
  induction inputs generalizing result with
  | nil =>
    simp only [GeneratedSourcePrephase.load, withQueryLog_pure, mem_support_pure_iff] at present
    subst result
    rfl
  | cons input rest ih =>
    simp only [GeneratedSourcePrephase.load, withQueryLog_bind, withQueryLog_query, bind_assoc,
      pure_bind, withQueryLog_pure, map_pure, Prod.map_apply, id_eq, List.append_nil] at present
    simp only [map_eq_bind_pure_comp, Function.comp_def, mem_support_bind_iff, mem_support_pure_iff] at present
    obtain ⟨value, _, returned, found, equal⟩ := present
    obtain ⟨tail, found, returnedEq⟩ := found
    subst returned
    have length := ih tail found
    subst result
    simpa only [Prod.map_apply, id_eq, List.cons_append, List.nil_append, List.length_cons] using congrArg Nat.succ length

variable (enough : 520 ≤ bound) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound) (contexts : Before → Context)
    (components : ∀ before, FullChallengeProgram.ComponentFits bound (contexts before))
    (loader : OracleComp (SharedBaseQueries.RawSpec bound) Initial)
    (publicClient : Initial → OracleComp (SharedBaseQueries.RawSpec bound) Before)
    (setupQueries : Nat)
    (lengths : ∀ result ∈ support loader.withQueryLog, result.2.length = setupQueries)
    (accept : Generator.SigningWordFibers.WordBlock → Option Payload)
    (nonces : Fin count → SourceByteBounds.Nonce)
    (post : SourceExecution.Prior bound Before → SourceExecution.Release count Payload →
      OracleComp (SharedBaseQueries.RawSpec bound) After)

include lengths in
/-- The equality holds against arbitrary adaptive stateful handlers. Every
internal setup query is preserved exactly once. -/
theorem client_eq :
    (fun result => (GeneratedSourcePrephase.publicPrior setupQueries result.1, result.2)) <$>
      SourceExecution.client enough pool first pub fits contexts components (loader >>= publicClient) accept nonces
        (fun prior release => post (GeneratedSourcePrephase.publicPrior setupQueries prior) release) =
      (loader >>= fun initial => SourceExecution.client enough pool first pub fits contexts components
        (publicClient initial) accept nonces post) := by
  have enriched : SourceSigningPrephase.enrich enough contexts components (loader >>= publicClient) =
      loader >>= fun initial => SourceSigningPrephase.enrich enough contexts components (publicClient initial) := by
    simp only [SourceSigningPrephase.enrich, bind_assoc]
  unfold SourceExecution.client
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
  simp only [Prod.map_apply, id_eq, visible, SourceExecution.scanClient]

theorem load_client_eq (inputs : List (Input bound))
    (loadedClient : List Middle → OracleComp (SharedBaseQueries.RawSpec bound) Before) :
    (fun result => (GeneratedSourcePrephase.publicPrior inputs.length result.1, result.2)) <$>
      SourceExecution.client enough pool first pub fits contexts components
        (GeneratedSourcePrephase.load inputs >>= loadedClient) accept nonces
        (fun prior release => post (GeneratedSourcePrephase.publicPrior inputs.length prior) release) =
      (GeneratedSourcePrephase.load inputs >>= fun values => SourceExecution.client enough pool first pub fits
        contexts components (loadedClient values) accept nonces post) :=
  client_eq enough pool first pub fits contexts components _ loadedClient inputs.length
    (load_length inputs) accept nonces post

/-- The actual generated loader supplies its exact length on every program
path, even for stateful replies or a later failed cache. -/
theorem generated_client_eq (cells : Equiv.Perm Generator.KeyMaterial.Cell)
    (offsets : Generator.KeyMaterial.Cell → Generator.KeyMaterial.Offset)
    (terminal : Input bound → Terminal)
    (publicPre : Bytecode.CommitmentPool → OracleComp (SharedBaseQueries.RawSpec bound) Before) :
    (fun result => (GeneratedSourcePrephase.publicPrior 113 result.1, result.2)) <$>
      SourceExecution.client enough pool first pub fits contexts components
        (GeneratedSourcePrephase.generated (by omega) cells offsets terminal publicPre) accept nonces
        (fun prior release => post (GeneratedSourcePrephase.publicPrior 113 prior) release) =
      (GeneratedSourcePrephase.load (GeneratedSourcePrephase.rootInputs (by omega) cells offsets) >>= fun values =>
        SourceExecution.client enough pool first pub fits contexts components
          (publicPre (GeneratedSetup.publicPool (GeneratedRecovered.terminalBytes terminal) values)) accept nonces post) := by
  have result := load_client_eq enough pool first pub fits contexts components
      accept nonces post (GeneratedSourcePrephase.rootInputs (by omega) cells offsets)
      (fun values => publicPre (GeneratedSetup.publicPool (GeneratedRecovered.terminalBytes terminal) values))
  rw [GeneratedSourcePrephase.rootInputs_length] at result
  exact result

end PQSBImprove.Security.SourcePrephaseProgram
