/- The physical generated-key signing service is driven only by the actual
113 SHA replies. The public pre/post clients receive the derived public
pool and their own prior/release data; alpha is not an executable program
parameter. Equality with the honest-view model is a proved specialization,
not a hidden-table interface supplied to the public caller. -/
import PQSBImprove.Security.PhysicalSourceBudget
import PQSBImprove.Security.SourcePrephaseProgram
import PQSBImprove.Security.HonestRequestGame

namespace PQSBImprove.Security.GeneratedPhysicalProgram
open OracleComp OracleSpec Introspection.Malleable Introspection.Script
open Selection Segwit Sighash CanonicalFields TypedHashChain ByteDoubleHash
open Generator SigningWordFibers ConstructionRequests

def reply (setup : GuardedSigning.Setup) (values : List Middle) (entry : Entry) : Value :=
  if entry.2 = 0 then .inl (HonestOracleLocality.roots setup.cells setup.noise entry.1)
  else .inr (embedMiddle (HonestRequestGame.tags values entry.1))

def payload (setup : GuardedSigning.Setup) (values : List Middle) (assignment : Assignment) : Payload :=
  ⟨assignment, fun slot => reply setup values (selections assignment slot)⟩

def attempt (level : SourceSimulation.Level) (setup : GuardedSigning.Setup)
    (values : List Middle) (words : WordBlock) : Option GeneralPayload.Payload :=
  (NonceSearch.checkedAttempt setup.cells setup.noise (SourceSimulation.lengths level) words).map
    (fun output => GeneralPayload.embed (payload setup values (GuardedSigning.assignmentOfList output)))

variable {bound : Nat} (enough : 520 ≤ bound) (secrets : ProbComp (Fin 113 → Item))
    (alpha : Outside32 bound → Middle) (terminal : Input bound → Terminal) (setup : GuardedSigning.Setup)

/-- Both legal request depths return the literal generated opening or its
actual loaded SHA tag. No oracle value outside those roots is inspected. -/
theorem reply_actual (slot : Fin 11) (entry : Entry) :
    reply setup (List.ofFn (GeneratedPool.tags (by omega : 60 ≤ bound) setup.cells setup.noise alpha)) entry =
      (base secrets).sign (GeneratedSourceExecution.oracle enough alpha terminal)
        (GeneratedSourceExecution.key enough alpha terminal setup.cells setup.noise) slot entry := by
  rcases entry with ⟨index, depth⟩
  fin_cases depth
  · rfl
  · change (Sum.inr (embedMiddle (HonestRequestGame.tags (List.ofFn _) index)) : Value) =
      .inr (embedMiddle ((HonestOracleLocality.view enough alpha (GeneratedRecovered.terminalBytes terminal)).1
        (HonestOracleLocality.roots setup.cells setup.noise index)))
    rw [HonestRequestGame.tags_ofFn, HonestOracleLocality.view_root]

theorem payload_actual (assignment : Assignment) :
    payload setup (List.ofFn (GeneratedPool.tags (by omega : 60 ≤ bound) setup.cells setup.noise alpha)) assignment =
      honestPayload secrets (GeneratedSourceExecution.oracle enough alpha terminal)
        (GeneratedSourceExecution.key enough alpha terminal setup.cells setup.noise) assignment := by
  unfold payload honestPayload
  congr 1
  funext slot
  exact reply_actual enough secrets alpha terminal setup slot (selections assignment slot)

theorem attempt_actual (level : SourceSimulation.Level) :
    attempt level setup (List.ofFn (GeneratedPool.tags (by omega : 60 ≤ bound) setup.cells setup.noise alpha)) =
      GeneratedSourceExecution.attempt enough secrets level alpha terminal setup.cells setup.noise := by
  funext words
  simp only [attempt, GeneratedSourceExecution.attempt, payload_actual enough secrets alpha terminal setup]

section Program
variable {Before After : Type} {count : Nat}
    (level : SourceSimulation.Level) (pub : Bytes)
    (fits : ∀ pool, blockBound pool (55 + level.val) pub ≤ bound)
    (contexts : Before → Context)
    (components : ∀ before, FullChallengeProgram.ComponentFits bound (contexts before))
    (publicPre : Bytecode.CommitmentPool → OracleComp (SharedBaseQueries.RawSpec bound) Before)
    (nonces : Fin count → SourceByteBounds.Nonce)
    (publicPost : Bytecode.CommitmentPool → SourceExecution.Prior bound Before →
      SourceExecution.Release count GeneralPayload.Payload → OracleComp (SharedBaseQueries.RawSpec bound) After)

def continuation (terminal : Input bound → Terminal) (setup : GuardedSigning.Setup) (values : List Middle) :
    OracleComp (SharedBaseQueries.RawSpec bound)
      (SourceExecution.Prior bound Before × SourceExecution.Release count GeneralPayload.Payload × After) :=
  let pool := GeneratedSetup.publicPool (GeneratedRecovered.terminalBytes terminal) values
  SourceExecution.client enough pool (55 + level.val) pub (fits pool) contexts components
    (publicPre pool) (attempt level setup values) nonces (publicPost pool)

def program (terminal : Input bound → Terminal) (setup : GuardedSigning.Setup) :
    OracleComp (SharedBaseQueries.RawSpec bound)
      (SourceExecution.Prior bound Before × SourceExecution.Release count GeneralPayload.Payload × After) :=
  GeneratedSourcePrephase.load (GeneratedSourcePrephase.rootInputs (by omega : 60 ≤ bound) setup.cells setup.noise) >>=
    continuation enough level pub fits contexts components publicPre nonces publicPost terminal setup

/-- Specializing only the actual root-reply list yields the existing
physical source client with its exact ordered first-success payload. -/
theorem continuation_actual (alpha : Outside32 bound → Middle) (terminal : Input bound → Terminal)
    (setup : GuardedSigning.Setup) :
    continuation enough level pub fits contexts components publicPre nonces publicPost terminal setup
      (List.ofFn (GeneratedPool.tags (by omega : 60 ≤ bound) setup.cells setup.noise alpha)) =
      SourceExecution.client enough (GeneratedSourceExecution.pool enough alpha terminal setup.cells setup.noise)
        (55 + level.val) pub (fits _) contexts components
        (publicPre (GeneratedSourceExecution.pool enough alpha terminal setup.cells setup.noise))
        (GeneratedSourceExecution.attempt enough secrets level alpha terminal setup.cells setup.noise) nonces
        (publicPost (GeneratedSourceExecution.pool enough alpha terminal setup.cells setup.noise)) := by
  unfold continuation
  rw [GeneratedSetup.publicPool_ofFn, attempt_actual enough secrets alpha terminal setup level]
  rfl

theorem continuation_bound (terminal : Input bound → Terminal) (setup : GuardedSigning.Setup) (values : List Middle)
    (preQueries postQueries : Nat) (preBound : ∀ pool, IsTotalQueryBound (publicPre pool) preQueries)
    (postBound : ∀ pool prior released, IsTotalQueryBound (publicPost pool prior released) postQueries) :
    IsTotalQueryBound (continuation enough level pub fits contexts components publicPre nonces publicPost terminal setup values)
      (preQueries + 4 + 20 * count + postQueries) :=
  PhysicalSourceBudget.client_bound enough _ _ pub (fits _) contexts components _ (attempt level setup values) nonces _
    preQueries postQueries (preBound _) (postBound _)

theorem program_bound (terminal : Input bound → Terminal) (setup : GuardedSigning.Setup)
    (preQueries postQueries : Nat) (preBound : ∀ pool, IsTotalQueryBound (publicPre pool) preQueries)
    (postBound : ∀ pool prior released, IsTotalQueryBound (publicPost pool prior released) postQueries) :
    IsTotalQueryBound (program enough level pub fits contexts components publicPre nonces publicPost terminal setup)
      (113 + (preQueries + 4 + 20 * count + postQueries)) := by
  unfold program
  have loader := GeneratedSourcePrephase.load_bound (GeneratedSourcePrephase.rootInputs (by omega : 60 ≤ bound) setup.cells setup.noise)
  rw [GeneratedSourcePrephase.rootInputs_length] at loader
  exact isTotalQueryBound_bind loader (fun values => continuation_bound enough level pub fits contexts components publicPre nonces publicPost
    terminal setup values preQueries postQueries preBound postBound)

/-- Fixing only the terminal table leaves the literal original byte SHA
root loader followed by its actual reply-dependent continuation. -/
theorem program_compile (terminal : Input bound → Terminal) (setup : GuardedSigning.Setup) :
    OracleScript.compile terminal (program enough level pub fits contexts components publicPre nonces publicPost terminal setup) =
      GeneratedRecovered.client (by omega : 60 ≤ bound) setup.cells setup.noise (fun values =>
        OracleScript.compile terminal
          (continuation enough level pub fits contexts components publicPre nonces publicPost terminal setup values)) := by
  simp only [program, OracleScript.compile, simulateQ_bind]
  rw [show simulateQ (OracleScript.route terminal)
    (GeneratedSourcePrephase.load (GeneratedSourcePrephase.rootInputs (by omega : 60 ≤ bound) setup.cells setup.noise)) =
      GeneratedPool.rawScan (GeneratedSourcePrephase.rootInputs (by omega : 60 ≤ bound) setup.cells setup.noise)
    from GeneratedSourcePrephase.compile_load terminal _]
  rfl

theorem compiled_bound (terminal : Input bound → Terminal) (setup : GuardedSigning.Setup)
    (preQueries postQueries : Nat) (preBound : ∀ pool, IsTotalQueryBound (publicPre pool) preQueries)
    (postBound : ∀ pool prior released, IsTotalQueryBound (publicPost pool prior released) postQueries) :
    IsTotalQueryBound (OracleScript.compile terminal
      (program enough level pub fits contexts components publicPre nonces publicPost terminal setup))
      (113 + (preQueries + 4 + 20 * count + postQueries)) :=
  OracleScript.compile_budget terminal _ _
    (program_bound enough level pub fits contexts components publicPre nonces publicPost terminal setup preQueries postQueries preBound postBound)

end Program
end PQSBImprove.Security.GeneratedPhysicalProgram
