/- A public idle base adversary and its proof-only physical instrumentation.
The latter retains every discarded source attempt and an arbitrary checked
suffix. Static execution erases those actions exactly, including the final
base output and request transcript. Only the erased public program receives
the query bound; no lazy-cache erasure is asserted. -/
import PQSBImprove.Security.IdlePhysicalExecution
import PQSBImprove.Security.InstrumentedBaseReverse

noncomputable section
namespace PQSBImprove.Security.IdleBaseProgram
open OracleComp OracleSpec Selection Segwit Sighash CanonicalFields
open TypedHashChain ByteOracleDomains ByteDoubleHash Generator SigningWordFibers
open Introspection.Malleable WitnessBaseReduction

variable {bound count : Nat} {Before Value Aux : Type}
    (enough : 520 ≤ bound) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound) (contexts : Before → Context)
    (components : ∀ before, FullChallengeProgram.ComponentFits bound (contexts before))
    (pre : OracleComp (SharedBaseQueries.RawSpec bound) Before)
    (nonces : Fin count → SourceByteBounds.Nonce)
    (post : SourceExecution.Prior bound Before → OracleComp (SharedBaseQueries.RawSpec bound) Value)
    (project : SourceExecution.Prior bound Before → Value → WitnessBaseReduction.Output)
    (suffix : SourceExecution.Prior bound Before → Value → OracleComp (SharedBaseQueries.RawSpec bound) Aux)

def ordinary : PublicOfferedWitness.PairProgram bound := do
  let prior ← (SourceSigningPrephase.enrich enough contexts components pre).withQueryLog
  PublicOfferedWitness.idle (project prior <$> post prior)

def instrumented : PublicOfferedWitness.PairProgram bound := do
  let prior ← (SourceSigningPrephase.enrich enough contexts components pre).withQueryLog
  let _ ← DummyPrefix.source enough pool first pub fits (contexts prior.1.1) prior.1.2
    ((List.ofFn (id : Fin count → Fin count)).map nonces)
  PublicOfferedWitness.idle (do
    let value ← post prior
    let _ ← suffix prior value
    pure (project prior value))

/-- The instrumented client is the actual physical idle source followed
by the ordinary public decoder; hidden tables never construct its code. -/
theorem physical_eq : instrumented enough pool first pub fits contexts components pre nonces post project suffix =
    PublicOfferedWitness.idle (Prod.snd <$>
      IdlePhysicalExecution.physical enough pool first pub fits contexts components pre nonces
        (fun prior _ => do
          let value ← post prior
          let _ ← suffix prior value
          pure (project prior value))) := by
  simp only [instrumented, PublicOfferedWitness.idle, IdlePhysicalExecution.physical,
    bind_assoc, map_bind, map_pure, pure_bind]

/-- Erasure is restricted to a fixed oracle. It does not preserve a
stateful cache or discard any visible caller/decoder result. -/
theorem eval_eq (oracle : FullInput bound → Item) :
    evalWithAnswerFn (QueryImpl.ofFn oracle)
      (instrumented enough pool first pub fits contexts components pre nonces post project suffix) =
    evalWithAnswerFn (QueryImpl.ofFn oracle) (ordinary enough contexts components pre post project) := by
  simp only [instrumented, ordinary, PublicOfferedWitness.idle,
    evalWithAnswerFn_bind, evalWithAnswerFn_pure, evalWithAnswerFn_map]

theorem run_eq {K P : Type} (scheme : Scheme (FullInput bound) Item K P Selections Values 11)
    (oracle : FullInput bound → Item) (key : K) (prior : Transcript) :
    run scheme oracle key
      (PublicOfferedWitness.finish (instrumented enough pool first pub fits contexts components pre nonces post project suffix)) prior =
    run scheme oracle key
      (PublicOfferedWitness.finish (ordinary enough contexts components pre post project)) prior := by
  rw [PublicOfferedWitness.finish_run, PublicOfferedWitness.finish_run,
    eval_eq enough pool first pub fits contexts components pre nonces post project suffix]

/-- The proof-only suffix and scan have no place in the public adversary
budget. Its real pre/preread, post, and nineteen decoder reads are charged. -/
theorem ordinary_bound (preQueries postQueries : Nat)
    (preBound : IsTotalQueryBound pre preQueries)
    (postBound : ∀ prior, IsTotalQueryBound (post prior) postQueries) :
    (PublicOfferedWitness.finish (ordinary enough contexts components pre post project)).Within
      (preQueries + postQueries + 23) := by
  apply PublicOfferedWitness.finish_bound
  have beforeBound := (isTotalQueryBound_withQueryLog_iff _ _).mpr
    (SourceSigningPrephase.enrich_bound enough contexts components pre preQueries preBound)
  have afterBound : ∀ prior, IsTotalQueryBound
      (PublicOfferedWitness.idle (project prior <$> post prior)) (postQueries + 19) :=
    fun prior => PublicOfferedWitness.idle_bound _ _ ((isQueryBound_map_iff _ _ _ _ _).mpr (postBound prior))
  convert isTotalQueryBound_bind beforeBound afterBound using 1 <;> try rfl
  omega

/-- Every emitted opening is queried by the actual decoder, after all
instrumentation. This is the concrete premise of the reverse base law. -/
theorem final_reads (secrets : ProbComp (Fin 113 → Item)) (tables : FullTables bound)
    (key : ByteChainSecurity.Key) :
    BaseClassifierPublicReads.FinalReads enough secrets tables key
      (PublicOfferedWitness.finish
        (instrumented enough pool first pub fits contexts components pre nonces post project suffix)) := by
  apply BaseClassifierPublicReads.finish_reads
  intro position root same
  simp only [instrumented, evalWithAnswerFn_bind] at same
  simp only [instrumented, SourceScanTrace.rawLog_bind]
  apply List.mem_append_right
  apply List.mem_append_right
  exact BaseClassifierPublicReads.idle_reads enough tables _ position root same

/-- There are no signing requests in the idle tree. The original honest
interpreter executes precisely the public program and retains its prior. -/
theorem interpreted (key : ByteChainSecurity.Key) (prior : Transcript) :
    HonestRequestProgram.adversary enough key
      (PublicOfferedWitness.finish
        (instrumented enough pool first pub fits contexts components pre nonces post project suffix)) prior =
      (do let pair ← instrumented enough pool first pub fits contexts components pre nonces post project suffix
          pure (some (pair.1, pair.2, prior))) := by
  unfold HonestRequestProgram.adversary PublicOfferedWitness.finish
  rw [HonestRequestProgram.base_append]
  rfl

end PQSBImprove.Security.IdleBaseProgram
