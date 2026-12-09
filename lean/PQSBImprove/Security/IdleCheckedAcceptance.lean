/- Actual idle raw acceptance yields the ordinary public base event.
The final source is reconstructed from the same good completed execution;
the decoder repeats cached opening reads and leaves that cache unchanged.
The differing-script branch remains a literal collision in the actual raw
log. Generated-pool provenance is supplied by the separate root-retention
adapter, rather than assumed as a global oracle identity. -/
import PQSBImprove.Security.IdleDecoderCache
import PQSBImprove.Security.CompletedWitnessBase

noncomputable section
namespace PQSBImprove.Security.IdleCheckedAcceptance
open OracleComp OracleSpec Selection Segwit Transaction
open TypedHashChain ByteOracleDomains ByteDoubleHash LazyDoubleHash DeferredPrivateTables
open Introspection.Malleable WitnessBaseReduction

variable {bound : Nat} {Value : Type}
    (large : 4000000 ≤ bound)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (terminal : Input bound → Terminal) (references : Fin 113 → ReferenceOpening)
    (pool : Bytecode.CommitmentPool) {first : Nat} (supported : first ∈ [55, 56, 57, 58])
    (pub : Bytes) (pubFits : pub.length ≤ 75) (coins : UtxoSet)
    (raw : Value → Bytes) (index : Value → Nat)
    (client : OracleComp (SharedBaseQueries.RawSpec bound) Value)

local notation "checked" => SourcePostCompletion.checked large terminal pool first pub pubFits coins raw index client
local notation "actual" => PrefixCounting.observation alpha beta flat
  (SourceExecution.compileTyped (by omega : 520 ≤ bound) terminal checked) (empty _ _)
local notation "tables" => ((CompletionExecution.byteSource (by omega : 32 ≤ bound) actual.2, terminal) : FullTables bound)
local notation "candidate" => (fun value => RawAcceptedPrefix.Candidate.mk (raw value) (index value))
local notation "decoded" => PublicOfferedWitness.idle
  (CompletedWitnessBase.output large terminal pool first pub pubFits coins raw index client)
local notation "finished" => PrefixCounting.observation alpha beta flat
  (SourceExecution.compileTyped (by omega : 520 ≤ bound) terminal decoded) (empty _ _)

include supported in
/-- Accepted bytes determine the actual decoded pair, and every decoder
query reuses the completed verifier's cache. -/
theorem decode_from_evidence (good : actual.2.failed = false)
    (poolEq : pool = referencePool (OraclePrimitives.algorithms tables).scriptHash references)
    (proof : RawAcceptedPrefix.Evidence tables references first pub coins candidate
      (evalWithAnswerFn (QueryImpl.ofFn tables.1)
        (RawAcceptedPrefix.complete large terminal pool first pub pubFits coins candidate (OracleScript.compile terminal client)))) :
    (finished.1.1, finished.2) =
      (let payload := WitnessPayloadDecoder.decode (OraclePrimitives.algorithms tables) pool proof.reported.witness
       (payload.selections, payload.values), actual.2) := by
  have replay := CompletionExecution.byte_replay (by omega : 32 ≤ bound) alpha beta flat
    (OracleScript.compile terminal checked) good
  have returned := (congrArg (evalWithAnswerFn (QueryImpl.ofFn tables.1))
    (SourcePostCompletion.checked_compile large terminal pool first pub pubFits coins raw index client)).symm.trans
    (congrArg Prod.fst replay)
  have witness := RawWitnessAdapter.completed_output large tables references pool first pub pubFits coins candidate client proof
  rw [RawWitnessAdapter.program_eval] at witness
  have valueEq := congrArg Sigma.fst returned
  rw [RawAcceptedPrefix.original_result, OracleScript.compile_eval] at valueEq
  change evalWithAnswerFn (QueryImpl.ofFn (liftFull tables)) client = actual.1.1.1 at valueEq
  have outputEq : RawWitnessAdapter.output pool coins candidate actual.1.1.1 = ⟨pool, proof.reported.witness⟩ := by
    exact (congrArg (RawWitnessAdapter.output pool coins candidate) valueEq).symm.trans witness
  have cached := IdleDecoderCache.cached large alpha beta flat terminal references pool supported pub pubFits coins raw index
    (pure ()) (fun _ => client)
    (by simpa only [IdleDecoderCache.program, pure_bind] using good)
    (by simpa only [IdleDecoderCache.program, pure_bind] using poolEq)
    (by simpa only [IdleDecoderCache.program, pure_bind, evalWithAnswerFn_pure] using proof)
  change (simulateQ (answer alpha beta flat)
    (SourceExecution.compileTyped (by omega) terminal (WitnessPayloadDecoder.program pool proof.reported.witness))).run actual.2 =
    (WitnessPayloadDecoder.decode (OraclePrimitives.algorithms tables) pool proof.reported.witness, actual.2) at cached
  rw [← SourceExecution.forget_observation]
  simp only [PublicOfferedWitness.idle, CompletedWitnessBase.output, bind_map_left,
    SourceExecution.compileTyped_bind, SourceExecution.compileTyped_pure, simulateQ_bind, StateT.run_bind,
    simulateQ_pure, StateT.run_pure]
  rw [SourceExecution.forget_observation]
  change
    (let output := RawWitnessAdapter.output pool coins candidate actual.1.1.1
     let final := (simulateQ (answer alpha beta flat)
       (SourceExecution.compileTyped (by omega) terminal (WitnessPayloadDecoder.program output.pool output.witness))).run actual.2
     ((final.1.selections, final.1.values), final.2)) = _
  rw [outputEq]
  dsimp only
  rw [cached]

include supported in
/-- The source game's actual raw acceptance has no free semantic-trace
premise. Its only exceptional branch is a recorded raw hash collision. -/
theorem accepted (secrets : ProbComp (Fin 113 → Item)) (key : ByteChainSecurity.Key)
    (good : actual.2.failed = false) (accepts : actual.1.1.2.1 = true)
    (poolEq : pool = referencePool (OraclePrimitives.algorithms tables).scriptHash references)
    (publicKey : key.2 = fun index => embedTerminal (pool index)) (unique : Function.Injective pool) :
    RawCollisionBound.Collision (CausalByteHistory.unlabel (by omega) actual.1.2) ∨
      (finished.2 = actual.2 ∧ finished.2.failed = false ∧
        BaseClassifier.accepted (by omega) secrets
          (liftFull (CompletionExecution.byteSource (by omega) finished.2, terminal))
          (key, some (finished.1.1.1, finished.1.1.2, Requests.empty))) := by
  have replay := CompletionExecution.byte_replay (by omega : 32 ≤ bound) alpha beta flat
    (OracleScript.compile terminal checked) good
  have returned := (congrArg (evalWithAnswerFn (QueryImpl.ofFn tables.1))
    (SourcePostCompletion.checked_compile large terminal pool first pub pubFits coins raw index client)).symm.trans
    (congrArg Prod.fst replay)
  have relabeled := congrArg (CausalByteHistory.unlabel (by omega : 32 ≤ bound)) (congrArg Prod.snd replay)
  simp only [CausalByteHistory.unlabel_relabel] at relabeled
  have logged := (congrArg (fun program => tableQueryLog program tables.1)
    (SourcePostCompletion.checked_compile large terminal pool first pub pubFits coins raw index client)).symm.trans relabeled
  have checkedTrue : (evalWithAnswerFn (QueryImpl.ofFn tables.1)
      (RawAcceptedPrefix.complete large terminal pool first pub pubFits coins candidate (OracleScript.compile terminal client))).2.1 = true := by
    rw [returned]
    exact accepts
  rcases RawAcceptedPrefix.evidence large tables references pool poolEq supported pub pubFits coins candidate
      (OracleScript.compile terminal client) checkedTrue with collision | proof
  · exact Or.inl (by rwa [logged] at collision)
  · obtain ⟨proof⟩ := proof
    have decodedEq := decode_from_evidence large alpha beta flat terminal references pool supported pub pubFits coins raw index client
      good poolEq proof
    have cacheEq := congrArg Prod.snd decodedEq
    have pairEq := congrArg Prod.fst decodedEq
    refine Or.inr ⟨cacheEq, cacheEq ▸ good, ?_⟩
    rw [cacheEq]
    change (fullScheme bound (by omega) (PatchedWitnessDecoder.base secrets)).verify (liftFull tables) key.2
      finished.1.1.1 finished.1.1.2 = true ∧
      (finished.1.1.1, finished.1.1.2) ∉
        (fullScheme bound (by omega) (PatchedWitnessDecoder.base secrets)).mall (liftFull tables) key.2 Requests.empty
    rw [show (finished.1.1.1, finished.1.1.2) = finished.1.1 from rfl, pairEq]
    constructor
    · rw [PublicOfferedWitness.full_verify, publicKey]
      exact IdleAcceptedWitness.permissive_verified (OraclePrimitives.algorithms tables) pool unique
        proof.reported.prepared.context first pub proof.reported.witness
        (WitnessPayloadDecoder.bounded_of_items _ proof.bounded) proof.trace (by simpa only [← poolEq] using proof.valid) secrets
    · rw [Scheme.mall_empty]
      exact Set.notMem_empty _

end PQSBImprove.Security.IdleCheckedAcceptance
