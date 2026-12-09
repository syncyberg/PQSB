/- The actual completed accepted post supplies the same public witness used
by the bounded original base adversary. The verifier/completion is proof
instrumentation: its static return is erased, while all cache statements
refer to its real execution. Programmed-word equality with an honest tag is
excluded only by the explicit concrete inequalities supplied by raw receipts. -/
import PQSBImprove.Security.AcceptedDecoderCache
import PQSBImprove.Security.RecoveredWitnessBase
import PQSBImprove.Security.RecoveredTagDisjoint

noncomputable section
namespace PQSBImprove.Security.CompletedWitnessBase
open OracleComp OracleSpec Selection Segwit Transaction Sighash
open TypedHashChain ByteOracleDomains ByteDoubleHash Generator SigningWordFibers
open PublicWitnessPrograms LazyDoubleHash DeferredPrivateTables RoutingSafety Introspection.Malleable
open WitnessBaseReduction

variable {bound : Nat} {Value : Type}

/-- The witness is parsed only from the actual caller's raw result. The
proof-service suffix retains all actual verification/completion queries. -/
def output (large : 4000000 ≤ bound) (terminal : Input bound → Terminal)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (coins : UtxoSet) (raw : Value → Bytes) (index : Value → Nat)
    (client : OracleComp (SharedBaseQueries.RawSpec bound) Value) : Program bound :=
  (fun value => RawWitnessAdapter.output pool coins (fun value => ⟨raw value, index value⟩) value.1) <$>
    SourcePostCompletion.checked large terminal pool first pub pubFits coins raw index client

/-- Only the static result is erased. This is not a lazy-cache or log law. -/
theorem output_eval (large : 4000000 ≤ bound) (terminal : Input bound → Terminal)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (coins : UtxoSet) (raw : Value → Bytes) (index : Value → Nat)
    (client : OracleComp (SharedBaseQueries.RawSpec bound) Value) (oracle : FullInput bound → Item) :
    evalWithAnswerFn (QueryImpl.ofFn oracle) (output large terminal pool first pub pubFits coins raw index client) =
      evalWithAnswerFn (QueryImpl.ofFn oracle)
        (RawWitnessAdapter.program pool coins (fun value => ⟨raw value, index value⟩) client) := by
  simp only [output, SourcePostCompletion.checked, evalWithAnswerFn_map, evalWithAnswerFn_bind,
    evalWithAnswerFn_pure, RawWitnessAdapter.program]

/-- The exact instrumented and bounded public post have the same original
base event under every static full table and every prior transcript. -/
theorem wins_iff (large : 4000000 ≤ bound) (patch : Patch) (tables : FullTables bound)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (coins : UtxoSet) (raw : Value → Bytes) (index : Value → Nat)
    (client : OracleComp (SharedBaseQueries.RawSpec bound) Value)
    (secrets : ProbComp (Fin 113 → Item)) (key : ByteChainSecurity.Key) (prior : Transcript) :
    WinsFrom (fullScheme bound (by omega) (PatchedWitnessDecoder.base secrets)) (liftFull tables) key
      (PublicOfferedWitness.finish (RecoveredWitnessBase.patchedDecoder (by omega) patch
        (output large tables.2 pool first pub pubFits coins raw index client))) prior ↔
    WinsFrom (fullScheme bound (by omega) (PatchedWitnessDecoder.base secrets)) (liftFull tables) key
      (PublicOfferedWitness.finish (RecoveredWitnessBase.patchedDecoder (by omega) patch
        (RawWitnessAdapter.program pool coins (fun value => ⟨raw value, index value⟩) client))) prior := by
  rw [PublicOfferedWitness.finish_wins, PublicOfferedWitness.finish_wins,
    RecoveredWitnessBase.patchedDecoder_eval, RecoveredWitnessBase.patchedDecoder_eval, output_eval]

/-- Actual restored evidence and actual original-source reconstruction give
the bounded public base event. No source equality, output equality, semantic
trace validity, or hash-collision exclusion is inserted as a replacement for
an executed witness. The remaining concrete tag inequalities are the same
nine-by113 inequalities proved from visible raw receipts. -/
theorem patched (large : 4000000 ≤ bound)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (terminal : Input bound → Terminal) (selected : Fin 9 → Outside32 bound) (words : WordBlock)
    (injective : Function.Injective selected)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (coins : UtxoSet) (raw : Value → Bytes) (index : Value → Nat)
    (client : OracleComp (SharedBaseQueries.RawSpec bound) Value)
    (cache : Cache (Outside32 bound) Middle) (consistent : Consistent alpha beta flat cache)
    (invariant : cache.Invariant)
    (firsts : ∀ gate, cache.first (selected gate) = some (alpha (selected gate)))
    (seconds : ∀ gate, (cache.second (alpha (selected gate))).isSome = true)
    (good : (PrefixCounting.observation alpha beta (LocalPatchCache.flatPatch selected (PublicPatchRouting.values words) flat)
      (SourceExecution.compileTyped (by omega) terminal
        (SourcePostCompletion.checked large terminal pool first pub pubFits coins raw index client))
      (RestoredPostCache.restore alpha beta (LocalPatchCache.flatPatch selected (PublicPatchRouting.values words) flat)
        (capture cache))).2.failed = false)
    (references : Fin 113 → ReferenceOpening) (secrets : ProbComp (Fin 113 → Item))
    (key : ByteChainSecurity.Key) (prior : Transcript) :
    let checked := SourcePostCompletion.checked large terminal pool first pub pubFits coins raw index client
    let patch := PublicPatchRouting.patch alpha selected words
    let old := (simulateQ (answer alpha beta flat)
      (SourceExecution.compileTyped (by omega) terminal (PublicWitnessPrograms.execute (by omega) patch checked))).run cache
    let actual := PrefixCounting.observation alpha beta (LocalPatchCache.flatPatch selected (PublicPatchRouting.values words) flat)
      (SourceExecution.compileTyped (by omega) terminal checked)
      (RestoredPostCache.restore alpha beta (LocalPatchCache.flatPatch selected (PublicPatchRouting.values words) flat) (capture cache))
    let original : FullTables bound := (CompletionExecution.byteSource (by omega) old.2, terminal)
    let restored : FullTables bound := (CompletionExecution.byteSource (by omega) actual.2, terminal)
    pool = referencePool (OraclePrimitives.algorithms restored).scriptHash references →
    ∀ proof : RawAcceptedPrefix.Evidence restored references first pub coins (fun value => ⟨raw value, index value⟩)
      (evalWithAnswerFn (QueryImpl.ofFn restored.1)
        (RawAcceptedPrefix.complete large terminal pool first pub pubFits coins (fun value => ⟨raw value, index value⟩)
          (OracleScript.compile terminal client))),
    key.2 = (fun position => embedTerminal (pool position)) →
    Function.Injective pool →
    (∀ position, (bytes (key.1 position)).length ≠ 32) →
    DerivableIndices.HonestRequests (liftTable (PatchedWitnessDecoder.typed restored)) key.1 prior →
    (¬ (WitnessPayloadDecoder.decode (OraclePrimitives.algorithms restored) pool proof.reported.witness).Derivable
      (OraclePrimitives.algorithms restored) prior) →
    (∀ gate position, CanonicalBlocks.responseEquiv.symm (words gate) ≠
      (PatchedWitnessDecoder.typed original).1 (key.1 position)) →
    WinsFrom (fullScheme bound (by omega) (PatchedWitnessDecoder.base secrets)) (liftFull original) key
      (PublicOfferedWitness.finish (RecoveredWitnessBase.patchedDecoder (by omega) patch
        (RawWitnessAdapter.program pool coins (fun value => ⟨raw value, index value⟩) client))) prior := by
  dsimp only
  intro poolEq proof publicKey unique outside honest notDerived different
  have same := RecoveredPatchSource.final_byte_sources (by omega : 520 ≤ bound) alpha beta flat terminal
    selected words injective (SourcePostCompletion.checked large terminal pool first pub pubFits coins raw index client)
    cache consistent invariant firsts seconds good
  have returned := RawWitnessAdapter.completed_output large _ references pool first pub pubFits coins
    (fun value => ⟨raw value, index value⟩) client proof
  have result := RecoveredWitnessBase.decoded_wins_or_equalTag (by omega : 520 ≤ bound)
    (PublicPatchRouting.patch alpha selected words) _ _ same
    (RawWitnessAdapter.program pool coins (fun value => ⟨raw value, index value⟩) client)
    ⟨pool, proof.reported.witness⟩ returned secrets key publicKey unique proof.reported.prepared.context first pub
    (WitnessPayloadDecoder.bounded_of_items proof.reported.witness proof.bounded) proof.trace
    (Eq.mp (congrArg (fun selectedPool => proof.trace.Valid _ selectedPool first pub proof.reported.witness)
      poolEq.symm) proof.valid) outside prior honest notDerived
  exact result.resolve_right (RecoveredTagDisjoint.of_values (by omega) _ _ _ key.1
    (fun position => (PatchedWitnessDecoder.typed _).1 (key.1 position)) (fun _ => rfl) different)

end PQSBImprove.Security.CompletedWitnessBase
