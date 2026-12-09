/- Transport the public decoder's original-root comparison through the
actual local-patch execution relation. Honest roots are outside the32-byte
patch domain; restored root values therefore fix the corresponding original
values. Global source equality remains a proved execution theorem. -/
import PQSBImprove.Security.CompletedWitnessBase
import PQSBImprove.Security.RestoredAcceptedSpend

noncomputable section
namespace PQSBImprove.Security.RestoredWitnessBase
open OracleComp OracleSpec Selection Segwit Transaction Sighash
open TypedHashChain ByteOracleDomains ByteDoubleHash Generator SigningWordFibers
open PublicWitnessPrograms LazyDoubleHash DeferredPrivateTables RoutingSafety Introspection.Malleable
open WitnessBaseReduction
variable {bound : Nat} {Value : Type}

/-- Reindex the return value without changing the actual parsed report or trace. -/
def evidenceAt {tables : FullTables bound} {references : Fin 113 → ReferenceOpening}
    {first : Nat} {pub : Bytes} {coins : UtxoSet} {candidate : Value → RawAcceptedPrefix.Candidate}
    {left right : RawAcceptedPrefix.Result bound candidate coins} (same : left = right)
    (proof : RawAcceptedPrefix.Evidence tables references first pub coins candidate right) :
    RawAcceptedPrefix.Evidence tables references first pub coins candidate left where
  original := proof.original
  reported := proof.reported
  returned := same.trans proof.returned
  prepared := proof.prepared
  locking := proof.locking
  wire := proof.wire
  scriptSig := proof.scriptSig
  count := proof.count
  bounded := proof.bounded
  trace := proof.trace
  valid := proof.valid
  interprets := proof.interprets

/-- The generated-root values supplied by the restored source suffice for
the public base event. The original recovered-source values are derived. -/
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
    ∀ tags : Fin 113 → Middle,
    (∀ position, (PatchedWitnessDecoder.typed restored).1 (key.1 position) = tags position) →
    (∀ gate position, CanonicalBlocks.responseEquiv.symm (words gate) ≠ tags position) →
    WinsFrom (fullScheme bound (by omega) (PatchedWitnessDecoder.base secrets)) (liftFull original) key
      (PublicOfferedWitness.finish (RecoveredWitnessBase.patchedDecoder (by omega) patch
        (RawWitnessAdapter.program pool coins (fun value => ⟨raw value, index value⟩) client))) prior := by
  dsimp only
  intro poolEq proof publicKey unique outside honest notDerived tags rootValues different
  have same := RecoveredPatchSource.final_byte_sources (by omega : 520 ≤ bound) alpha beta flat terminal
    selected words injective (SourcePostCompletion.checked large terminal pool first pub pubFits coins raw index client)
    cache consistent invariant firsts seconds good
  apply CompletedWitnessBase.patched large alpha beta flat terminal selected words injective pool first pub pubFits coins raw index
    client cache consistent invariant firsts seconds good references secrets key prior
    poolEq proof publicKey unique outside honest notDerived
  intro gate position
  let original : FullTables bound :=
    (CompletionExecution.byteSource (by omega : 32 ≤ bound)
      ((simulateQ (answer alpha beta flat) (SourceExecution.compileTyped (by omega : 520 ≤ bound) terminal
        (PublicWitnessPrograms.execute (by omega : 32 ≤ bound) (PublicPatchRouting.patch alpha selected words)
          (SourcePostCompletion.checked large terminal pool first pub pubFits coins raw index client)))).run cache).2,
      terminal)
  have originalValue := PatchedWitnessDecoder.root_unchanged (by omega : 520 ≤ bound)
    (PublicPatchRouting.patch alpha selected words) original (key.1 position) (outside position)
  dsimp only [original] at originalValue
  rw [same] at originalValue
  exact different gate position ∘ fun equal => equal.trans (originalValue.symm.trans (rootValues position))

/-- The actual restored post evidence supplies the verifier result and witness.
The required pure evaluation follows from the same final good cache. -/
theorem evidence (large : 4000000 ≤ bound)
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
    ∀ proof : RestoredAcceptedSpend.Evidence (by omega) restored references first pub coins
      (fun value => ⟨raw value, index value⟩) actual.1.1 (CausalByteHistory.unlabel (by omega) actual.1.2),
    key.2 = (fun position => embedTerminal (pool position)) →
    Function.Injective pool →
    (∀ position, (bytes (key.1 position)).length ≠ 32) →
    DerivableIndices.HonestRequests (liftTable (PatchedWitnessDecoder.typed restored)) key.1 prior →
    (¬ (WitnessPayloadDecoder.decode (OraclePrimitives.algorithms restored) pool proof.checked.reported.witness).Derivable
      (OraclePrimitives.algorithms restored) prior) →
    ∀ tags : Fin 113 → Middle,
    (∀ position, (PatchedWitnessDecoder.typed restored).1 (key.1 position) = tags position) →
    (∀ gate position, CanonicalBlocks.responseEquiv.symm (words gate) ≠ tags position) →
    WinsFrom (fullScheme bound (by omega) (PatchedWitnessDecoder.base secrets)) (liftFull original) key
      (PublicOfferedWitness.finish (RecoveredWitnessBase.patchedDecoder (by omega) patch
        (RawWitnessAdapter.program pool coins (fun value => ⟨raw value, index value⟩) client))) prior := by
  dsimp only
  intro poolEq proof publicKey unique outside honest notDerived tags rootValues different
  let rawPost := RawAcceptedPrefix.complete large terminal pool first pub pubFits coins
    (fun value => RawAcceptedPrefix.Candidate.mk (raw value) (index value)) (OracleScript.compile terminal client)
  have programs : compile bound (by omega) rawPost =
      SourceExecution.compileTyped (by omega) terminal
        (SourcePostCompletion.checked large terminal pool first pub pubFits coins raw index client) := by
    unfold SourceExecution.compileTyped
    rw [SourcePostCompletion.checked_compile]
  have goodRaw : (PrefixCounting.observation alpha beta
      (LocalPatchCache.flatPatch selected (PublicPatchRouting.values words) flat)
      (compile bound (by omega) rawPost)
      (RestoredPostCache.restore alpha beta
        (LocalPatchCache.flatPatch selected (PublicPatchRouting.values words) flat) (capture cache))).2.failed = false := by
    rw [programs]
    exact good
  have replay := RestoredPostCache.restored_byte_replay (by omega : 32 ≤ bound) alpha beta
    (LocalPatchCache.flatPatch selected (PublicPatchRouting.values words) flat) rawPost cache
    invariant consistent.first goodRaw
  dsimp only at replay
  rw [programs] at replay
  have evaluated := congrArg Prod.fst replay
  exact patched large alpha beta flat terminal selected words injective pool first pub pubFits coins raw index
    client cache consistent invariant firsts seconds good references secrets key prior poolEq
    (evidenceAt evaluated proof.checked) publicKey unique outside honest notDerived tags rootValues different

end PQSBImprove.Security.RestoredWitnessBase
