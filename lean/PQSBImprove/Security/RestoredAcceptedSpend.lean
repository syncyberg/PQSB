/- Accepted raw spends replayed from the restored post cache. The single
post-only recovered source supplies the actual verifier result, parsed
witness, all33 checks and charged metadata. Every selected digest has its
two raw SHA receipts in that same post transcript. Earlier scan replies
are not treated as post queries, and no prediction exclusion is transported
through receipt deletion. -/
import PQSBImprove.Security.RestoredGeneratedSource
import PQSBImprove.Security.RawAcceptedPrefix

namespace PQSBImprove.Security.RestoredAcceptedSpend
open OracleComp OracleSpec Selection Segwit Sighash Transaction Generator
open TypedHashChain ByteOracleDomains ByteDoubleHash LazyDoubleHash DeferredPrivateTables CausalByteHistory

variable {bound : Nat} {Value : Type}

def Receipts (enough : 32 ≤ bound) (source : Input bound → Middle) (log : QueryLog (byteSpec bound))
    (metadata : CompletionExecution.Metadata bound) : Prop :=
  ∀ input ∈ metadata.requests,
    (⟨input, source input⟩ : Sigma (byteSpec bound)) ∈ log ∧
      (⟨encoded enough (source input), source (encoded enough (source input))⟩ : Sigma (byteSpec bound)) ∈ log

structure Evidence (enough : 32 ≤ bound) (tables : FullTables bound) (references : Fin 113 → ReferenceOpening)
    (first : Nat) (pub : Bytes) (coins : UtxoSet) (candidate : Value → RawAcceptedPrefix.Candidate)
    (result : RawAcceptedPrefix.Result bound candidate coins) (log : QueryLog (byteSpec bound)) where
  checked : RawAcceptedPrefix.Evidence tables references first pub coins candidate result
  receipts : Receipts enough tables.1 log checked.reported.metadata

theorem Evidence.witness_receipts (enough : 32 ≤ bound) (tables : FullTables bound)
    (references : Fin 113 → ReferenceOpening) (first : Nat) (pub : Bytes) (coins : UtxoSet)
    (candidate : Value → RawAcceptedPrefix.Candidate) (result : RawAcceptedPrefix.Result bound candidate coins)
    (log : QueryLog (byteSpec bound)) (proof : Evidence enough tables references first pub coins candidate result log)
    (input : Bytes) (member : input ∈ WitnessLocality.byteQueries (OraclePrimitives.algorithms tables)
      proof.checked.reported.prepared.context references first pub proof.checked.trace) :
    ∃ actual : Input bound, bytes actual = input ∧
      (⟨actual, tables.1 actual⟩ : Sigma (byteSpec bound)) ∈ log ∧
      (⟨encoded enough (tables.1 actual), tables.1 (encoded enough (tables.1 actual))⟩ : Sigma (byteSpec bound)) ∈ log := by
  rw [← proof.checked.interprets.1] at member
  obtain ⟨actual, present, same⟩ := List.mem_map.mp member
  exact ⟨actual, same, proof.receipts actual (List.mem_append_left _ present)⟩

theorem Evidence.canonical_receipts (enough : 32 ≤ bound) (tables : FullTables bound)
    (references : Fin 113 → ReferenceOpening) (first : Nat) (pub : Bytes) (coins : UtxoSet)
    (candidate : Value → RawAcceptedPrefix.Candidate) (result : RawAcceptedPrefix.Result bound candidate coins)
    (log : QueryLog (byteSpec bound)) (proof : Evidence enough tables references first pub coins candidate result log)
    (gate : Fin 9) :
    ∃ actual : Input bound, bytes actual = FixedQueries.queryBytes (OraclePrimitives.algorithms tables).hash256
      proof.checked.reported.prepared.context (referencePool (OraclePrimitives.algorithms tables).scriptHash references)
      first pub (gate, 1) ∧
      (⟨actual, tables.1 actual⟩ : Sigma (byteSpec bound)) ∈ log ∧
      (⟨encoded enough (tables.1 actual), tables.1 (encoded enough (tables.1 actual))⟩ : Sigma (byteSpec bound)) ∈ log := by
  apply proof.witness_receipts
  exact List.mem_map.mpr ⟨(gate, 1), WitnessLocality.canonical_mem _ gate, rfl⟩

theorem Evidence.component_receipts (enough : 32 ≤ bound) (tables : FullTables bound)
    (references : Fin 113 → ReferenceOpening) (first : Nat) (pub : Bytes) (coins : UtxoSet)
    (candidate : Value → RawAcceptedPrefix.Candidate) (result : RawAcceptedPrefix.Result bound candidate coins)
    (log : QueryLog (byteSpec bound)) (proof : Evidence enough tables references first pub coins candidate result log)
    (input : Bytes) (member : input ∈ ComponentDependencies.inputs proof.checked.reported.prepared.context) :
    ∃ actual : Input bound, bytes actual = input ∧
      (⟨actual, tables.1 actual⟩ : Sigma (byteSpec bound)) ∈ log ∧
      (⟨encoded enough (tables.1 actual), tables.1 (encoded enough (tables.1 actual))⟩ : Sigma (byteSpec bound)) ∈ log := by
  obtain ⟨actual, present, same⟩ := proof.checked.reported.metadata.includes_component _ _ _ _ _ _
    proof.checked.interprets input member
  exact ⟨actual, same, proof.receipts actual present⟩

/-- The actual accepted trace gives the finite witness locality predicate,
or preserves the concrete opening/tag authentication exception. Its prior
request list is still quantified by LocalOutcome, never a future disclosure. -/
theorem Evidence.locality (enough : 32 ≤ bound) (tables : FullTables bound)
    (references : Fin 113 → ReferenceOpening) {first : Nat} (supported : first ∈ [55, 56, 57, 58])
    (pub : Bytes) (coins : UtxoSet) (candidate : Value → RawAcceptedPrefix.Candidate)
    (result : RawAcceptedPrefix.Result bound candidate coins) (log : QueryLog (byteSpec bound))
    (proof : Evidence enough tables references first pub coins candidate result log) :
    (OracleSoundness.Authenticated (OraclePrimitives.algorithms tables) proof.checked.trace
      proof.checked.reported.prepared.context references first pub proof.checked.reported.witness ∧
      WitnessLocality.LocalOutcome (OraclePrimitives.algorithms tables) proof.checked.trace
        proof.checked.reported.prepared.context references first pub proof.checked.reported.witness) ∨
    OpeningCollision (OraclePrimitives.algorithms tables).scriptHash references proof.checked.trace.frames ∨
      OracleSoundness.TagCollision (OraclePrimitives.algorithms tables) references proof.checked.reported.witness := by
  rcases OracleSoundness.authenticate_or_collision (OraclePrimitives.algorithms tables) proof.checked.trace
    proof.checked.reported.prepared.context references supported pub proof.checked.reported.witness proof.checked.valid with authenticated | collision
  · exact Or.inl ⟨authenticated, WitnessLocality.authenticated_locality _ _ _ _ _ _ _ proof.checked.valid authenticated⟩
  · exact Or.inr collision

/-- Pure table execution derives both the accepted trace and all metadata
receipts; there is no supplied witness trace or metadata interpretation. -/
theorem table_evidence (large : 4000000 ≤ bound) (tables : FullTables bound)
    (references : Fin 113 → ReferenceOpening) (pool : Bytecode.CommitmentPool)
    (poolEq : pool = referencePool (OraclePrimitives.algorithms tables).scriptHash references)
    {first : Nat} (supported : first ∈ [55, 56, 57, 58]) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (coins : UtxoSet) (candidate : Value → RawAcceptedPrefix.Candidate) (client : OracleComp (byteSpec bound) Value)
    (accepted : (evalWithAnswerFn (QueryImpl.ofFn tables.1)
      (RawAcceptedPrefix.complete large tables.2 pool first pub pubFits coins candidate client)).2.1 = true) :
    RawCollisionBound.Collision (tableQueryLog
      (RawAcceptedPrefix.complete large tables.2 pool first pub pubFits coins candidate client) tables.1) ∨
    Nonempty (Evidence (by omega) tables references first pub coins candidate
      (evalWithAnswerFn (QueryImpl.ofFn tables.1)
        (RawAcceptedPrefix.complete large tables.2 pool first pub pubFits coins candidate client))
      (tableQueryLog (RawAcceptedPrefix.complete large tables.2 pool first pub pubFits coins candidate client) tables.1)) := by
  rcases RawAcceptedPrefix.evidence large tables references pool poolEq supported pub pubFits coins candidate client accepted with collision | checked
  · exact Or.inl collision
  · obtain ⟨checked⟩ := checked
    right
    refine ⟨⟨checked, ?_⟩⟩
    intro input selected
    apply ComponentCompletion.completed_receipts (by omega) RawAcceptedPrefix.requests
      (RawAcceptedPrefix.program large tables.2 pool first pub pubFits coins candidate client) tables.1 input
    rw [← RawAcceptedPrefix.complete_eval large tables pool first pub pubFits coins candidate client, checked.returned]
    simpa only [RawAcceptedPrefix.requests, RawCheckedMetadata.requests, Option.toList_some,
      List.flatMap_cons, List.flatMap_nil, List.append_nil] using selected

attribute [local irreducible] RawAcceptedPrefix.complete PrefixCounting.observation

/-- One source reconstructed from this final-good restored execution replays
its exact return and log. No consistency of the old prefix with a patched
flat table is assumed. -/
theorem recovered (large : 4000000 ≤ bound) (terminal : Input bound → Terminal)
    (references : Fin 113 → ReferenceOpening) (pool : Bytecode.CommitmentPool)
    {first : Nat} (supported : first ∈ [55, 56, 57, 58]) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (coins : UtxoSet) (candidate : Value → RawAcceptedPrefix.Candidate) (client : OracleComp (byteSpec bound) Value)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (cache : Cache (Outside32 bound) Middle) (valid : cache.Invariant)
    (compatible : RestoredPostCache.FirstCompatible alpha cache) :
    let actual := PrefixCounting.observation alpha beta flat
      (compile bound (by omega) (RawAcceptedPrefix.complete large terminal pool first pub pubFits coins candidate client))
      (RestoredPostCache.restore alpha beta flat (RoutingSafety.capture cache))
    let tables : FullTables bound := (CompletionExecution.byteSource (by omega) actual.2, terminal)
    actual.2.failed = false → actual.1.1.2.1 = true →
      pool = referencePool (OraclePrimitives.algorithms tables).scriptHash references →
      RawCollisionBound.Collision (unlabel (by omega) actual.1.2) ∨
        Nonempty (Evidence (by omega) tables references first pub coins candidate actual.1.1 (unlabel (by omega) actual.1.2)) := by
  dsimp only
  intro good accepted poolEq
  let post := RawAcceptedPrefix.complete large terminal pool first pub pubFits coins candidate client
  let actual := PrefixCounting.observation alpha beta flat (compile bound (by omega) post)
    (RestoredPostCache.restore alpha beta flat (RoutingSafety.capture cache))
  let tables : FullTables bound := (CompletionExecution.byteSource (by omega) actual.2, terminal)
  have replay := RestoredPostCache.restored_byte_replay (by omega : 32 ≤ bound)
    alpha beta flat post cache valid compatible good
  have resultEq : evalWithAnswerFn (QueryImpl.ofFn tables.1) post = actual.1.1 := congrArg Prod.fst replay
  have logEq : tableQueryLog post tables.1 = unlabel (by omega) actual.1.2 := by
    have same := congrArg (unlabel (by omega : 32 ≤ bound)) (congrArg Prod.snd replay)
    simpa only [unlabel_relabel] using same
  have acceptedSource : (evalWithAnswerFn (QueryImpl.ofFn tables.1) post).2.1 = true := by
    rw [resultEq]
    exact accepted
  have conclusion := table_evidence large tables references pool poolEq supported pub pubFits coins candidate client acceptedSource
  change RawCollisionBound.Collision (tableQueryLog post tables.1) ∨
    Nonempty (Evidence (by omega) tables references first pub coins candidate
      (evalWithAnswerFn (QueryImpl.ofFn tables.1) post) (tableQueryLog post tables.1)) at conclusion
  rw [resultEq, logEq] at conclusion
  exact conclusion

/-- Generated setup discharges the post source's public-pool premise from
actual prior root receipts. Only this restored suffix is replayed by that
source; the old prefix may have used a different beta/flat table. -/
theorem generated (large : 4000000 ≤ bound) (terminal : Input bound → Terminal)
    (cells : Equiv.Perm KeyMaterial.Cell) (offsets : KeyMaterial.Cell → KeyMaterial.Offset)
    {Before : Type} (before : List Middle → OracleComp (byteSpec bound) Before)
    {first : Nat} (supported : first ∈ [55, 56, 57, 58]) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (coins : UtxoSet) (candidate : Value → RawAcceptedPrefix.Candidate) (client : OracleComp (byteSpec bound) Value)
    (alpha : Outside32 bound → Middle) (oldBeta : Middle → Middle) (oldFlat : Outside32 bound → Middle)
    (beta : Middle → Middle) (flat : Outside32 bound → Middle) :
    let enough : 60 ≤ bound := Nat.le_trans (by decide : 60 ≤ 4000000) large
    let small : 32 ≤ bound := Nat.le_trans (by decide : 32 ≤ 4000000) large
    let pool := GeneratedPool.pool enough cells offsets alpha (GeneratedRecovered.terminalBytes terminal)
    let cache := (PrefixCounting.observation alpha oldBeta oldFlat
      (compile bound small (GeneratedRecovered.client enough cells offsets before)) (empty _ _)).2
    let post := RawAcceptedPrefix.complete large terminal pool first pub pubFits coins candidate client
    let actual := PrefixCounting.observation alpha beta flat (compile bound small post)
      (RestoredPostCache.restore alpha beta flat (RoutingSafety.capture cache))
    let tables : FullTables bound := (CompletionExecution.byteSource small actual.2, terminal)
    actual.2.failed = false → actual.1.1.2.1 = true →
      RawCollisionBound.Collision (unlabel small actual.1.2) ∨
        Nonempty (Evidence small tables (ReferenceKeys.references cells offsets) first pub coins candidate
          actual.1.1 (unlabel small actual.1.2)) := by
  dsimp only
  intro good accepted
  apply recovered large terminal (ReferenceKeys.references cells offsets) _ supported pub pubFits coins candidate client
    alpha beta flat _ (RestoredGeneratedSource.prefix_invariant (by omega) cells offsets before alpha oldBeta oldFlat)
    (RestoredGeneratedSource.prefix_consistent (by omega) cells offsets before alpha oldBeta oldFlat).first good accepted
  exact (RestoredGeneratedSource.recovered_pool (by omega : 60 ≤ bound) cells offsets before alpha oldBeta oldFlat beta flat
    (RawAcceptedPrefix.complete large terminal _ first pub pubFits coins candidate client) good
    (GeneratedRecovered.terminalBytes terminal)).symm

/-- The actual verifier, emitted metadata and one completion are charged.
The original caller's full result is retained throughout. -/
theorem query_bound (large : 4000000 ≤ bound) (terminal : Input bound → Terminal)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (coins : UtxoSet) (candidate : Value → RawAcceptedPrefix.Candidate) (client : OracleComp (byteSpec bound) Value)
    (queries : Nat) (bounded : IsTotalQueryBound client queries) :
    IsTotalQueryBound (RawAcceptedPrefix.complete large terminal pool first pub pubFits coins candidate client) (queries + 80068) :=
  RawAcceptedPrefix.complete_budget large terminal pool first pub pubFits coins candidate client queries bounded

end PQSBImprove.Security.RestoredAcceptedSpend
