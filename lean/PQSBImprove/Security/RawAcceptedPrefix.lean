/- Append the charged raw verifier and one completion to an arbitrary
original byte client. The original return value and dynamically chosen raw
transaction/index remain in the result. The actual final good cache supplies
the reconstructed SHA interpretation; no metadata correctness or completed
execution is supplied as an assumption. Generated-pool equality is a separate
setup-locality obligation, not inferred from reconstruction alone. -/
import PQSBImprove.Security.RawCheckedMetadata

set_option maxRecDepth 4096

namespace PQSBImprove.Security.RawAcceptedPrefix
open OracleComp OracleSpec Selection Segwit Transaction Sighash
open TypedHashChain ByteOracleDomains ByteDoubleHash CompletionExecution WitnessLocality
open LazyDoubleHash CausalByteHistory

structure Candidate where
  raw : Bytes
  index : Nat

abbrev Result (bound : Nat) {Value : Type} (candidate : Value → Candidate) (coins : UtxoSet) :=
  (value : Value) × RawCheckedMetadata.Result bound (candidate value).raw (candidate value).index coins

variable {bound : Nat} {Value : Type}

/-- The caller's complete result is retained; only its designated candidate
bytes/index are passed to the actual parser and native-P2WSH verifier. -/
def program (large : 4000000 ≤ bound) (terminal : Input bound → Terminal)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (coins : UtxoSet) (candidate : Value → Candidate) (client : OracleComp (byteSpec bound) Value) :
    OracleComp (byteSpec bound) (Result bound candidate coins) := do
  let value ← client
  let checked ← RawCheckedMetadata.program large terminal pool first pub pubFits
    (candidate value).raw (candidate value).index coins
  pure ⟨value, checked⟩

def requests {candidate : Value → Candidate} {coins : UtxoSet} (result : Result bound candidate coins) :
    List (Input bound) := RawCheckedMetadata.requests result.2

theorem requests_bound {candidate : Value → Candidate} {coins : UtxoSet} (result : Result bound candidate coins) :
    (requests result).length ≤ 29 := RawCheckedMetadata.requests_bound result.2

def complete (large : 4000000 ≤ bound) (terminal : Input bound → Terminal)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (coins : UtxoSet) (candidate : Value → Candidate) (client : OracleComp (byteSpec bound) Value) :
    OracleComp (byteSpec bound) (Result bound candidate coins) :=
  shaComplete (by omega) requests (program large terminal pool first pub pubFits coins candidate client)

attribute [local irreducible] fullBytes RawCheckedMetadata.program

theorem program_budget (large : 4000000 ≤ bound) (terminal : Input bound → Terminal)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (coins : UtxoSet) (candidate : Value → Candidate) (client : OracleComp (byteSpec bound) Value)
    (queries : Nat) (bounded : IsTotalQueryBound client queries) :
    IsTotalQueryBound (program large terminal pool first pub pubFits coins candidate client) (queries + 80010) := by
  apply isTotalQueryBound_bind bounded (n₂ := 80010)
  intro value
  exact isTotalQueryBound_bind
    (RawCheckedMetadata.program_budget large terminal pool first pub pubFits
      (candidate value).raw (candidate value).index coins) (n₂ := 0) (fun _ => by trivial)

theorem complete_budget (large : 4000000 ≤ bound) (terminal : Input bound → Terminal)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (coins : UtxoSet) (candidate : Value → Candidate) (client : OracleComp (byteSpec bound) Value)
    (queries : Nat) (bounded : IsTotalQueryBound client queries) :
    IsTotalQueryBound (complete large terminal pool first pub pubFits coins candidate client) (queries + 80068) := by
  simpa only [complete, Nat.add_assoc, Nat.reduceAdd, Nat.reduceMul] using ComponentCompletion.completion_bound (by omega) requests
    (program large terminal pool first pub pubFits coins candidate client) (queries + 80010) 29
    (program_budget large terminal pool first pub pubFits coins candidate client queries bounded) requests_bound

theorem program_eval (large : 4000000 ≤ bound) (tables : FullTables bound)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (coins : UtxoSet) (candidate : Value → Candidate) (client : OracleComp (byteSpec bound) Value) :
    evalWithAnswerFn (QueryImpl.ofFn tables.1) (program large tables.2 pool first pub pubFits coins candidate client) =
      let value := evalWithAnswerFn (QueryImpl.ofFn tables.1) client
      ⟨value, evalWithAnswerFn (QueryImpl.ofFn tables.1)
        (RawCheckedMetadata.program large tables.2 pool first pub pubFits (candidate value).raw (candidate value).index coins)⟩ := by
  simp only [program, evalWithAnswerFn_bind, evalWithAnswerFn_pure]

theorem complete_eval (large : 4000000 ≤ bound) (tables : FullTables bound)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (coins : UtxoSet) (candidate : Value → Candidate) (client : OracleComp (byteSpec bound) Value) :
    evalWithAnswerFn (QueryImpl.ofFn tables.1) (complete large tables.2 pool first pub pubFits coins candidate client) =
      evalWithAnswerFn (QueryImpl.ofFn tables.1) (program large tables.2 pool first pub pubFits coins candidate client) :=
  sha_complete_eval (by omega) requests _ tables.1

/-- The entire dynamically selected completed verifier is a suffix of the
same original raw execution, including its two script-hash receipts. -/
theorem complete_log (large : 4000000 ≤ bound) (tables : FullTables bound)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (coins : UtxoSet) (candidate : Value → Candidate) (client : OracleComp (byteSpec bound) Value) :
    tableQueryLog (complete large tables.2 pool first pub pubFits coins candidate client) tables.1 =
      let value := evalWithAnswerFn (QueryImpl.ofFn tables.1) client
      tableQueryLog client tables.1 ++ tableQueryLog
        (RawCheckedMetadata.complete large tables.2 pool first pub pubFits (candidate value).raw (candidate value).index coins) tables.1 := by
  simp only [complete, RawCheckedMetadata.complete, sha_complete_log]
  rw [program_eval]
  simp only [program, tableQueryLog_bind, tableQueryLog_pure, List.append_nil, requests, List.append_assoc]

/-- The original client's private data are retained as the first component. -/
theorem original_result (large : 4000000 ≤ bound) (tables : FullTables bound)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (coins : UtxoSet) (candidate : Value → Candidate) (client : OracleComp (byteSpec bound) Value) :
    (evalWithAnswerFn (QueryImpl.ofFn tables.1) (complete large tables.2 pool first pub pubFits coins candidate client)).1 =
      evalWithAnswerFn (QueryImpl.ofFn tables.1) client := by
  rw [complete_eval, program_eval]

/-- A generic constructor supports optional reports: only the actually
returned metadata must be present, and the completion is never duplicated. -/
noncomputable def from_report {Result : Type} (enough : 32 ≤ bound)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (requested : Result → List (Input bound)) (client : OracleComp (byteSpec bound) Result)
    (terminal : Input bound → Terminal)
    (context : Context) (references : Fin 113 → ReferenceOpening) (first : Nat) (pub : Bytes) (trace : WitnessTrace)
    (metadata : Metadata bound)
    (good : (PrefixCounting.observation alpha beta flat
      (compile bound enough (shaComplete enough requested client)) (empty _ _)).2.failed = false)
    (present : metadata.requests = requested (PrefixCounting.observation alpha beta flat
      (compile bound enough (shaComplete enough requested client)) (empty _ _)).1.1)
    (checked : metadata.Interprets
      (OraclePrimitives.algorithms (byteSource enough (PrefixCounting.observation alpha beta flat
        (compile bound enough (shaComplete enough requested client)) (empty _ _)).2, terminal))
      context references first pub trace)
    (fits : CanonicalFields.blockBound (referencePool
      (OraclePrimitives.algorithms (byteSource enough (PrefixCounting.observation alpha beta flat
        (compile bound enough (shaComplete enough requested client)) (empty _ _)).2, terminal)).scriptHash references)
      first pub ≤ bound) :
    AcceptedPrefix.Completion bound Result
      (OraclePrimitives.algorithms (byteSource enough (PrefixCounting.observation alpha beta flat
        (compile bound enough (shaComplete enough requested client)) (empty _ _)).2, terminal))
      context references first pub trace := by
  let result := PrefixCounting.observation alpha beta flat
    (compile bound enough (shaComplete enough requested client)) (empty _ _)
  let source := byteSource enough result.2
  let tables : FullTables bound := (source, terminal)
  let actual := OraclePrimitives.algorithms tables
  let pool := referencePool actual.scriptHash references
  let partition := CanonicalBlocks.splitTable bound pool first pub fits (CanonicalBlocks.wordTable bound flat)
  have returned := completed_replay enough alpha beta flat requested client good
  change ((evalWithAnswerFn (QueryImpl.ofFn source) client,
    relabel enough (tableQueryLog (shaComplete enough requested client) source)), result.2) = result at returned
  have sameValue := congrArg (fun observation => observation.1.1) returned
  change evalWithAnswerFn (QueryImpl.ofFn source) client = result.1.1 at sameValue
  change metadata.Interprets actual context references first pub trace at checked
  have componentsBound := metadata.component_bounded actual context references first pub trace checked
  have requestsEq : metadata.requests = requested (evalWithAnswerFn (QueryImpl.ofFn source) client) := by
    rw [sameValue]
    exact present
  refine { enough := enough
           client := client
           requested := requested
           source := source
           sameSource := algorithms_source source actual.ripemd160
           alpha := alpha
           beta := beta
           fits := fits
           outside := partition.1
           answers := partition.2
           cache := result.2
           returned := ?_
           good := good
           bounded := query_bounded actual.hash256 context pool first pub fits
           included := ?_
           componentBound := componentsBound
           components := ?_ }
  · have flatEq : PrefixCounting.flat bound pool first pub fits partition.1 partition.2 = flat :=
      partition_reconstruct pool first pub fits flat
    exact returned.trans (congrArg (fun table => PrefixCounting.observation alpha beta table
      (compile bound enough (shaComplete enough requested client)) (empty _ _)) flatEq.symm)
  · intro query member
    rw [← requestsEq]
    apply metadata.includes_witness actual context references first pub trace checked
    exact List.mem_map.mpr ⟨query, member, rfl⟩
  · intro input member
    rw [← requestsEq]
    obtain ⟨actualInput, included, bytesEq⟩ := metadata.includes_component actual context references first pub trace checked input member
    have same : actualInput = ofBytes input (componentsBound input member) := bytes_injective bound bytesEq
    rwa [← same]

/-- Every field is tied to the actual retained result and raw parser. -/
structure Evidence (tables : FullTables bound) (references : Fin 113 → ReferenceOpening)
    (first : Nat) (pub : Bytes) (coins : UtxoSet) (candidate : Value → Candidate)
    (result : Result bound candidate coins) where
  original : Value
  reported : RawCheckedMetadata.Report bound (candidate original).raw (candidate original).index coins
  returned : result = ⟨original, (true, some reported)⟩
  prepared : prepare (candidate original).raw (candidate original).index coins = some reported.prepared
  locking : reported.prepared.output.script = p2wsh (OraclePrimitives.algorithms tables).sha256
    (fullBytes (referencePool (OraclePrimitives.algorithms tables).scriptHash references) first pub)
  wire : reported.prepared.wire = reported.witness.reverse ++
    [fullBytes (referencePool (OraclePrimitives.algorithms tables).scriptHash references) first pub]
  scriptSig : reported.prepared.input.scriptSig = []
  count : reported.prepared.wire.length = 45
  bounded : Resources.ItemsBounded reported.witness
  trace : WitnessTrace
  valid : trace.Valid ((OraclePrimitives.algorithms tables).environment reported.prepared.context)
    (referencePool (OraclePrimitives.algorithms tables).scriptHash references) first pub reported.witness
  interprets : reported.metadata.Interprets (OraclePrimitives.algorithms tables)
    reported.prepared.context references first pub trace

/-- The table execution supplies the accepted trace and interpreted report;
an exceptional P2WSH collision remains in the same whole-client raw log. -/
theorem evidence (large : 4000000 ≤ bound) (tables : FullTables bound)
    (references : Fin 113 → ReferenceOpening) (pool : Bytecode.CommitmentPool)
    (poolEq : pool = referencePool (OraclePrimitives.algorithms tables).scriptHash references)
    {first : Nat} (supported : first ∈ [55, 56, 57, 58]) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (coins : UtxoSet) (candidate : Value → Candidate) (client : OracleComp (byteSpec bound) Value)
    (accepted : (evalWithAnswerFn (QueryImpl.ofFn tables.1)
      (complete large tables.2 pool first pub pubFits coins candidate client)).2.1 = true) :
    RawCollisionBound.Collision (tableQueryLog (complete large tables.2 pool first pub pubFits coins candidate client) tables.1) ∨
    Nonempty (Evidence tables references first pub coins candidate
      (evalWithAnswerFn (QueryImpl.ofFn tables.1) (complete large tables.2 pool first pub pubFits coins candidate client))) := by
  let value := evalWithAnswerFn (QueryImpl.ofFn tables.1) client
  have returned : evalWithAnswerFn (QueryImpl.ofFn tables.1)
      (complete large tables.2 pool first pub pubFits coins candidate client) =
      ⟨value, evalWithAnswerFn (QueryImpl.ofFn tables.1)
        (RawCheckedMetadata.complete large tables.2
          (referencePool (OraclePrimitives.algorithms tables).scriptHash references) first pub pubFits
          (candidate value).raw (candidate value).index coins)⟩ := by
    rw [complete_eval, program_eval, RawCheckedMetadata.complete_eval, poolEq]
  have rawAccepted : (evalWithAnswerFn (QueryImpl.ofFn tables.1)
      (RawCheckedMetadata.complete large tables.2 (referencePool (OraclePrimitives.algorithms tables).scriptHash references)
        first pub pubFits (candidate value).raw (candidate value).index coins)).1 = true := by
    rwa [returned] at accepted
  rcases RawCheckedMetadata.complete_classify large tables references supported pub pubFits
    (candidate value).raw (candidate value).index coins rawAccepted with collision | reported
  · apply Or.inl
    rw [complete_log, poolEq]
    obtain ⟨left, right, answer, seenLeft, seenRight, distinct⟩ := collision
    exact ⟨left, right, answer, List.mem_append_right _ seenLeft, List.mem_append_right _ seenRight, distinct⟩
  · obtain ⟨report, trace, present, found, locking, wire, empty, count, bounded, valid, interpreted⟩ := reported
    apply Or.inr
    refine ⟨⟨value, report, ?_, found, locking, wire, empty, count, bounded, trace, valid, interpreted⟩⟩
    rw [returned]
    apply congrArg (Sigma.mk value)
    exact Prod.ext rawAccepted present

def observation (large : 4000000 ≤ bound) (terminal : Input bound → Terminal)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (coins : UtxoSet) (candidate : Value → Candidate) (client : OracleComp (byteSpec bound) Value)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (flat : Outside32 bound → Middle) :=
  PrefixCounting.observation alpha beta flat
    (compile bound (by omega) (complete large terminal pool first pub pubFits coins candidate client)) (empty _ _)

/-- Authentication exceptions are retained alongside the actual constructed
Completion and its prefix-counting transfer, not hidden in a validity guard. -/
def Evidence.Outcome (large : 4000000 ≤ bound) (tables : FullTables bound)
    (references : Fin 113 → ReferenceOpening) (pool : Bytecode.CommitmentPool)
    {first : Nat} (supported : first ∈ [55, 56, 57, 58]) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (coins : UtxoSet) (candidate : Value → Candidate) (client : OracleComp (byteSpec bound) Value)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (result : Result bound candidate coins) (proof : Evidence tables references first pub coins candidate result) : Prop :=
  OpeningCollision (OraclePrimitives.algorithms tables).scriptHash references proof.trace.frames ∨
    OracleSoundness.TagCollision (OraclePrimitives.algorithms tables) references proof.reported.witness ∨
    ∃ data : AcceptedPrefix.Completion bound (Result bound candidate coins) (OraclePrimitives.algorithms tables)
      proof.reported.prepared.context references first pub proof.trace,
      data.client = program large tables.2 pool first pub pubFits coins candidate client ∧
      data.requested = requests ∧ data.source = tables.1 ∧ data.alpha = alpha ∧ data.beta = beta ∧
      data.cache = (observation large tables.2 pool first pub pubFits coins candidate client alpha beta flat).2 ∧
      data.Transfers supported proof.reported.witness

/-- Reconstruct the source from this completed good execution, derive the
actual report, and construct its accepted-prefix transfer. The caller supplies
neither a trace, metadata interpretation, nor a Completion object. -/
theorem recovered (large : 4000000 ≤ bound) (terminal : Input bound → Terminal)
    (references : Fin 113 → ReferenceOpening) (pool : Bytecode.CommitmentPool)
    {first : Nat} (supported : first ∈ [55, 56, 57, 58]) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (coins : UtxoSet) (candidate : Value → Candidate) (client : OracleComp (byteSpec bound) Value)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (flat : Outside32 bound → Middle) :
    let result := observation large terminal pool first pub pubFits coins candidate client alpha beta flat
    let tables : FullTables bound := (byteSource (by omega) result.2, terminal)
    pool = referencePool (OraclePrimitives.algorithms tables).scriptHash references →
    result.2.failed = false → result.1.1.2.1 = true →
    RawCollisionBound.Collision (unlabel (by omega) result.1.2) ∨
      ∃ proof : Evidence tables references first pub coins candidate result.1.1,
        proof.Outcome large tables references pool supported pub pubFits coins candidate client alpha beta flat result.1.1 := by
  dsimp only
  intro poolEq good accepted
  let result := observation large terminal pool first pub pubFits coins candidate client alpha beta flat
  let source := byteSource (by omega : 32 ≤ bound) result.2
  let tables : FullTables bound := (source, terminal)
  let original := program large terminal pool first pub pubFits coins candidate client
  have replay := completed_replay (by omega) alpha beta flat requests original good
  change ((evalWithAnswerFn (QueryImpl.ofFn source) original,
    relabel (by omega) (tableQueryLog (complete large terminal pool first pub pubFits coins candidate client) source)), result.2) = result at replay
  have valueEq : evalWithAnswerFn (QueryImpl.ofFn source)
      (complete large terminal pool first pub pubFits coins candidate client) = result.1.1 := by
    rw [complete_eval large tables]
    exact congrArg (fun observation => observation.1.1) replay
  have logEq : tableQueryLog (complete large terminal pool first pub pubFits coins candidate client) source =
      unlabel (by omega) result.1.2 := by
    have same := congrArg (fun observation => unlabel (by omega) observation.1.2) replay
    simpa only [unlabel_relabel] using same
  have pureAccepted : (evalWithAnswerFn (QueryImpl.ofFn source)
      (complete large terminal pool first pub pubFits coins candidate client)).2.1 = true := by
    rw [valueEq]
    exact accepted
  rcases evidence large tables references pool poolEq supported pub pubFits coins candidate client pureAccepted with collision | proof
  · exact Or.inl (by rwa [logEq] at collision)
  · obtain ⟨proof⟩ := proof
    rw [valueEq] at proof
    refine Or.inr ⟨proof, ?_⟩
    rcases OracleSoundness.authenticate_or_collision (OraclePrimitives.algorithms tables) proof.trace
      proof.reported.prepared.context references supported pub proof.reported.witness proof.valid with authenticated | collision
    · have localOutcome := authenticated_locality (OraclePrimitives.algorithms tables) proof.trace
        proof.reported.prepared.context references first pub proof.reported.witness proof.valid authenticated
      have present : proof.reported.metadata.requests = requests result.1.1 := by
        have same := congrArg (fun value : Result bound candidate coins => requests value) proof.returned
        simpa only [requests, RawCheckedMetadata.requests, Option.toList_some,
          List.flatMap_cons, List.flatMap_nil, List.append_nil] using same.symm
      let data := from_report (by omega) alpha beta flat requests original terminal proof.reported.prepared.context
        references first pub proof.trace proof.reported.metadata good present proof.interprets
          (RawCheckedMetadata.script_fits large _ first pub pubFits)
      refine Or.inr (Or.inr ⟨data, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩)
      exact data.transfers supported proof.reported.witness
        (proof.reported.prepared.tx.toSighash_serializable proof.reported.prepared.wellFormed) localOutcome
    · exact collision.elim Or.inl (fun tags => Or.inr (Or.inl tags))

end PQSBImprove.Security.RawAcceptedPrefix
