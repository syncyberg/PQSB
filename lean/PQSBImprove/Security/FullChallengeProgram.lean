/- Actual canonical and transaction-labelled challenge programs over the
full-byte SHA/RIPEMD base interface. Each SHA256d makes two accesses to the
same SHA table. The nine canonical digests cost 18 queries. Computing the
three ALL transaction aggregates first costs six additional queries.

All byte-domain bounds are explicit. The total hash function below has a
default only outside that domain; every input used by the proved programs
is accompanied by its actual byte-length bound. No independent challenge
table or fixed component-hash distribution is assumed. -/
import PQSBImprove.Security.SharedBaseQueries
import PQSBImprove.Security.CanonicalBlocks
import VCVio.OracleComp.QueryTracking.QueryBound.FinMOfFn
import VCVio.OracleComp.SimSemantics.SimulateQ.FinMOfFn

namespace PQSBImprove.Security.FullChallengeProgram
open OracleComp OracleSpec TypedHashChain ByteOracleDomains Selection Segwit Sighash
open CanonicalFields Curve.DigestSampling

def decodeMiddle (item : Item) : Middle := (decodeFixed 32 (bytes item)).getD default
def decodeTerminal (item : Item) : Terminal := (decodeFixed 20 (bytes item)).getD default

@[simp] theorem decodeMiddle_embed (value : Middle) : decodeMiddle (embedMiddle value) = value := by
  simp only [decodeMiddle, bytes_embedMiddle, decodeFixed_ofFn, Option.getD_some]

@[simp] theorem decodeTerminal_embed (value : Terminal) : decodeTerminal (embedTerminal value) = value := by
  simp only [decodeTerminal, bytes_embedTerminal, decodeFixed_ofFn, Option.getD_some]

def publicPool (publicKey : Fin 113 → Item) : Bytecode.CommitmentPool := fun index => decodeTerminal (publicKey index)

theorem publicPool_embed (pool : Bytecode.CommitmentPool) :
    publicPool (fun index => embedTerminal (pool index)) = pool := by
  funext index
  exact decodeTerminal_embed _

def digest {bound : Nat} (enough : 520 ≤ bound) (input : BoundedBytes bound) :
    OracleComp (SharedBaseQueries.RawSpec bound) Middle :=
  decodeMiddle <$> SharedBaseQueries.handler enough (.inr input)

theorem digest_eval {bound : Nat} (enough : 520 ≤ bound) (oracle : FullInput bound → Item)
    (input : BoundedBytes bound) :
    evalWithAnswerFn (QueryImpl.ofFn oracle) (digest enough input) =
      decodeMiddle (SharedBaseQueries.digest enough oracle input) := by
  simp only [digest, evalWithAnswerFn_map, SharedBaseQueries.handler_eval,
    SharedBaseQueries.mixedTable, Sum.elim_inr]

theorem digest_full {bound : Nat} (enough : 520 ≤ bound) (tables : FullTables bound)
    (input : BoundedBytes bound) :
    evalWithAnswerFn (QueryImpl.ofFn (liftFull tables)) (digest enough input) =
      tables.1 (ByteDoubleHash.encoded (by omega : 32 ≤ bound) (tables.1 input)) := by
  rw [digest_eval, SharedBaseQueries.digest_full, decodeMiddle_embed]

theorem digest_bound {bound : Nat} (enough : 520 ≤ bound) (input : BoundedBytes bound) :
    IsTotalQueryBound (digest enough input) 2 := by
  simp [digest, SharedBaseQueries.handler, IsTotalQueryBound]

/-- A total mathematical hash is used only to compare the existing BIP143
definitions. Program inputs below always satisfy its explicit domain test. -/
def hash {bound : Nat} (enough : 520 ≤ bound) (oracle : FullInput bound → Item) : Hash256 :=
  fun input => if bounded : input.length ≤ bound then
    decodeMiddle (SharedBaseQueries.digest enough oracle (ofBytes input bounded)) else default

theorem hash_bytes {bound : Nat} (enough : 520 ≤ bound) (oracle : FullInput bound → Item)
    (input : BoundedBytes bound) :
    hash enough oracle (bytes input) = decodeMiddle (SharedBaseQueries.digest enough oracle input) := by
  rw [hash, dite_eq_left (bytes_bound input)]
  congr 2
  exact bytes_injective bound rfl

theorem digest_eval_hash {bound : Nat} (enough : 520 ≤ bound) (oracle : FullInput bound → Item)
    (input : BoundedBytes bound) :
    evalWithAnswerFn (QueryImpl.ofFn oracle) (digest enough input) = hash enough oracle (bytes input) :=
  (digest_eval enough oracle input).trans (hash_bytes enough oracle input).symm

theorem hash_full {bound : Nat} (enough : 520 ≤ bound) (tables : FullTables bound)
    (input : BoundedBytes bound) :
    hash enough (liftFull tables) (bytes input) =
      tables.1 (ByteDoubleHash.encoded (by omega : 32 ≤ bound) (tables.1 input)) := by
  rw [← digest_eval_hash, digest_full]

def wordDigest {bound : Nat} (enough : 520 ≤ bound) (input : BoundedBytes bound) :
    OracleComp (SharedBaseQueries.RawSpec bound) Word := DoubleHashCandidates.word <$> digest enough input

theorem wordDigest_bound {bound : Nat} (enough : 520 ≤ bound) (input : BoundedBytes bound) :
    IsTotalQueryBound (wordDigest enough input) 2 := by
  exact (isQueryBound_map_iff _ _ _ _ _).mpr (digest_bound enough input)

/-- Finite sequencing follows gate order and retains all nine words. -/
def canonical {bound : Nat} (enough : 520 ≤ bound) (pool : Bytecode.CommitmentPool)
    (first : Nat) (pub : Bytes) (fits : blockBound pool first pub ≤ bound) (fields : Fields) :
    OracleComp (SharedBaseQueries.RawSpec bound) (Fin 9 → Word) :=
  Fin.mOfFn 9 (fun gate => wordDigest enough (CanonicalBlocks.input bound pool first pub fits (fields, gate)).val)

theorem canonical_eval {bound : Nat} (enough : 520 ≤ bound) (pool : Bytecode.CommitmentPool)
    (first : Nat) (pub : Bytes) (fits : blockBound pool first pub ≤ bound) (fields : Fields)
    (oracle : FullInput bound → Item) :
    evalWithAnswerFn (QueryImpl.ofFn oracle) (canonical enough pool first pub fits fields) =
      fun gate => DoubleHashCandidates.word (hash enough oracle (block pool first pub fields gate)) := by
  simp only [canonical, evalWithAnswerFn_fin_mOfFn, wordDigest, evalWithAnswerFn_map, digest_eval_hash,
    CanonicalBlocks.input_bytes]

theorem canonical_bound {bound : Nat} (enough : 520 ≤ bound) (pool : Bytecode.CommitmentPool)
    (first : Nat) (pub : Bytes) (fits : blockBound pool first pub ≤ bound) (fields : Fields) :
    IsTotalQueryBound (canonical enough pool first pub fits fields) 18 :=
  isTotalQueryBound_fin_mOfFn _ (fun _ => wordDigest_bound enough _)

def publicCanonical {bound : Nat} (enough : 520 ≤ bound) (first : Nat) (pub : Bytes)
    (fits : ∀ publicKey, blockBound (publicPool publicKey) first pub ≤ bound)
    (publicKey : Fin 113 → Item) (fields : Fields) :
    OracleComp (SharedBaseQueries.RawSpec bound) (Fin 9 → Word) :=
  canonical enough (publicPool publicKey) first pub (fits publicKey) fields

theorem publicCanonical_bound {bound : Nat} (enough : 520 ≤ bound) (first : Nat) (pub : Bytes)
    (fits : ∀ publicKey, blockBound (publicPool publicKey) first pub ≤ bound)
    (publicKey : Fin 113 → Item) (fields : Fields) :
    IsTotalQueryBound (publicCanonical enough first pub fits publicKey fields) 18 :=
  canonical_bound enough _ _ _ _ _

structure ComponentFits (bound : Nat) (context : Context) : Prop where
  prevouts : (context.tx.inputs.flatMap fun input => input.previous.bytes).length ≤ bound
  sequences : (context.tx.inputs.flatMap fun input => littleEndian 4 input.sequence.toNat).length ≤ bound
  outputs : (context.tx.outputs.flatMap Output.bytes).length ≤ bound

/-- The three component digests are computed from actual transaction bytes
before the nine challenges. Empty aggregates are hashed, not discarded. -/
def fields {bound : Nat} (enough : 520 ≤ bound) (context : Context) (fits : ComponentFits bound context) :
    OracleComp (SharedBaseQueries.RawSpec bound) Fields := do
  let prevouts ← digest enough (ofBytes (context.tx.inputs.flatMap fun input => input.previous.bytes) fits.prevouts)
  let sequences ← digest enough (ofBytes (context.tx.inputs.flatMap fun input => littleEndian 4 input.sequence.toNat) fits.sequences)
  let outputs ← digest enough (ofBytes (context.tx.outputs.flatMap Output.bytes) fits.outputs)
  pure ⟨context.tx.version, prevouts, sequences, context.input.previous, context.amount,
    context.input.sequence, outputs, context.tx.locktime⟩

theorem fields_eval {bound : Nat} (enough : 520 ≤ bound) (context : Context)
    (fits : ComponentFits bound context) (oracle : FullInput bound → Item) :
    evalWithAnswerFn (QueryImpl.ofFn oracle) (fields enough context fits) =
      ofContext (hash enough oracle) context := by
  simp only [fields, evalWithAnswerFn_bind, digest_eval_hash, bytes_ofBytes, evalWithAnswerFn_pure]
  rfl

theorem fields_bound {bound : Nat} (enough : 520 ≤ bound) (context : Context)
    (fits : ComponentFits bound context) : IsTotalQueryBound (fields enough context fits) 6 := by
  apply isTotalQueryBound_bind (digest_bound enough _) (n₂ := 4)
  intro prevouts
  apply isTotalQueryBound_bind (digest_bound enough _) (n₂ := 2)
  intro sequences
  simpa only [Nat.add_zero] using isTotalQueryBound_bind (digest_bound enough _) (n₂ := 0)
    (fun outputs => (show IsTotalQueryBound (pure (Fields.mk context.tx.version prevouts sequences
      context.input.previous context.amount context.input.sequence outputs context.tx.locktime) :
        OracleComp (SharedBaseQueries.RawSpec bound) Fields) 0 from trivial))

def transaction {bound : Nat} (enough : 520 ≤ bound) (pool : Bytecode.CommitmentPool)
    (first : Nat) (pub : Bytes) (fits : blockBound pool first pub ≤ bound) (context : Context)
    (components : ComponentFits bound context) : OracleComp (SharedBaseQueries.RawSpec bound) (Fin 9 → Word) := do
  let selected ← fields enough context components
  canonical enough pool first pub fits selected

/-- All nine actual ALL BIP143 values use the same full byte oracle as the
three component computations. There is no fixed-component premise. -/
theorem transaction_eval {bound : Nat} (enough : 520 ≤ bound) (pool : Bytecode.CommitmentPool)
    (first : Nat) (pub : Bytes) (fits : blockBound pool first pub ≤ bound) (context : Context)
    (components : ComponentFits bound context) (oracle : FullInput bound → Item) :
    evalWithAnswerFn (QueryImpl.ofFn oracle) (transaction enough pool first pub fits context components) =
      fun gate => DoubleHashCandidates.word
        (hash enough oracle (canonicalGatePreimages (hash enough oracle) context pool first pub gate)) := by
  rw [transaction, evalWithAnswerFn_bind, fields_eval, canonical_eval]
  rfl

theorem transaction_bound {bound : Nat} (enough : 520 ≤ bound) (pool : Bytecode.CommitmentPool)
    (first : Nat) (pub : Bytes) (fits : blockBound pool first pub ≤ bound) (context : Context)
    (components : ComponentFits bound context) :
    IsTotalQueryBound (transaction enough pool first pub fits context components) 24 :=
  isTotalQueryBound_bind (fields_bound enough context components) (fun selected => canonical_bound enough _ _ _ _ selected)

abbrev TransactionLabel (bound : Nat) := {context : Context // ComponentFits bound context}

/-- A public transaction label includes the actual context and finite-domain
certificate. Its component digests are evaluated inside the oracle program. -/
def publicTransaction {bound : Nat} (enough : 520 ≤ bound) (first : Nat) (pub : Bytes)
    (fits : ∀ publicKey, blockBound (publicPool publicKey) first pub ≤ bound)
    (publicKey : Fin 113 → Item) (label : TransactionLabel bound) :
    OracleComp (SharedBaseQueries.RawSpec bound) (Fin 9 → Word) :=
  transaction enough (publicPool publicKey) first pub (fits publicKey) label.val label.property

theorem publicTransaction_bound {bound : Nat} (enough : 520 ≤ bound) (first : Nat) (pub : Bytes)
    (fits : ∀ publicKey, blockBound (publicPool publicKey) first pub ≤ bound)
    (publicKey : Fin 113 → Item) (label : TransactionLabel bound) :
    IsTotalQueryBound (publicTransaction enough first pub fits publicKey label) 24 :=
  transaction_bound enough _ _ _ _ _ _

end PQSBImprove.Security.FullChallengeProgram
