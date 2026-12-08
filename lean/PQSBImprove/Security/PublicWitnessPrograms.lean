/- Public original-byte pre/request/post programs for a simulated source
release. The only programmed replies are nine explicitly computed 32-byte
SHA addresses. Preparing them reads the released sequence digest and nine
canonical first hashes (eleven calls); it does not inspect rejected words,
secret roots, or private alpha/beta tables. The decoder runs against the
original oracle. Its forged-root overlap branch is deliberately separate
from these deterministic execution and budget refinements. -/
import PQSBImprove.Security.WitnessBaseReduction
import PQSBImprove.Security.SourceScan

noncomputable section

namespace PQSBImprove.Security.PublicWitnessPrograms
open OracleComp OracleSpec Selection Segwit Sighash CanonicalFields
open TypedHashChain ByteOracleDomains FullChallengeProgram
open Generator SigningWordFibers Introspection.Malleable

variable {bound : Nat} {A Before : Type} {count : Nat}

structure Patch where
  addresses : Fin 9 → Middle
  words : WordBlock

def choose (enough : 32 ≤ bound) (patch : Patch) (query : FullInput bound) : Option (Fin 9) :=
  (List.finRange 9).find? (fun gate => decide (query = .inl (ByteDoubleHash.encoded enough (patch.addresses gate))))

theorem choose_some (enough : 32 ≤ bound) (patch : Patch) (query : FullInput bound) (gate : Fin 9)
    (selected : choose enough patch query = some gate) :
    query = .inl (ByteDoubleHash.encoded enough (patch.addresses gate)) :=
  of_decide_eq_true (List.find?_some (p := fun gate => decide
    (query = .inl (ByteDoubleHash.encoded enough (patch.addresses gate)))) selected)

theorem choose_none (enough : 32 ≤ bound) (patch : Patch) (query : FullInput bound) :
    choose enough patch query = none ↔
      ∀ gate, query ≠ .inl (ByteDoubleHash.encoded enough (patch.addresses gate)) := by
  simp only [choose, List.find?_eq_none]
  constructor
  · intro absent gate
    simpa only [decide_eq_true_eq] using absent gate (List.mem_finRange gate)
  · intro absent gate _
    simpa only [decide_eq_true_eq] using absent gate

def reply (patch : Patch) (gate : Fin 9) : Item :=
  embedMiddle (CanonicalBlocks.responseEquiv.symm (patch.words gate))

def oracle (enough : 32 ≤ bound) (patch : Patch) (original : FullInput bound → Item) : FullInput bound → Item :=
  fun query => match choose enough patch query with
    | none => original query
    | some gate => reply patch gate

def handler (enough : 32 ≤ bound) (patch : Patch) :
    QueryImpl (SharedBaseQueries.RawSpec bound) (OracleComp (SharedBaseQueries.RawSpec bound)) :=
  ⟨fun query => match choose enough patch query with
    | none => liftM ((FullInput bound →ₒ Item).query query)
    | some gate => pure (reply patch gate)⟩

theorem handler_eval (enough : 32 ≤ bound) (patch : Patch) (original : FullInput bound → Item)
    (query : FullInput bound) :
    evalWithAnswerFn (QueryImpl.ofFn original) (handler enough patch query) = oracle enough patch original query := by
  cases selected : choose enough patch query <;>
    simp [handler, oracle, selected, evalWithAnswerFn_liftM_query]

theorem handler_bound (enough : 32 ≤ bound) (patch : Patch) (query : FullInput bound) :
    IsTotalQueryBound (handler enough patch query) 1 := by
  cases selected : choose enough patch query <;> simp [handler, selected, IsTotalQueryBound]

def execute (enough : 32 ≤ bound) (patch : Patch)
    (client : OracleComp (SharedBaseQueries.RawSpec bound) A) : OracleComp (SharedBaseQueries.RawSpec bound) A :=
  simulateQ (handler enough patch) client

theorem execute_eval (enough : 32 ≤ bound) (patch : Patch) (original : FullInput bound → Item)
    (client : OracleComp (SharedBaseQueries.RawSpec bound) A) :
    evalWithAnswerFn (QueryImpl.ofFn original) (execute enough patch client) =
      evalWithAnswerFn (QueryImpl.ofFn (oracle enough patch original)) client := by
  rw [execute, evalWithAnswerFn_simulateQ]
  congr 1
  ext query
  exact handler_eval enough patch original query

theorem execute_bound (enough : 32 ≤ bound) (patch : Patch)
    (client : OracleComp (SharedBaseQueries.RawSpec bound) A) (queries : Nat)
    (bounded : IsTotalQueryBound client queries) : IsTotalQueryBound (execute enough patch client) queries :=
  bounded.simulateQ_of_step (handler_bound enough patch)

/-- RIPEMD calls are never intercepted. -/
theorem oracle_terminal (enough : 32 ≤ bound) (patch : Patch) (original : FullInput bound → Item)
    (depth : Fin 1) (input : BoundedBytes bound) :
    oracle enough patch original (.inr (depth, input)) = original (.inr (depth, input)) := by
  have absent := (choose_none enough patch (.inr (depth, input))).mpr (fun _ impossible => by cases impossible)
  simp only [oracle, absent]

/-- Every changed SHA input has exactly32bytes. This is not a claim that
an arbitrary forged opening cannot be one of these inputs. -/
theorem oracle_outside (enough : 32 ≤ bound) (patch : Patch) (original : FullInput bound → Item)
    (input : BoundedBytes bound) (outside : (bytes input).length ≠ 32) :
    oracle enough patch original (.inl input) = original (.inl input) := by
  have absent := (choose_none enough patch (.inl input)).mpr (fun gate same => by
    have equal := congrArg (fun value : BoundedBytes bound => (bytes value).length) (Sum.inl.inj same)
    exact outside (by simpa using equal))
  simp only [oracle, absent]

/-- These are actual original-oracle first hashes, not precomputed private
alpha values supplied to the program. -/
def firstHashes (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound) (fields : Fields) :
    OracleComp (SharedBaseQueries.RawSpec bound) (Fin 9 → Middle) :=
  Fin.mOfFn 9 (fun gate => decodeMiddle <$>
    liftM ((FullInput bound →ₒ Item).query (.inl (CanonicalBlocks.input bound pool first pub fits (fields, gate)).val)))

theorem firstHashes_eval (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound) (fields : Fields) (original : FullInput bound → Item) :
    evalWithAnswerFn (QueryImpl.ofFn original) (firstHashes pool first pub fits fields) =
      fun gate => decodeMiddle (original (.inl (CanonicalBlocks.input bound pool first pub fits (fields, gate)).val)) := by
  simp only [firstHashes, evalWithAnswerFn_fin_mOfFn, evalWithAnswerFn_map,
    evalWithAnswerFn_liftM_query, QueryImpl.ofFn_apply]

theorem firstHashes_bound (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound) (fields : Fields) :
    IsTotalQueryBound (firstHashes pool first pub fits fields) 9 := by
  unfold firstHashes
  exact isTotalQueryBound_fin_mOfFn _ (k := 1) (fun _ => by simp [IsTotalQueryBound])

def prepare (enough : 520 ≤ bound) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound) (context : Context) (values : Middle × Middle)
    (nonce : SourceByteBounds.Nonce) (words : WordBlock) : OracleComp (SharedBaseQueries.RawSpec bound) Patch := do
  let sequence ← digest enough (ofBytes (littleEndian 4 nonce.1.toNat) (by simp only [littleEndian_length]; omega))
  let addresses ← firstHashes pool first pub fits (SourceScan.preparedFields context values nonce sequence)
  pure ⟨addresses, words⟩

def prepared (enough : 520 ≤ bound) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound) (context : Context) (values : Middle × Middle)
    (nonce : SourceByteBounds.Nonce) (words : WordBlock) (original : FullInput bound → Item) : Patch where
  addresses gate := decodeMiddle (original (.inl (CanonicalBlocks.input bound pool first pub fits
    (SourceScan.preparedFields context values nonce (hash enough original (littleEndian 4 nonce.1.toNat)), gate)).val))
  words := words

theorem prepare_eval (enough : 520 ≤ bound) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound) (context : Context) (values : Middle × Middle)
    (nonce : SourceByteBounds.Nonce) (words : WordBlock) (original : FullInput bound → Item) :
    evalWithAnswerFn (QueryImpl.ofFn original) (prepare enough pool first pub fits context values nonce words) =
      prepared enough pool first pub fits context values nonce words original := by
  simp only [prepare, evalWithAnswerFn_bind, digest_eval_hash, bytes_ofBytes, firstHashes_eval, evalWithAnswerFn_pure]
  rfl

theorem prepare_bound (enough : 520 ≤ bound) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound) (context : Context) (values : Middle × Middle)
    (nonce : SourceByteBounds.Nonce) (words : WordBlock) :
    IsTotalQueryBound (prepare enough pool first pub fits context values nonce words) 11 := by
  apply isTotalQueryBound_bind (digest_bound enough _) (n₂ := 9)
  intro sequence
  exact isTotalQueryBound_bind (firstHashes_bound pool first pub fits _) (n₂ := 0) (fun _ => by trivial)

/-- The complete post client, including any internal logging and returned
raw witness, executes through the same explicit local patch. -/
def post (enough : 520 ≤ bound) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound) (context : Context) (values : Middle × Middle)
    (nonce : SourceByteBounds.Nonce) (words : WordBlock) (client : OracleComp (SharedBaseQueries.RawSpec bound) A) :
    OracleComp (SharedBaseQueries.RawSpec bound) A := do
  let patch ← prepare enough pool first pub fits context values nonce words
  execute (by omega) patch client

theorem post_eval (enough : 520 ≤ bound) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound) (context : Context) (values : Middle × Middle)
    (nonce : SourceByteBounds.Nonce) (words : WordBlock) (client : OracleComp (SharedBaseQueries.RawSpec bound) A)
    (original : FullInput bound → Item) :
    evalWithAnswerFn (QueryImpl.ofFn original) (post enough pool first pub fits context values nonce words client) =
      evalWithAnswerFn (QueryImpl.ofFn (oracle (by omega)
        (prepared enough pool first pub fits context values nonce words original) original)) client := by
  rw [post, evalWithAnswerFn_bind, prepare_eval, execute_eval]

theorem post_bound (enough : 520 ≤ bound) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound) (context : Context) (values : Middle × Middle)
    (nonce : SourceByteBounds.Nonce) (words : WordBlock) (client : OracleComp (SharedBaseQueries.RawSpec bound) A)
    (queries : Nat) (bounded : IsTotalQueryBound client queries) :
    IsTotalQueryBound (post enough pool first pub fits context values nonce words client) (11 + queries) :=
  isTotalQueryBound_bind (prepare_bound enough pool first pub fits context values nonce words)
    (fun patch => execute_bound (by omega) patch client queries bounded)

end PQSBImprove.Security.PublicWitnessPrograms
