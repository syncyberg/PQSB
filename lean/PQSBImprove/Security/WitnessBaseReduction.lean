/- A public raw witness program followed by the charged payload decoder is
an adversary in the original full-byte hash-chain game. The reduction never
receives a hidden table, reference opening, or existential proof payload.
It preserves arbitrary prior signing requests and counts all 19 decoder
calls. Offered request trees and the no-request branch use the same adapter.
No independence after conditioning on private hash tables is asserted. -/
import PQSBImprove.Security.WitnessPayloadDecoder
import PQSBImprove.Security.FullSourceSimulation

namespace PQSBImprove.Security.WitnessBaseReduction
open OracleComp OracleSpec Selection Segwit Transaction OracleSoundness
open TypedHashChain ByteOracleDomains Introspection.Malleable
open scoped ENNReal

abbrev Selections := HashChain.Sel 113 1
abbrev Values := HashChain.Val Item Item
abbrev Transcript := Requests Selections Values 11
abbrev BaseTree (bound : Nat) := Tree (FullInput bound) Item Selections Values 11
abbrev RequestTree (bound : Nat) (A : Type) :=
  Introspection.Script.SimTree (FullInput bound) Item Selections Values 11 A

/-- Only public output data are consumed by the decoder. -/
structure Output where
  pool : Bytecode.CommitmentPool
  witness : Stack

variable {bound : Nat} {K P A : Type}
abbrev Program (bound : Nat) := OracleComp (SharedBaseQueries.RawSpec bound) Output

/-- The literal final base output follows actual oracle evaluations. -/
def decodeTree (output : Output) : BaseTree bound :=
  SharedChallengeReduction.append
    (WitnessPayloadDecoder.program output.pool output.witness)
    (fun payload => .done payload.selections payload.values)

def tree (program : Program bound) : BaseTree bound :=
  SharedChallengeReduction.append program decodeTree

/-- The same winning condition as the pinned game, from an arbitrary
already answered request transcript. -/
def WinsFrom (scheme : Scheme (FullInput bound) Item K P Selections Values 11)
    (oracle : FullInput bound → Item) (key : K) (adversary : BaseTree bound)
    (prior : Transcript) : Prop :=
  ∃ selections values requests,
    run scheme oracle key adversary prior = some (selections, values, requests) ∧
      scheme.verify oracle (scheme.pk key) selections values = true ∧
      (selections, values) ∉ scheme.mall oracle (scheme.pk key) requests

theorem winsFrom_empty (scheme : Scheme (FullInput bound) Item K P Selections Values 11)
    (oracle : FullInput bound → Item) (key : K) (adversary : BaseTree bound) :
    WinsFrom scheme oracle key adversary Requests.empty ↔ wins scheme oracle key adversary := Iff.rfl

theorem decodeTree_run (scheme : Scheme (FullInput bound) Item K P Selections Values 11)
    (enough : 520 ≤ bound) (tables : FullTables bound) (key : K)
    (output : Output) (prior : Transcript) :
    run scheme (liftFull tables) key (decodeTree output) prior =
      let payload := WitnessPayloadDecoder.decode (OraclePrimitives.algorithms tables) output.pool output.witness
      some (payload.selections, payload.values, prior) := by
  rw [decodeTree, SharedChallengeReduction.run_append,
    WitnessPayloadDecoder.program_eval enough]
  rfl

theorem tree_run (scheme : Scheme (FullInput bound) Item K P Selections Values 11)
    (enough : 520 ≤ bound) (tables : FullTables bound) (key : K)
    (program : Program bound) (prior : Transcript) :
    run scheme (liftFull tables) key (tree program) prior =
      let output := evalWithAnswerFn (QueryImpl.ofFn (liftFull tables)) program
      let payload := WitnessPayloadDecoder.decode (OraclePrimitives.algorithms tables) output.pool output.witness
      some (payload.selections, payload.values, prior) := by
  rw [tree, SharedChallengeReduction.run_append, decodeTree_run scheme enough]

theorem decodeTree_within (output : Output) : (decodeTree (bound := bound) output).Within 19 := by
  exact SharedChallengeReduction.append_within _ _ 19 0
    (WitnessPayloadDecoder.program_bound output.pool output.witness) (fun _ => .done _ _ _)

theorem tree_within (program : Program bound) (queries : Nat)
    (bounded : IsTotalQueryBound program queries) : (tree program).Within (queries + 19) :=
  SharedChallengeReduction.append_within _ _ queries 19 bounded decodeTree_within

theorem tree_wins (scheme : Scheme (FullInput bound) Item K P Selections Values 11)
    (enough : 520 ≤ bound) (tables : FullTables bound) (key : K)
    (program : Program bound) (prior : Transcript) :
    WinsFrom scheme (liftFull tables) key (tree program) prior ↔
      let output := evalWithAnswerFn (QueryImpl.ofFn (liftFull tables)) program
      let payload := WitnessPayloadDecoder.decode (OraclePrimitives.algorithms tables) output.pool output.witness
      scheme.verify (liftFull tables) (scheme.pk key) payload.selections payload.values = true ∧
        (payload.selections, payload.values) ∉ scheme.mall (liftFull tables) (scheme.pk key) prior := by
  simp [WinsFrom, tree_run scheme enough, and_assoc]

/-- An offered request tree may depend on every real answer, and its
continuation may produce arbitrary public witness data. -/
def requested (offered : RequestTree bound A) (continuation : A → Program bound) : BaseTree bound :=
  offered.toBase (fun value => tree (continuation value))

theorem requested_run (scheme : Scheme (FullInput bound) Item K P Selections Values 11)
    (enough : 520 ≤ bound) (tables : FullTables bound) (key : K)
    (offered : RequestTree bound A) (continuation : A → Program bound) (prior : Transcript) :
    run scheme (liftFull tables) key (requested offered continuation) prior =
      (offered.run scheme (liftFull tables) key prior).map fun result =>
        let output := evalWithAnswerFn (QueryImpl.ofFn (liftFull tables)) (continuation result.1)
        let payload := WitnessPayloadDecoder.decode (OraclePrimitives.algorithms tables) output.pool output.witness
        (payload.selections, payload.values, result.2) := by
  rw [requested, Introspection.Script.SimTree.run_toBase]
  simp only [tree_run scheme enough]
  cases offered.run scheme (liftFull tables) key prior <;> rfl

theorem requested_within (offered : RequestTree bound A) (continuation : A → Program bound)
    (offeredQueries queries : Nat) (offeredBound : offered.Within offeredQueries)
    (bounded : ∀ value, IsTotalQueryBound (continuation value) queries) :
    (requested offered continuation).Within (offeredQueries + (queries + 19)) :=
  Introspection.Script.SimTree.toBase_within _ _ (fun value => tree_within _ _ (bounded value))
    offered offeredQueries offeredBound

/-- The whole request transcript is retained; invalid or repeated requests
still abort in the original pinned interpreter. -/
theorem requested_wins (scheme : Scheme (FullInput bound) Item K P Selections Values 11)
    (enough : 520 ≤ bound) (tables : FullTables bound) (key : K)
    (offered : RequestTree bound A) (continuation : A → Program bound) (prior : Transcript) :
    WinsFrom scheme (liftFull tables) key (requested offered continuation) prior ↔
      ∃ value requests, offered.run scheme (liftFull tables) key prior = some (value, requests) ∧
        WinsFrom scheme (liftFull tables) key (tree (continuation value)) requests := by
  cases observed : offered.run scheme (liftFull tables) key prior with
  | none => simp [WinsFrom, requested_run scheme enough, observed]
  | some value =>
    rcases value with ⟨value, requests⟩
    simp [WinsFrom, requested_run scheme enough, observed, tree_run scheme enough, and_assoc]

/-- Restricting the original full-byte tables gives exactly the algorithms
used by the actual decoder, on every bounded script-item input. -/
theorem restricted_algorithms (enough : 520 ≤ bound) (tables : FullTables bound) :
    FullSourceSimulation.restrict enough (liftFull tables) =
      liftTable (OracleDisclosure.tables (OraclePrimitives.algorithms tables)) := by
  funext input
  cases input with
  | inl value =>
    simp only [FullSourceSimulation.restrict, FullSourceSimulation.query, liftFull, liftTable,
      OracleDisclosure.tables, OraclePrimitives.algorithms, dite_eq_left ((bytes_bound value).trans enough)]
    rfl
  | inr value =>
    rcases value with ⟨depth, value⟩
    simp only [FullSourceSimulation.restrict, FullSourceSimulation.query, liftFull, liftTable,
      OracleDisclosure.tables, OraclePrimitives.algorithms, dite_eq_left ((bytes_bound value).trans enough)]
    rfl

/-- This is the literal bounded-byte version of the same hash-chain scheme. -/
def scheme (enough : 520 ≤ bound) (secrets : ProbComp (Fin 113 → Item)) :=
  fullScheme bound enough (OracleDisclosure.scheme secrets)

theorem scheme_verify (enough : 520 ≤ bound) (secrets : ProbComp (Fin 113 → Item))
    (tables : FullTables bound) :
    (scheme enough secrets).verify (liftFull tables) =
      (OracleDisclosure.scheme secrets).verify
        (liftTable (OracleDisclosure.tables (OraclePrimitives.algorithms tables))) := by
  change (OracleDisclosure.scheme secrets).verify (fun input =>
    liftFull tables ((queryEquiv bound enough).symm (.inl input))) = _
  rw [FullSourceSimulation.restricted, restricted_algorithms]

theorem scheme_mall (enough : 520 ≤ bound) (secrets : ProbComp (Fin 113 → Item))
    (tables : FullTables bound) :
    (scheme enough secrets).mall (liftFull tables) =
      (OracleDisclosure.scheme secrets).mall
        (liftTable (OracleDisclosure.tables (OraclePrimitives.algorithms tables))) := by
  change (OracleDisclosure.scheme secrets).mall (fun input =>
    liftFull tables ((queryEquiv bound enough).symm (.inl input))) = _
  rw [FullSourceSimulation.restricted, restricted_algorithms]

/-- The accepted trace may provide a proof payload, but only the public
witness-producing program is executed by the reduction. -/
theorem accepted_wins (enough : 520 ≤ bound) (secrets : ProbComp (Fin 113 → Item))
    (tables : FullTables bound) (key : ByteChainSecurity.Key) (program : Program bound)
    (output : Output) (produced : evalWithAnswerFn (QueryImpl.ofFn (liftFull tables)) program = output)
    (publicKey : (scheme enough secrets).pk key = fun index => embedTerminal (output.pool index))
    (unique : Function.Injective output.pool) (context : Sighash.Context) (first : Nat) (pub : Bytes)
    (bounded : WitnessPayloadDecoder.Bounded output.witness) (trace : WitnessTrace)
    (valid : trace.Valid ((OraclePrimitives.algorithms tables).environment context)
      output.pool first pub output.witness) (prior : Transcript)
    (notDerived : ∃ payload : OracleDisclosure.Payload, payload.Matches trace output.witness ∧
      ¬ payload.Derivable (OraclePrimitives.algorithms tables) prior) :
    WinsFrom (scheme enough secrets) (liftFull tables) key (tree program) prior := by
  rw [tree_wins _ enough, produced, scheme_verify, scheme_mall, publicKey]
  exact ⟨WitnessPayloadDecoder.verified _ output.pool unique context first pub output.witness
    bounded trace valid secrets,
    OracleDisclosure.Payload.not_mall_of_nonderivable _ _ _ secrets prior
      (WitnessPayloadDecoder.decoded_nonderivable _ output.pool unique context first pub
        output.witness bounded trace valid prior notDerived)⟩

/-- A whole public request-and-query program can return the raw witness.
This form includes prequeries, an offered request tree, and an actual
answer-dependent postprogram in one bounded object. -/
def finish (client : RequestTree bound Output) : BaseTree bound := client.toBase decodeTree

theorem finish_run (base : Scheme (FullInput bound) Item K P Selections Values 11)
    (enough : 520 ≤ bound) (tables : FullTables bound) (key : K)
    (client : RequestTree bound Output) (prior : Transcript) :
    run base (liftFull tables) key (finish client) prior =
      (client.run base (liftFull tables) key prior).map fun result =>
        let payload := WitnessPayloadDecoder.decode (OraclePrimitives.algorithms tables)
          result.1.pool result.1.witness
        (payload.selections, payload.values, result.2) := by
  rw [finish, Introspection.Script.SimTree.run_toBase]
  simp only [decodeTree_run base enough]
  cases client.run base (liftFull tables) key prior <;> rfl

theorem finish_within (client : RequestTree bound Output) (queries : Nat)
    (bounded : client.Within queries) : (finish client).Within (queries + 19) :=
  Introspection.Script.SimTree.toBase_within _ 19 decodeTree_within client queries bounded

theorem finish_wins (base : Scheme (FullInput bound) Item K P Selections Values 11)
    (enough : 520 ≤ bound) (tables : FullTables bound) (key : K)
    (client : RequestTree bound Output) (prior : Transcript) :
    WinsFrom base (liftFull tables) key (finish client) prior ↔
      ∃ output requests, client.run base (liftFull tables) key prior = some (output, requests) ∧
        let payload := WitnessPayloadDecoder.decode (OraclePrimitives.algorithms tables) output.pool output.witness
        base.verify (liftFull tables) (base.pk key) payload.selections payload.values = true ∧
          (payload.selections, payload.values) ∉ base.mall (liftFull tables) (base.pk key) requests := by
  cases observed : client.run base (liftFull tables) key prior with
  | none => simp [WinsFrom, finish_run base enough, observed]
  | some result =>
    rcases result with ⟨output, requests⟩
    simp [WinsFrom, finish_run base enough, observed, and_assoc]

theorem finish_accepted_wins (enough : 520 ≤ bound) (secrets : ProbComp (Fin 113 → Item))
    (tables : FullTables bound) (key : ByteChainSecurity.Key) (client : RequestTree bound Output)
    (output : Output) (prior requests : Transcript)
    (produced : client.run (scheme enough secrets) (liftFull tables) key prior = some (output, requests))
    (publicKey : (scheme enough secrets).pk key = fun index => embedTerminal (output.pool index))
    (unique : Function.Injective output.pool) (context : Sighash.Context) (first : Nat) (pub : Bytes)
    (bounded : WitnessPayloadDecoder.Bounded output.witness) (trace : WitnessTrace)
    (valid : trace.Valid ((OraclePrimitives.algorithms tables).environment context)
      output.pool first pub output.witness)
    (notDerived : ∃ payload : OracleDisclosure.Payload, payload.Matches trace output.witness ∧
      ¬ payload.Derivable (OraclePrimitives.algorithms tables) requests) :
    WinsFrom (scheme enough secrets) (liftFull tables) key (finish client) prior := by
  apply (finish_wins _ enough tables key client prior).mpr
  refine ⟨output, requests, produced, ?_⟩
  rw [scheme_verify, scheme_mall, publicKey]
  exact ⟨WitnessPayloadDecoder.verified _ output.pool unique context first pub output.witness
    bounded trace valid secrets,
    OracleDisclosure.Payload.not_mall_of_nonderivable _ _ _ secrets requests
      (WitnessPayloadDecoder.decoded_nonderivable _ output.pool unique context first pub
        output.witness bounded trace valid requests notDerived)⟩

/-- The initial randomized program sees only the public key. Every later
choice can still depend on the actual oracle and component replies. -/
def reduction (client : (Fin 113 → Item) → ProbComp (RequestTree bound Output)) :
    ByteChainSecurity.FullAdversary bound 11 := fun publicKey => finish <$> client publicKey

theorem reduction_within (client : (Fin 113 → Item) → ProbComp (RequestTree bound Output))
    (queries : Nat) (bounded : ∀ publicKey, ∀ program ∈ support (client publicKey), program.Within queries) :
    ∀ publicKey, ∀ adversary ∈ support (reduction client publicKey), adversary.Within (queries + 19) := by
  intro publicKey adversary present
  simp only [reduction, support_map, Set.mem_image] at present
  obtain ⟨program, supported, rfl⟩ := present
  exact finish_within program queries (bounded publicKey program supported)

/-- The concrete numerical game bound is applied before any private-table
factorization. SHA and RIPEMD queries, all request replies, and the decoder
share the original full-byte tables and generated key. -/
theorem advantage_le (enough : 520 ≤ bound)
    (permutations : ProbComp (Equiv.Perm Generator.KeyMaterial.Cell))
    (client : (Fin 113 → Item) → ProbComp (RequestTree bound Output))
    (queries : Nat) (bounded : ∀ publicKey, ∀ program ∈ support (client publicKey), program.Within queries) :
    Pr{let tables ← @uniformSample (FullTables bound) (fullSampler bound);
       let key ← (scheme enough (KeySampling.idealSecrets permutations)).keygen (liftFull tables);
       let adversary ← reduction client ((scheme enough (KeySampling.idealSecrets permutations)).pk key)}[
      wins (scheme enough (KeySampling.idealSecrets permutations)) (liftFull tables) key adversary] ≤
      ByteChainSecurity.securityBound (queries + 19) :=
  ByteChainSecurity.full_advantage_le bound enough ChainAdapter.allowed permutations ChainAdapter.admissible
    (by decide : 0 < 11) (reduction client) (queries + 19) (reduction_within client queries bounded)

end PQSBImprove.Security.WitnessBaseReduction
