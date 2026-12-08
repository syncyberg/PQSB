/- Shared byte-oracle queries in the literal malleable base game. A composed
double-SHA operation expands to two accesses to the same SHA table used by
arbitrary base queries; the second address is the complete first response.
RIPEMD160 remains a separate, correctly sized table. No input, including a
32-byte or canonical transaction input, is removed or domain-separated.

The security theorem concerns the original finite ideal SHA/RIPEMD tables,
not a distribution conditioned on private lazy-simulation tables. Connecting
a particular transaction/signing reduction to this mixed-query interface is
a separate obligation. -/
import PQSBImprove.Security.ByteChainSecurity
import PQSBImprove.Security.ByteDoubleHash

namespace PQSBImprove.Security.SharedBaseQueries
open OracleComp OracleSpec TypedHashChain ByteOracleDomains Introspection.Malleable
open Introspection.Malleable.CommitReveal
open scoped ENNReal

abbrev MixedInput (bound : Nat) := FullInput bound ⊕ BoundedBytes bound
abbrev RawSpec (bound : Nat) := FullInput bound →ₒ Item
abbrev MixedSpec (bound : Nat) := MixedInput bound →ₒ Item

/-- The second address retains the full first response, with no truncation
or reinterpretation. Ideal SHA answers have exactly 32 bytes. -/
def secondInput {bound : Nat} (enough : 520 ≤ bound) (value : Item) : BoundedBytes bound :=
  widen enough value

theorem secondInput_sha {bound : Nat} (enough : 520 ≤ bound) (value : Middle) :
    secondInput enough (embedMiddle value) =
      ByteDoubleHash.encoded (by omega : 32 ≤ bound) value := by
  apply bytes_injective bound
  rfl

def digest {bound : Nat} (enough : 520 ≤ bound) (oracle : FullInput bound → Item)
    (input : BoundedBytes bound) : Item :=
  oracle (.inl (secondInput enough (oracle (.inl input))))

def mixedTable {bound : Nat} (enough : 520 ≤ bound) (oracle : FullInput bound → Item) :
    MixedInput bound → Item := Sum.elim oracle (digest enough oracle)

theorem digest_full {bound : Nat} (enough : 520 ≤ bound) (tables : FullTables bound)
    (input : BoundedBytes bound) :
    digest enough (liftFull tables) input =
      embedMiddle (tables.1 (ByteDoubleHash.encoded (by omega : 32 ≤ bound) (tables.1 input))) := by
  simp only [digest, liftFull, secondInput_sha]

/-- Raw SHA and RIPEMD operations remain one raw operation. A digest uses
two raw SHA operations with the actual intermediate response as its input. -/
def handler {bound : Nat} (enough : 520 ≤ bound) :
    QueryImpl (MixedSpec bound) (OracleComp (RawSpec bound)) := ⟨fun query =>
  match query with
  | .inl raw => (RawSpec bound).query raw
  | .inr input => do
      let first ← (RawSpec bound).query (.inl input)
      (RawSpec bound).query (.inl (secondInput enough first))⟩

def compile {bound : Nat} {Result : Type} (enough : 520 ≤ bound)
    (client : OracleComp (MixedSpec bound) Result) : OracleComp (RawSpec bound) Result :=
  simulateQ (handler enough) client

theorem handler_eval {bound : Nat} (enough : 520 ≤ bound) (oracle : FullInput bound → Item)
    (query : MixedInput bound) :
    evalWithAnswerFn (QueryImpl.ofFn oracle) (handler enough query) = mixedTable enough oracle query := by
  cases query <;> simp [handler, mixedTable, digest]

theorem compile_eval {bound : Nat} {Result : Type} (enough : 520 ≤ bound)
    (client : OracleComp (MixedSpec bound) Result) (oracle : FullInput bound → Item) :
    evalWithAnswerFn (QueryImpl.ofFn oracle) (compile enough client) =
      evalWithAnswerFn (QueryImpl.ofFn (mixedTable enough oracle)) client := by
  rw [compile, evalWithAnswerFn_simulateQ]
  congr 1
  apply QueryImpl.ext
  exact handler_eval enough oracle

def queryLog {bound : Nat} (enough : 520 ≤ bound) (oracle : FullInput bound → Item) :
    MixedInput bound → List (Sigma (RawSpec bound))
  | .inl raw => [⟨raw, oracle raw⟩]
  | .inr input => [⟨.inl input, oracle (.inl input)⟩,
      ⟨.inl (secondInput enough (oracle (.inl input))), digest enough oracle input⟩]

theorem handler_log {bound : Nat} (enough : 520 ≤ bound) (oracle : FullInput bound → Item)
    (query : MixedInput bound) : tableQueryLog (handler enough query) oracle = queryLog enough oracle query := by
  cases query <;> simp [handler, queryLog, digest, tableQueryLog_query_bind]

/-- The exact ordered raw transcript retains aliases and repeats. In
particular two equal raw addresses remain two observations of one cell. -/
theorem compile_log {bound : Nat} {Result : Type} (enough : 520 ≤ bound)
    (client : OracleComp (MixedSpec bound) Result) (oracle : FullInput bound → Item) :
    tableQueryLog (compile enough client) oracle =
      (tableQueryLog client (mixedTable enough oracle)).flatMap (fun entry => queryLog enough oracle entry.1) := by
  rw [compile, tableQueryLog_simulateQ]
  simp only [handler_eval, handler_log]

variable {N S K P : Type} {t : Nat}

/-- Compile the actual pinned base adversary, retaining every request and
output. This transformation never inspects the key or the oracle table. -/
def compileTree {bound : Nat} (enough : 520 ≤ bound) :
    Tree (MixedInput bound) Item N S t → Tree (FullInput bound) Item N S t
  | .done selections signatures => .done selections signatures
  | .query (.inl raw) next => .query raw (fun value => compileTree enough (next value))
  | .query (.inr input) next => .query (.inl input) (fun first =>
      .query (.inl (secondInput enough first)) (fun value => compileTree enough (next value)))
  | .request index selection next => .request index selection (fun value => compileTree enough (next value))

theorem run_compileTree {bound : Nat} (enough : 520 ≤ bound)
    (scheme : Scheme (FullInput bound) Item K P N S t) (oracle : FullInput bound → Item)
    (key : K) (tree : Tree (MixedInput bound) Item N S t) (requests : Requests N S t) :
    run (OracleDomains.extend scheme) (mixedTable enough oracle) key tree requests =
      run scheme oracle key (compileTree enough tree) requests := by
  induction tree generalizing requests with
  | done selections signatures => rfl
  | query query next ih =>
    cases query <;> simp only [run, compileTree, mixedTable, Sum.elim_inl, Sum.elim_inr, digest] <;> exact ih _ _
  | request index selection next ih =>
    change (if (requests index).isNone && scheme.allowed requests.asked index selection then
      run (OracleDomains.extend scheme) (mixedTable enough oracle) key
        (next (scheme.sign oracle key index selection))
        (Function.update requests index (some (selection, scheme.sign oracle key index selection)))
      else none) = _
    simp only [compileTree, run]
    split <;> first | exact ih _ _ | rfl

theorem wins_compileTree {bound : Nat} (enough : 520 ≤ bound)
    (scheme : Scheme (FullInput bound) Item K P N S t) (oracle : FullInput bound → Item)
    (key : K) (tree : Tree (MixedInput bound) Item N S t) :
    wins (OracleDomains.extend scheme) (mixedTable enough oracle) key tree ↔
      wins scheme oracle key (compileTree enough tree) := by
  simp only [wins, run_compileTree]
  rfl

/-- Separate raw and composed-query budgets retain the exact cost
`raw + 2 * composed`; signing requests are unchanged and cost no hash query. -/
inductive Within {bound : Nat} : Tree (MixedInput bound) Item N S t → Nat → Nat → Prop
  | done (selections : Fin t → N) (signatures : Fin t → S) (raw composed : Nat) :
      Within (.done selections signatures) raw composed
  | raw (input : FullInput bound) (next : Item → Tree (MixedInput bound) Item N S t)
      (raw composed : Nat) : (∀ value, Within (next value) raw composed) →
      Within (.query (.inl input) next) (raw + 1) composed
  | composed (input : BoundedBytes bound) (next : Item → Tree (MixedInput bound) Item N S t)
      (raw composed : Nat) : (∀ value, Within (next value) raw composed) →
      Within (.query (.inr input) next) raw (composed + 1)
  | request (index : Fin t) (selection : N) (next : S → Tree (MixedInput bound) Item N S t)
      (raw composed : Nat) : (∀ value, Within (next value) raw composed) →
      Within (.request index selection next) raw composed

theorem compileTree_within {bound : Nat} (enough : 520 ≤ bound)
    (tree : Tree (MixedInput bound) Item N S t) (raw composed : Nat)
    (bounded : Within tree raw composed) : (compileTree enough tree).Within (raw + 2 * composed) := by
  induction bounded with
  | done selections signatures raw composed => exact .done _ _ _
  | raw input next raw composed children ih =>
    have result := Tree.Within.query input _ (raw + 2 * composed) ih
    simpa only [compileTree, Nat.add_right_comm] using result
  | composed input next raw composed children ih =>
    have result := Tree.Within.query (.inl input) _ (raw + 2 * composed + 1)
      (fun first => Tree.Within.query (.inl (secondInput enough first)) _ (raw + 2 * composed) ih)
    simpa only [compileTree, Nat.mul_add, Nat.mul_one, Nat.add_assoc] using result
  | request index selection next raw composed children ih => exact .request _ _ _ _ ih

def compileAdversary {bound : Nat} (enough : 520 ≤ bound)
    (adversary : Adversary (MixedInput bound) Item P N S t) :
    Adversary (FullInput bound) Item P N S t := fun publicKey => compileTree enough <$> adversary publicKey

theorem compileAdversary_within {bound : Nat} (enough : 520 ≤ bound)
    (adversary : Adversary (MixedInput bound) Item P N S t) (raw composed : Nat)
    (bounded : ∀ publicKey, ∀ tree ∈ support (adversary publicKey), Within tree raw composed) :
    ∀ publicKey, ∀ tree ∈ support (compileAdversary enough adversary publicKey),
      tree.Within (raw + 2 * composed) := by
  intro publicKey tree present
  simp only [compileAdversary, support_map] at present
  obtain ⟨original, supported, rfl⟩ := (Set.mem_image _ _ _).mp present
  exact compileTree_within enough original raw composed (bounded publicKey original supported)

/-- Exact game transport uses the same sampled full SHA/RIPEMD table and
generated key. Composed digests are functions of its SHA component, never
an independently sampled challenge oracle. -/
theorem advantage_eq {bound : Nat} (enough : 520 ≤ bound)
    (scheme : Scheme (FullInput bound) Item K P N S t)
    (adversary : Adversary (MixedInput bound) Item P N S t) :
    Pr{let tables ← @uniformSample (FullTables bound) (fullSampler bound);
       let key ← scheme.keygen (liftFull tables);
       let tree ← adversary (scheme.pk key)}[
      wins (OracleDomains.extend scheme) (mixedTable enough (liftFull tables)) key tree] =
    Pr{let tables ← @uniformSample (FullTables bound) (fullSampler bound);
       let key ← scheme.keygen (liftFull tables);
       let tree ← compileAdversary enough adversary (scheme.pk key)}[
      wins scheme (liftFull tables) key tree] := by
  simp only [compileAdversary, prEvent_norm]
  apply prEvent_bind_congr' (@uniformSample (FullTables bound) (fullSampler bound))
  intro tables
  apply prEvent_bind_congr' (scheme.keygen (liftFull tables))
  intro key
  exact prEvent_congr _ _ _ (wins_compileTree enough scheme (liftFull tables) key)

/-- Shared raw/double-SHA base forgery is bounded in the original ideal byte
game, with no assumption that challenge and base answers are independent. -/
theorem advantage_le {t : Nat} (bound : Nat) (enough : 520 ≤ bound)
    (allowed : (Fin t → Option (HashChain.Sel 113 1)) → Fin t → HashChain.Sel 113 1 → Bool)
    (permutations : ProbComp (Equiv.Perm Generator.KeyMaterial.Cell))
    (admissible : (Fin t → HashChain.Sel 113 1) → Bool) (positive : 0 < t)
    (adversary : Adversary (MixedInput bound) Item (Fin 113 → Item)
      (HashChain.Sel 113 1) (HashChain.Val Item Item) t)
    (raw composed : Nat)
    (bounded : ∀ publicKey, ∀ tree ∈ support (adversary publicKey), Within tree raw composed) :
    Pr{let tables ← @uniformSample (FullTables bound) (fullSampler bound);
       let key ← (fullScheme bound enough
         (ByteChainSecurity.honestScheme allowed permutations admissible positive)).keygen (liftFull tables);
       let tree ← adversary key.2}[
      wins (OracleDomains.extend (fullScheme bound enough
        (ByteChainSecurity.honestScheme allowed permutations admissible positive)))
        (mixedTable enough (liftFull tables)) key tree] ≤
      ByteChainSecurity.securityBound (raw + 2 * composed) := by
  have transport := advantage_eq enough
    (fullScheme bound enough (ByteChainSecurity.honestScheme allowed permutations admissible positive)) adversary
  exact transport.le.trans (ByteChainSecurity.full_advantage_le bound enough allowed permutations admissible positive
    (compileAdversary enough adversary) (raw + 2 * composed)
    (compileAdversary_within enough adversary raw composed bounded))

end PQSBImprove.Security.SharedBaseQueries
