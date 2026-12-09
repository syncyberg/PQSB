/- Exact syntactic cryptographic cost of the fixed expected PQSB script.
The bound distinguishes HASH160 from RIPEMD160 and retains all 33 actual
signature checks. Execution may stop early, so syntactic cost gives an
all-answer-path upper bound rather than an asserted execution length.
Differing witness scripts still require the existing explicit SHA-collision
split; no arbitrary-script budget or cache/history is erased here. -/
import PQSBImprove.Security.RawCheckedMetadata

namespace PQSBImprove.Security.ExpectedScriptCost
open OracleComp OracleSpec Selection Segwit Transaction Sighash
open TypedHashChain ByteDoubleHash EffectfulScript

variable {Query : Type} {spec : OracleSpec Query}

def opWeight (hashes : Bool → Nat) (verifies : Nat) : Op → Nat
  | .hash mode => hashes mode
  | .check => verifies
  | _ => 0

def instructionWeight (hashes : Bool → Nat) (verifies : Nat) : Bytecode.Instruction → Nat
  | .push _ => 0
  | .op op => opWeight hashes verifies op

def tokenWeight (hashes : Bool → Nat) (verifies : Nat) : Token → Nat
  | .base instruction => instructionWeight hashes verifies instruction
  | .separator _ => 0
  | .check => verifies

def weight (hashes : Bool → Nat) (verifies : Nat) (code : List Token) : Nat :=
  (code.map (tokenWeight hashes verifies)).sum

def sourceWeight (hashes : Bool → Nat) (verifies : Nat) : Segwit.Instruction → Nat
  | .op op => opWeight hashes verifies op
  | .check => verifies
  | _ => 0

theorem decorateOne_weight (hashes : Bool → Nat) (verifies : Nat)
    (instruction : Segwit.Instruction) (suffix : Bytes) :
    tokenWeight hashes verifies (decorateOne instruction suffix) = sourceWeight hashes verifies instruction := by
  cases instruction with
  | op op => cases op <;> rfl
  | _ => rfl

theorem decorate_weight (hashes : Bool → Nat) (verifies : Nat)
    (program : List Segwit.Instruction) (suffix : Bytes) :
    weight hashes verifies (decorate program suffix) = (program.map (sourceWeight hashes verifies)).sum := by
  induction program with
  | nil => rfl
  | cons instruction rest ih =>
    simp only [decorate, weight, List.map_cons, List.sum_cons, decorateOne_weight]
    exact congrArg (_ + ·) ih

theorem selection_weight (hashes : Bool → Nat) (verifies : Nat) :
    (selectionOps.map (opWeight hashes verifies)).sum = 8 * hashes true + 3 * hashes false := by
  simp [selectionOps, selectionProgram, programCode, blockCode, fetchCode, joinCode, authCode, opWeight]
  omega

theorem gate_weight (hashes : Bool → Nat) (verifies limit : Nat) :
    ((gateCode limit).map (sourceWeight hashes verifies)).sum = 4 * verifies := by
  simp [gateCode, firstGateCode, sourceWeight, opWeight]
  omega

theorem program_weight (hashes : Bool → Nat) (verifies : Nat) (pool : Stack)
    (lengths : List Nat) (pub : Bytes) :
    ((program pool lengths pub).map (sourceWeight hashes verifies)).sum =
      8 * hashes true + 3 * hashes false + (4 * lengths.length + 1) * verifies := by
  have loaded : ((loadedOps pool selectionOps).map (sourceWeight hashes verifies)).sum =
      8 * hashes true + 3 * hashes false := by
    simp only [loadedOps, List.map_append, List.map_map, List.sum_append]
    simp only [Function.comp_def, sourceWeight, List.map_const', List.sum_replicate, smul_zero, zero_add]
    exact selection_weight hashes verifies
  have gates : ((gatesCode lengths).map (sourceWeight hashes verifies)).sum = 4 * lengths.length * verifies := by
    induction lengths with
    | nil => simp [gatesCode]
    | cons limit rest ih =>
      simp only [gatesCode, List.flatMap_cons, List.map_append, List.sum_append] at *
      rw [gate_weight, ih, List.length_cons]
      ring
  simp only [program, List.map_append, List.sum_append, loaded, tailCode, gates]
  simp only [finalCode, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, sourceWeight]
  ring

/-- Eight hash160 checks, three RIPEMD-only checks and 33 ECDSA checks. -/
theorem full_weight (hashes : Bool → Nat) (verifies : Nat) (pool : Bytecode.CommitmentPool)
    {first : Nat} (supported : first ∈ [55, 56, 57, 58]) (pub : Bytes) (pubFits : pub.length ≤ 75) :
    ((Segwit.decode (fullBytes pool first pub)).map (weight hashes verifies)).getD 0 =
      8 * hashes true + 3 * hashes false + 33 * verifies := by
  rw [decode_full pool supported pub pubFits]
  simp only [Option.map_some, Option.getD_some, decorate_weight, program_weight, limits,
    List.length_cons, List.length_replicate]

section Budget
variable (crypto : Crypto spec) (hashes : Bool → Nat) (verifies : Nat)
    (hashBound : ∀ mode input, IsTotalQueryBound (crypto.hash mode input) (hashes mode))
    (verifyBound : ∀ context signature pub, IsTotalQueryBound (crypto.verify context signature pub) verifies)

include hashBound verifyBound in
theorem execOp_bound (context : Bytes) (op : Op) (stack : Stack) :
    IsTotalQueryBound (execOp crypto context op stack) (opWeight hashes verifies op) := by
  cases op with
  | hash mode =>
    cases stack with
    | nil => trivial
    | cons input rest =>
      simpa only [execOp, opWeight, IsTotalQueryBound, isQueryBound_map_iff] using hashBound mode input
  | check =>
    cases stack with
    | nil => trivial
    | cons pub rest =>
      cases rest with
      | nil => trivial
      | cons signature tail =>
        simpa only [execOp, opWeight, IsTotalQueryBound, isQueryBound_map_iff] using verifyBound context signature pub
  | _ => trivial

include hashBound verifyBound in
theorem execInstruction_bound (context : Bytes) (instruction : Bytecode.Instruction) (stack : Stack) :
    IsTotalQueryBound (execInstruction crypto context instruction stack) (instructionWeight hashes verifies instruction) := by
  cases instruction with
  | push bytes => trivial
  | op op => exact execOp_bound crypto hashes verifies hashBound verifyBound context op stack

include hashBound verifyBound in
theorem exec_bound (token : Token) (state : State) :
    IsTotalQueryBound (EffectfulScript.exec crypto token state) (tokenWeight hashes verifies token) := by
  obtain ⟨stack, context⟩ := state
  cases token with
  | base instruction =>
    simpa only [EffectfulScript.exec, tokenWeight, IsTotalQueryBound, isQueryBound_map_iff] using
      execInstruction_bound crypto hashes verifies hashBound verifyBound context instruction stack
  | separator suffix => trivial
  | check =>
    cases stack with
    | nil => trivial
    | cons pub rest =>
      cases rest with
      | nil => trivial
      | cons signature tail =>
        simpa only [EffectfulScript.exec, tokenWeight, IsTotalQueryBound, isQueryBound_map_iff] using verifyBound context signature pub

include hashBound verifyBound in
/-- Every possible answer path, including failure, obeys the syntactic
sum of primitive costs. Repeated hash calls are counted each time. -/
theorem run_bound (code : List Token) (state : State) :
    IsTotalQueryBound (EffectfulScript.run crypto code state) (weight hashes verifies code) := by
  induction code generalizing state with
  | nil => trivial
  | cons token rest ih =>
    change IsTotalQueryBound (EffectfulScript.exec crypto token state >>= _) (tokenWeight hashes verifies token + weight hashes verifies rest)
    apply isTotalQueryBound_bind (exec_bound crypto hashes verifies hashBound verifyBound token state)
    intro next
    cases next with
    | none => trivial
    | some state => exact ih state

include hashBound verifyBound in
theorem execute_bound (script : Bytes) (witness : Stack) :
    IsTotalQueryBound (EffectfulScript.execute crypto script witness)
      (((Segwit.decode script).map (weight hashes verifies)).getD 0) := by
  cases decoded : Segwit.decode script with
  | none => simp only [EffectfulScript.execute, decoded]; trivial
  | some code =>
    simpa only [EffectfulScript.execute, decoded, Option.map_some, Option.getD_some] using
      run_bound crypto hashes verifies hashBound verifyBound code ⟨witness, script⟩

include hashBound verifyBound in
theorem accepts_bound (script : Bytes) (witness : Stack) :
    IsTotalQueryBound (EffectfulScript.accepts crypto script witness)
      (((Segwit.decode script).map (weight hashes verifies)).getD 0) := by
  simpa only [EffectfulScript.accepts, IsTotalQueryBound, isQueryBound_map_iff] using
    execute_bound crypto hashes verifies hashBound verifyBound script witness
end Budget

section Concrete
variable {bound : Nat}

/-- RIPEMD queries remain in the full typed execution. Only the already
fixed terminal table is interpreted purely in the SHA-only compiler. -/
theorem ripe_compile_bound (terminal : Input bound → Terminal) (input : Bytes) :
    IsTotalQueryBound (OracleScript.compile terminal (OraclePrimitives.ripe input)) 0 := by
  unfold OraclePrimitives.ripe
  split <;> simp [OracleScript.compile, OracleScript.route, IsTotalQueryBound]

theorem scriptHash_compile_bound (terminal : Input bound → Terminal) (mode : Bool) (input : Bytes) :
    IsTotalQueryBound (OracleScript.compile terminal (OraclePrimitives.scriptHash mode input))
      (if mode then 1 else 0) := by
  cases mode with
  | false => exact ripe_compile_bound terminal input
  | true =>
    simp only [OraclePrimitives.scriptHash, ite_true, OracleScript.compile, simulateQ_bind]
    apply isTotalQueryBound_bind (OracleScript.compile_budget terminal _ 1 (OraclePrimitives.sha_budget input)) (n₂ := 0)
    intro value
    cases value with
    | none => trivial
    | some middle => exact ripe_compile_bound terminal (List.ofFn middle)

theorem hash_compile_bound (terminal : Input bound → Terminal) (context : Context)
    (mode : Bool) (input : Bytes) :
    IsTotalQueryBound ((OracleScript.crypto terminal context).hash mode input) (if mode then 1 else 0) := by
  change IsTotalQueryBound (OracleScript.compile terminal (OraclePrimitives.hashBytes mode input)) _
  simp only [OraclePrimitives.hashBytes, OracleScript.compile, simulateQ_map]
  apply (isQueryBound_map_iff _ _ _ _ _).mpr
  exact scriptHash_compile_bound terminal mode input

attribute [local irreducible] fullBytes

/-- All original compiled Script executions, including early failures,
make at most 272 SHA queries for the fixed expected script. -/
theorem expected_sha_bound (terminal : Input bound → Terminal) (context : Context)
    (pool : Bytecode.CommitmentPool) {first : Nat} (supported : first ∈ [55, 56, 57, 58])
    (pub : Bytes) (pubFits : pub.length ≤ 75) (witness : Stack) :
    IsTotalQueryBound (EffectfulScript.accepts (OracleScript.crypto terminal context)
      (fullBytes pool first pub) witness) 272 := by
  have budget := accepts_bound (OracleScript.crypto terminal context) (fun mode => if mode then 1 else 0) 8
    (hash_compile_bound terminal context) (OracleScript.verify_budget terminal context) (fullBytes pool first pub) witness
  rw [full_weight _ _ pool supported pub pubFits] at budget
  exact budget

/-- Full SHA/RIPEMD interface cost: HASH160 uses two queries and
RIPEMD160 uses one. These are all original queries, not a cache model. -/
theorem hash_full_bound (mode : Bool) (input : Bytes) :
    IsTotalQueryBound (OraclePrimitives.hashBytes (bound := bound) mode input) (if mode then 2 else 1) := by
  cases mode with
  | false =>
    simp only [OraclePrimitives.hashBytes, OraclePrimitives.scriptHash, Bool.false_eq_true, ite_false]
    exact (isQueryBound_map_iff _ _ _ _ _).mpr (OraclePrimitives.ripe_budget input)
  | true => exact OraclePrimitives.hashBytes_budget true input

theorem expected_full_bound (context : Context) (pool : Bytecode.CommitmentPool)
    {first : Nat} (supported : first ∈ [55, 56, 57, 58]) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (witness : Stack) :
    IsTotalQueryBound (EffectfulScript.accepts (OracleScript.fullCrypto (bound := bound) context)
      (fullBytes pool first pub) witness) 283 := by
  have budget := accepts_bound (OracleScript.fullCrypto (bound := bound) context) (fun mode => if mode then 2 else 1) 8
    hash_full_bound (OraclePrimitives.verify_budget context) (fullBytes pool first pub) witness
  rw [full_weight _ _ pool supported pub pubFits] at budget
  exact budget

/-- A structural byte predicate only: every successfully split witness
script is the expected bytes. Malformed parsing still rejects normally. -/
def Expected (pool : Bytecode.CommitmentPool) (first : Nat) (pub raw : Bytes) (index : Nat) (coins : UtxoSet) : Prop :=
  ∀ prepared, prepare raw index coins = some prepared → ∀ script witness,
    splitWitness prepared.wire = some (script, witness) → script = fullBytes pool first pub

def expectedBytes (pool : Bytecode.CommitmentPool) (first : Nat) (pub raw : Bytes) (index : Nat) (coins : UtxoSet) : Bool :=
  match prepare raw index coins with
  | none => true
  | some prepared => match splitWitness prepared.wire with
    | none => true
    | some (script, _) => decide (script = fullBytes pool first pub)

theorem expected_iff (pool : Bytecode.CommitmentPool) (first : Nat) (pub raw : Bytes) (index : Nat) (coins : UtxoSet) :
    Expected pool first pub raw index coins ↔ expectedBytes pool first pub raw index coins = true := by
  unfold Expected expectedBytes
  cases found : prepare raw index coins with
  | none => simp
  | some prepared =>
    simp only [Option.some.injEq]
    cases split : splitWitness prepared.wire with
    | none => simp [split]
    | some pair =>
      rcases pair with ⟨script, witness⟩
      simp [split]

instance (pool : Bytecode.CommitmentPool) (first : Nat) (pub raw : Bytes) (index : Nat) (coins : UtxoSet) :
    Decidable (Expected pool first pub raw index coins) :=
  decidable_of_iff (expectedBytes pool first pub raw index coins = true)
    (expected_iff pool first pub raw index coins).symm

theorem native_expected_bound (terminal : Input bound → Terminal) (context : Context)
    (pool : Bytecode.CommitmentPool) {first : Nat} (supported : first ∈ [55, 56, 57, 58])
    (pub : Bytes) (pubFits : pub.length ≤ 75) (scriptSig locking : Bytes) (wire : List Bytes)
    (same : ∀ script witness, splitWitness wire = some (script, witness) → script = fullBytes pool first pub) :
    IsTotalQueryBound (RawOracleVerifier.native terminal context scriptSig locking wire) 273 := by
  unfold RawOracleVerifier.native
  cases split : splitWitness wire with
  | none => trivial
  | some pair =>
    rcases pair with ⟨script, witness⟩
    have exactScript := same script witness split
    subst script
    dsimp only
    split
    · apply isTotalQueryBound_bind (RawOracleVerifier.sha_bound terminal _) (n₂ := 272)
      intro value
      cases value with
      | none => trivial
      | some value =>
        dsimp only
        split
        · exact expected_sha_bound terminal context pool supported pub pubFits witness
        · trivial
    · trivial

theorem generated_expected_bound (terminal : Input bound → Terminal) (pool : Bytecode.CommitmentPool)
    {first : Nat} (supported : first ∈ [55, 56, 57, 58]) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (raw : Bytes) (index : Nat) (coins : UtxoSet) (expected : Expected pool first pub raw index coins) :
    IsTotalQueryBound (RawOracleVerifier.generated terminal pool first pub raw index coins) 274 := by
  unfold RawOracleVerifier.generated
  rw [Generator.script_eq_fullBytes pool supported pub pubFits]
  cases found : prepare raw index coins with
  | none => trivial
  | some prepared =>
    apply isTotalQueryBound_bind (RawOracleVerifier.sha_bound terminal _) (n₂ := 273)
    intro value
    cases value with
    | none => trivial
    | some value =>
      dsimp only
      split
      · exact native_expected_bound terminal prepared.context pool supported pub pubFits
          prepared.input.scriptSig prepared.output.script prepared.wire (expected prepared found)
      · trivial

attribute [local irreducible] RawOracleVerifier.generated RawCheckedMetadata.report RawCheckedMetadata.program
  RawCheckedMetadata.complete

/-- The actual unchanged verifier and report program, restricted only by
parsed witness bytes. Report still executes all its original queries. -/
theorem program_expected_bound (large : 4000000 ≤ bound) (terminal : Input bound → Terminal)
    (pool : Bytecode.CommitmentPool) {first : Nat} (supported : first ∈ [55, 56, 57, 58])
    (pub : Bytes) (pubFits : pub.length ≤ 75) (raw : Bytes) (index : Nat) (coins : UtxoSet)
    (expected : Expected pool first pub raw index coins) :
    IsTotalQueryBound (RawCheckedMetadata.program large terminal pool first pub pubFits raw index coins) 282 := by
  unfold RawCheckedMetadata.program
  apply isTotalQueryBound_bind (generated_expected_bound terminal pool supported pub pubFits raw index coins expected) (n₂ := 8)
  intro accepted
  cases accepted
  · trivial
  · exact (isQueryBound_map_iff _ _ _ _ _).mpr (RawCheckedMetadata.report_budget large terminal pool first pub pubFits raw index coins)

/-- The 58 completion calls are retained: this theorem only reduces the
expected script's exact syntactic cost, not actual cache/history effects. -/
theorem complete_expected_bound (large : 4000000 ≤ bound) (terminal : Input bound → Terminal)
    (pool : Bytecode.CommitmentPool) {first : Nat} (supported : first ∈ [55, 56, 57, 58])
    (pub : Bytes) (pubFits : pub.length ≤ 75) (raw : Bytes) (index : Nat) (coins : UtxoSet)
    (expected : Expected pool first pub raw index coins) :
    IsTotalQueryBound (RawCheckedMetadata.complete large terminal pool first pub pubFits raw index coins) 340 := by
  rw [RawCheckedMetadata.complete]
  exact ComponentCompletion.completion_bound (by omega) RawCheckedMetadata.requests
    (RawCheckedMetadata.program large terminal pool first pub pubFits raw index coins) 282 29
    (program_expected_bound large terminal pool supported pub pubFits raw index coins expected)
    RawCheckedMetadata.requests_bound

/-- Byte-selected all-path budgets retain the arbitrary differing-script
branch. Using 340 unconditionally would be unsound without a new collision
split and its complete probability composition. -/
theorem complete_split_bound (large : 4000000 ≤ bound) (terminal : Input bound → Terminal)
    (pool : Bytecode.CommitmentPool) {first : Nat} (supported : first ∈ [55, 56, 57, 58])
    (pub : Bytes) (pubFits : pub.length ≤ 75) (raw : Bytes) (index : Nat) (coins : UtxoSet) :
    IsTotalQueryBound (RawCheckedMetadata.complete large terminal pool first pub pubFits raw index coins)
      (if Expected pool first pub raw index coins then 340 else 80068) := by
  split
  · exact complete_expected_bound large terminal pool supported pub pubFits raw index coins ‹_›
  · exact RawCheckedMetadata.complete_budget large terminal pool first pub pubFits raw index coins

/-- The byte check is justified on accepted spends only through the
original differing-script collision split. The collision names the actual
parsed script and witness; it is not discarded to improve the budget. -/
theorem accepted_expected_or_collision (tables : ByteOracleDomains.FullTables bound)
    (pool : Bytecode.CommitmentPool) {first : Nat} (supported : first ∈ [55, 56, 57, 58])
    (pub : Bytes) (pubFits : pub.length ≤ 75) (raw : Bytes) (index : Nat) (coins : UtxoSet)
    (accepted : OracleSoundness.verifyGenerated (OraclePrimitives.algorithms tables) pool first pub raw index coins = true) :
    Expected pool first pub raw index coins ∨
      ∃ prepared : Prepared raw index coins, prepare raw index coins = some prepared ∧
        ∃ (script : Bytes) (witness : Stack), prepared.wire = witness.reverse ++ [script] ∧
          HashCollision (OraclePrimitives.algorithms tables).sha256 (fullBytes pool first pub) script := by
  rw [OracleSoundness.verifyGenerated_eq_verify _ _ supported pub pubFits raw index coins] at accepted
  obtain ⟨prepared, found, _, cases⟩ := OracleSoundness.spend_trace (OraclePrimitives.algorithms tables)
    pool supported pub pubFits raw index coins accepted
  rcases cases with collision | honest
  · obtain ⟨script, witness, wire, _, _, different, equalHash⟩ := collision
    exact Or.inr ⟨prepared, found, script, witness, wire, different, equalHash⟩
  · obtain ⟨witness, wire, _, _, _, _, _⟩ := honest
    refine Or.inl ?_
    intro other otherFound script stack split
    have samePrepared : other = prepared := Option.some.inj (otherFound.symm.trans found)
    subst other
    have expectedSplit := (splitWitness_eq_some_iff prepared.wire (fullBytes pool first pub) witness).mpr wire
    rw [expectedSplit] at split
    exact (Prod.mk.inj (Option.some.inj split)).1.symm

/-- A pointwise accepted-byte corollary. It changes neither program nor
history, and is not by itself a uniform 340-query adversary reduction. -/
theorem accepted_complete_bound_or_collision (large : 4000000 ≤ bound)
    (tables : ByteOracleDomains.FullTables bound) (pool : Bytecode.CommitmentPool)
    {first : Nat} (supported : first ∈ [55, 56, 57, 58]) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (raw : Bytes) (index : Nat) (coins : UtxoSet)
    (accepted : OracleSoundness.verifyGenerated (OraclePrimitives.algorithms tables) pool first pub raw index coins = true) :
    IsTotalQueryBound (RawCheckedMetadata.complete large tables.2 pool first pub pubFits raw index coins) 340 ∨
      ∃ prepared : Prepared raw index coins, prepare raw index coins = some prepared ∧
        ∃ (script : Bytes) (witness : Stack), prepared.wire = witness.reverse ++ [script] ∧
          HashCollision (OraclePrimitives.algorithms tables).sha256 (fullBytes pool first pub) script := by
  rcases accepted_expected_or_collision tables pool supported pub pubFits raw index coins accepted with expected | collision
  · exact Or.inl (complete_expected_bound large tables.2 pool supported pub pubFits raw index coins expected)
  · exact Or.inr collision

end Concrete
end PQSBImprove.Security.ExpectedScriptCost
