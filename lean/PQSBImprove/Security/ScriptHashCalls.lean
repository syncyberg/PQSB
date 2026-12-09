/- Exact hash-call provenance for the charged Script interpreter. A fresh
20-byte value outside the public pool proves that every accepted opening was
actually hashed: replacing only uncalled hashes preserves execution, while
an uncalled opening could not authenticate against any public commitment.
This is a deterministic argument, with no random-oracle assumption. -/
import PQSBImprove.Security.BaseClassifierDecoderReads
import PQSBImprove.Security.DecodedScriptBounds

namespace PQSBImprove.Security.ScriptHashCalls
open OracleComp OracleSpec Selection Segwit Resources TypedHashChain

/-- Hash calls are recorded at their actual pre-instruction stack. -/
def atStep : Token → State → List (Bool × Bytes)
  | .base (.op (.hash mode)), ⟨input :: _, _⟩ => [(mode, input)]
  | _, _ => []

def calls (crypto : Segwit.Crypto) : List Token → State → List (Bool × Bytes)
  | [], _ => []
  | token :: rest, state => atStep token state ++
      match Segwit.exec crypto token state with
      | none => []
      | some next => calls crypto rest next

def scriptCalls (crypto : Segwit.Crypto) (script : Bytes) (witness : Stack) : List (Bool × Bytes) :=
  match Segwit.decode script with
  | none => []
  | some code => calls crypto code ⟨witness, script⟩

theorem exec_same (left right : Segwit.Crypto) (token : Token) (state : State)
    (hashes : ∀ mode input, (mode, input) ∈ atStep token state → left.hash mode input = right.hash mode input)
    (verifies : left.verify = right.verify) :
    Segwit.exec left token state = Segwit.exec right token state := by
  rcases state with ⟨stack, context⟩
  cases token with
  | separator suffix => rfl
  | check =>
    cases stack with
    | nil => rfl
    | cons pub rest => cases rest with
      | nil => rfl
      | cons signature rest => simp only [Segwit.exec, verifies]
  | base instruction =>
    cases instruction with
    | push input => rfl
    | op op =>
      cases op with
      | hash mode =>
        cases stack with
        | nil => rfl
        | cons input rest =>
          simp only [Segwit.exec, Bytecode.execInstruction, Bytecode.execOp, Segwit.Crypto.atContext,
            hashes mode input List.mem_cons_self]
      | check =>
        cases stack with
        | nil => rfl
        | cons pub rest => cases rest with
          | nil => rfl
          | cons signature rest =>
            simp only [Segwit.exec, Bytecode.execInstruction, Bytecode.execOp, Segwit.Crypto.atContext, verifies]
            rfl
      | _ =>
        cases stack with
        | nil => rfl
        | cons first rest => cases rest with
          | nil => rfl
          | cons second tail => cases tail <;> rfl

theorem run_same (left right : Segwit.Crypto) (code : List Token) (state : State)
    (hashes : ∀ mode input, (mode, input) ∈ calls left code state → left.hash mode input = right.hash mode input)
    (verifies : left.verify = right.verify) :
    Segwit.run left code state = Segwit.run right code state := by
  induction code generalizing state with
  | nil => rfl
  | cons token rest ih =>
    have step := exec_same left right token state
      (fun mode input present => hashes mode input (List.mem_append_left _ present)) verifies
    cases next : Segwit.exec left token state with
    | none => simp only [Segwit.run, ← step, next, Option.bind_none]
    | some output =>
      simp only [Segwit.run, ← step, next, Option.bind_some]
      apply ih
      intro mode input present
      apply hashes mode input
      simp only [calls, next]
      exact List.mem_append_right _ present

theorem accepts_same (left right : Segwit.Crypto) (script : Bytes) (witness : Stack)
    (hashes : ∀ mode input, (mode, input) ∈ scriptCalls left script witness → left.hash mode input = right.hash mode input)
    (verifies : left.verify = right.verify) :
    Segwit.accepts left script witness = Segwit.accepts right script witness := by
  have same : Segwit.execute left script witness = Segwit.execute right script witness := by
    cases decoded : Segwit.decode script with
    | none => simp only [Segwit.execute, decoded, Option.bind_none]
    | some code =>
      simp only [Segwit.execute, decoded, Option.bind_some]
      exact run_same left right code ⟨witness, script⟩ (by simpa only [scriptCalls, decoded] using hashes) verifies
  simp only [Segwit.accepts, same]

/-- Every finite public pool omits some valid 20-byte digest. -/
theorem fresh_digest (pool : Bytecode.CommitmentPool) :
    ∃ fresh : Terminal, ∀ index, fresh ≠ pool index := by
  have absent : ¬ Function.Surjective pool := by
    intro surjective
    have size := Fintype.card_le_of_surjective pool surjective
    rw [Fintype.card_fin, terminal_card] at size
    norm_num at size
  simpa only [Function.Surjective, not_forall, not_exists, ne_eq, eq_comm] using absent

/-- All eight original opening slots occur in the actual pure execution's
hash calls. The proof neither assumes a selected index nor hash injectivity. -/
theorem opening_called (crypto : Segwit.Crypto)
    (hashSize : ∀ mode input, Digest (crypto.hash mode input))
    (keyLength : ∀ context signature pub, crypto.verify context signature pub = true → KeyLength pub)
    (pool : Bytecode.CommitmentPool) {first : Nat} (supported : first ∈ [55, 56, 57, 58])
    (pub : Bytes) (pubFits : pub.length ≤ 75) (witness : Stack)
    (accepted : Segwit.accepts crypto (fullBytes pool first pub) witness = true) (index : Fin 8) :
    ∃ input, witness[5 * index.val + 2]? = some input ∧
      (true, input) ∈ scriptCalls crypto (fullBytes pool first pub) witness := by
  classical
  obtain ⟨fresh, omitted⟩ := fresh_digest pool
  let observed := scriptCalls crypto (fullBytes pool first pub) witness
  let modified : Segwit.Crypto :=
    ⟨fun mode input => if (mode, input) ∈ observed then crypto.hash mode input else List.ofFn fresh, crypto.verify⟩
  have modifiedSize (mode : Bool) (input : Bytes) : Digest (modified.hash mode input) := by
    dsimp only [modified]
    split
    · exact hashSize mode input
    · simp [Digest]
  have same := accepts_same crypto modified (fullBytes pool first pub) witness
    (fun mode input present => by simp only [modified, show (mode, input) ∈ observed from present, ite_true]) rfl
  have success : Segwit.accepts modified (fullBytes pool first pub) witness = true := same.symm.trans accepted
  obtain ⟨before, frames, signature, depths, openings, tags, rest, selected, raws,
    _, _, _, _, _, _, _, _, model, _, openingChecks, _⟩ :=
    full_script_bound modified modifiedSize keyLength pool supported pub pubFits witness success
  obtain ⟨positions, _, _, _, _, _, _, _, openingValues, _, _⟩ := indexed_tag_selection pool model
  obtain ⟨frame, _, atSlot, checked⟩ := openingChecks index
  refine ⟨frame.opening, atSlot, ?_⟩
  by_contra missing
  have excluded : (true, frame.opening) ∉ observed := missing
  have equality : List.ofFn fresh = List.ofFn (pool (positions index)) := by
    rw [← openingValues]
    simpa only [modified, excluded, ite_false] using checked
  exact omitted (positions index) (List.ofFn_inj.mp equality)

section Coverage
variable {Query : Type} {spec : OracleSpec Query}

theorem step_coverage (crypto : EffectfulScript.Crypto spec) (answer : (query : Query) → spec query)
    (token : Token) (state : State) (mode : Bool) (input : Bytes)
    (present : (mode, input) ∈ atStep token state) :
    tableQueryLog (crypto.hash mode input) answer ⊆ tableQueryLog (EffectfulScript.exec crypto token state) answer := by
  cases token with
  | separator _ | check => simp only [atStep, List.not_mem_nil] at present
  | base instruction =>
    cases instruction with
    | push _ => simp only [atStep, List.not_mem_nil] at present
    | op op =>
      cases op <;> try { simp only [atStep, List.not_mem_nil] at present }
      rename_i actualMode
      rcases state with ⟨stack, context⟩
      cases stack with
      | nil => simp only [atStep, List.not_mem_nil] at present
      | cons actual rest =>
        have same : (mode, input) = (actualMode, actual) := List.mem_singleton.mp present
        cases same
        simp only [EffectfulScript.exec, EffectfulScript.execInstruction, EffectfulScript.execOp,
          tableQueryLog, runLog_map]
        exact List.Subset.refl _

theorem run_coverage (crypto : EffectfulScript.Crypto spec) (answer : (query : Query) → spec query)
    (code : List Token) (state : State) (mode : Bool) (input : Bytes)
    (present : (mode, input) ∈ calls (crypto.eval answer) code state) :
    tableQueryLog (crypto.hash mode input) answer ⊆ tableQueryLog (EffectfulScript.run crypto code state) answer := by
  induction code generalizing state with
  | nil => simp only [calls, List.not_mem_nil] at present
  | cons token rest ih =>
    simp only [EffectfulScript.run, tableQueryLog_bind, EffectfulScript.exec_eval]
    rcases List.mem_append.mp present with head | tail
    · intro entry member
      exact List.mem_append_left _ (step_coverage crypto answer token state mode input head member)
    · cases next : Segwit.exec (crypto.eval answer) token state with
      | none => simp only [next, List.not_mem_nil] at tail
      | some output =>
        intro entry member
        exact List.mem_append_right _ (ih output (by simpa only [next] using tail) member)

theorem script_coverage (crypto : EffectfulScript.Crypto spec) (answer : (query : Query) → spec query)
    (script : Bytes) (witness : Stack) (mode : Bool) (input : Bytes)
    (present : (mode, input) ∈ scriptCalls (crypto.eval answer) script witness) :
    tableQueryLog (crypto.hash mode input) answer ⊆
      tableQueryLog (EffectfulScript.accepts crypto script witness) answer := by
  have logged : tableQueryLog (EffectfulScript.accepts crypto script witness) answer =
      tableQueryLog (EffectfulScript.execute crypto script witness) answer := by
    simp only [EffectfulScript.accepts, tableQueryLog, runLog_map]
  rw [logged]
  cases decoded : Segwit.decode script with
  | none => simp only [scriptCalls, decoded, List.not_mem_nil] at present
  | some code =>
    simpa only [EffectfulScript.execute, decoded] using
      run_coverage crypto answer code ⟨witness, script⟩ mode input
        (by simpa only [scriptCalls, decoded] using present)

end Coverage

/-- Reachable stack/context bounds preserve the call list as well as the
final value. No agreement on out-of-domain hash inputs is required. -/
theorem calls_bounded_eq (left right : Segwit.Crypto) (allowed : Bytes → Prop)
    (hashBound : ∀ mode input, (left.hash mode input).length ≤ 520)
    (hashSame : ∀ mode input, input.length ≤ 520 → left.hash mode input = right.hash mode input)
    (verifySame : ∀ context, allowed context → ∀ signature pub,
      left.verify context signature pub = right.verify context signature pub)
    (code : List Token) (literals : ∀ token ∈ code, LiteralBounded token)
    (contexts : ∀ token ∈ code, BoundedScript.ContextValid allowed token)
    (state : State) (contextValid : allowed state.context) (bounded : ItemsBounded state.stack) :
    calls left code state = calls right code state := by
  induction code generalizing state with
  | nil => rfl
  | cons token rest ih =>
    have same := BoundedScript.exec_eq left right allowed hashSame verifySame token state contextValid bounded
    cases step : Segwit.exec left token state with
    | none => simp only [calls, ← same, step]
    | some next =>
      have nextBound := (exec_resources left hashBound (literals token (by simp)) bounded step).1
      have nextContext := BoundedScript.exec_context allowed left (contexts token (by simp)) contextValid step
      simp only [calls, ← same, step]
      exact congrArg (atStep token state ++ ·)
        (ih (fun t h => literals t (by simp [h])) (fun t h => contexts t (by simp [h])) next nextContext nextBound)

theorem scriptCalls_bounded_eq (left right : Segwit.Crypto)
    (hashBound : ∀ mode input, (left.hash mode input).length ≤ 520)
    (hashSame : ∀ mode input, input.length ≤ 520 → left.hash mode input = right.hash mode input)
    (script : Bytes)
    (verifySame : ∀ context, context.length ≤ script.length → ∀ signature pub,
      left.verify context signature pub = right.verify context signature pub)
    (witness : Stack) (bounded : ItemsBounded witness) :
    scriptCalls left script witness = scriptCalls right script witness := by
  cases decoded : Segwit.decode script with
  | none => simp only [scriptCalls, decoded]
  | some code =>
    simp only [scriptCalls, decoded]
    obtain ⟨_, literals, contexts⟩ := DecodedScriptBounds.decoded decoded
    exact calls_bounded_eq left right (fun context => context.length ≤ script.length)
      hashBound hashSame verifySame code literals contexts ⟨witness, script⟩ le_rfl bounded

end PQSBImprove.Security.ScriptHashCalls
