/- Charged concrete hash and signature primitives over the shared finite
SHA256/RIPEMD160 interface. Oversized inputs return failure; they are never
silently replaced by fresh independent hash values. Exact interpreter
refinement below is stated under the concrete byte-domain obligations.
The curve, DER parser and BIP143 serialization are the existing executable
definitions. No native cryptographic implementation or sampling claim is
introduced by this compiler. -/
import PQSBImprove.Security.FullChallengeProgram
import PQSBImprove.Security.CompletionExecution

namespace PQSBImprove.Security.OraclePrimitives
open OracleComp OracleSpec Selection Encoding Segwit Transaction Sighash
open TypedHashChain ByteOracleDomains FullChallengeProgram

variable {bound : Nat}

def sha (input : Bytes) : OracleComp (SharedBaseQueries.RawSpec bound) (Option Middle) :=
  if fits : input.length ≤ bound then
    (some ∘ decodeMiddle) <$> liftM ((FullInput bound →ₒ Item).query (.inl (ofBytes input fits)))
  else pure none

def ripe (input : Bytes) : OracleComp (SharedBaseQueries.RawSpec bound) (Option Terminal) :=
  if fits : input.length ≤ bound then
    (some ∘ decodeTerminal) <$> liftM ((FullInput bound →ₒ Item).query (.inr (0, ofBytes input fits)))
  else pure none

def hash256 (input : Bytes) : OracleComp (SharedBaseQueries.RawSpec bound) (Option Middle) := do
  match ← sha input with
  | none => pure none
  | some middle => sha (List.ofFn middle)

def scriptHash (mode : Bool) (input : Bytes) : OracleComp (SharedBaseQueries.RawSpec bound) (Option Terminal) :=
  if mode then do
    match ← sha input with
    | none => pure none
    | some middle => ripe (List.ofFn middle)
  else ripe input

/-- Total functions used only as an interpretation of the same bounded
tables. Successful compiled calls prove that their arguments are in-domain. -/
def algorithms (tables : FullTables bound) : OracleSoundness.Algorithms where
  sha256 input := if fits : input.length ≤ bound then tables.1 (ofBytes input fits) else zeroHash
  ripemd160 input := if fits : input.length ≤ bound then tables.2 (ofBytes input fits) else fun _ => 0

theorem sha_eval (tables : FullTables bound) (input : Bytes) (fits : input.length ≤ bound) :
    evalWithAnswerFn (QueryImpl.ofFn (liftFull tables)) (sha input) = some ((algorithms tables).sha256 input) := by
  simp only [sha, algorithms, fits, dite_true, evalWithAnswerFn_map, evalWithAnswerFn_liftM_query,
    QueryImpl.ofFn_apply, liftFull, Function.comp_apply, decodeMiddle_embed]

theorem ripe_eval (tables : FullTables bound) (input : Bytes) (fits : input.length ≤ bound) :
    evalWithAnswerFn (QueryImpl.ofFn (liftFull tables)) (ripe input) = some ((algorithms tables).ripemd160 input) := by
  simp only [ripe, algorithms, fits, dite_true, evalWithAnswerFn_map, evalWithAnswerFn_liftM_query,
    QueryImpl.ofFn_apply, liftFull, Function.comp_apply, decodeTerminal_embed]

theorem sha_oversized (input : Bytes) (oversized : bound < input.length) :
    sha (bound := bound) input = pure none := by simp only [sha, Nat.not_le.mpr oversized, dite_false]

theorem ripe_oversized (input : Bytes) (oversized : bound < input.length) :
    ripe (bound := bound) input = pure none := by simp only [ripe, Nat.not_le.mpr oversized, dite_false]

theorem hash256_eval (enough : 32 ≤ bound) (tables : FullTables bound) (input : Bytes)
    (fits : input.length ≤ bound) :
    evalWithAnswerFn (QueryImpl.ofFn (liftFull tables)) (hash256 input) = some ((algorithms tables).hash256 input) := by
  simp only [hash256, evalWithAnswerFn_bind, sha_eval tables input fits]
  exact sha_eval tables (List.ofFn ((algorithms tables).sha256 input)) (by simpa using enough)

theorem scriptHash_eval (enough : 32 ≤ bound) (tables : FullTables bound) (mode : Bool) (input : Bytes)
    (fits : input.length ≤ bound) :
    evalWithAnswerFn (QueryImpl.ofFn (liftFull tables)) (scriptHash mode input) =
      some ((algorithms tables).scriptHash mode input) := by
  cases mode with
  | false => exact ripe_eval tables input fits
  | true =>
    simp only [scriptHash, ite_true, evalWithAnswerFn_bind, sha_eval tables input fits]
    exact ripe_eval tables (List.ofFn ((algorithms tables).sha256 input)) (by simpa using enough)

theorem sha_budget (input : Bytes) : IsTotalQueryBound (sha (bound := bound) input) 1 := by
  unfold sha
  split <;> simp [IsTotalQueryBound]

theorem ripe_budget (input : Bytes) : IsTotalQueryBound (ripe (bound := bound) input) 1 := by
  unfold ripe
  split <;> simp [IsTotalQueryBound]

theorem hash256_budget (input : Bytes) : IsTotalQueryBound (hash256 (bound := bound) input) 2 := by
  unfold hash256
  apply isTotalQueryBound_bind (sha_budget input) (n₂ := 1)
  intro value
  cases value with
  | none => trivial
  | some middle => exact sha_budget (List.ofFn middle)

theorem scriptHash_budget (mode : Bool) (input : Bytes) :
    IsTotalQueryBound (scriptHash (bound := bound) mode input) 2 := by
  cases mode with
  | false => exact (ripe_budget input).mono (by omega)
  | true =>
    simp only [scriptHash, ite_true]
    apply isTotalQueryBound_bind (sha_budget input) (n₂ := 1)
    intro value
    cases value with
    | none => trivial
    | some middle => exact ripe_budget (List.ofFn middle)

def prevouts (context : Context) (hashType : UInt8) :
    OracleComp (SharedBaseQueries.RawSpec bound) (Option Middle) :=
  if anyoneCanPay hashType then pure (some zeroHash)
  else hash256 (context.tx.inputs.flatMap fun input => input.previous.bytes)

def sequences (context : Context) (hashType : UInt8) :
    OracleComp (SharedBaseQueries.RawSpec bound) (Option Middle) :=
  if anyoneCanPay hashType || baseMode hashType == 2 || baseMode hashType == 3 then pure (some zeroHash)
  else hash256 (context.tx.inputs.flatMap fun input => littleEndian 4 input.sequence.toNat)

def outputs (context : Context) (hashType : UInt8) :
    OracleComp (SharedBaseQueries.RawSpec bound) (Option Middle) :=
  if baseMode hashType = 2 then pure (some zeroHash)
  else if baseMode hashType = 3 then
    match context.tx.outputs[context.inputIndex.val]? with
    | none => pure (some zeroHash)
    | some output => hash256 output.bytes
  else hash256 (context.tx.outputs.flatMap Output.bytes)

def preimage (context : Context) (script : Bytes) (hashType : UInt8) :
    OracleComp (SharedBaseQueries.RawSpec bound) (Option Bytes) := do
  let previous ← prevouts context hashType
  let sequence ← sequences context hashType
  let output ← outputs context hashType
  pure (match previous, sequence, output with
    | some p, some s, some o => some
      ([littleEndian 4 context.tx.version.toNat, List.ofFn p, List.ofFn s,
        context.input.previous.bytes, serializedScript script, littleEndian 8 context.amount.toNat,
        littleEndian 4 context.input.sequence.toNat, List.ofFn o,
        littleEndian 4 context.tx.locktime.toNat, littleEndian 4 hashType.toNat].flatten)
    | _, _, _ => none)

def message (context : Context) (script : Bytes) (hashType : UInt8) :
    OracleComp (SharedBaseQueries.RawSpec bound) (Option Middle) := do
  match ← preimage context script hashType with
  | none => pure none
  | some input => hash256 input

def ComponentFits (context : Context) : Prop :=
  ∀ input ∈ ComponentDependencies.inputs context, input.length ≤ bound

theorem prevouts_eval (enough : 32 ≤ bound) (tables : FullTables bound) (context : Context)
    (fits : ComponentFits (bound := bound) context) (hashType : UInt8) :
    evalWithAnswerFn (QueryImpl.ofFn (liftFull tables)) (prevouts context hashType) =
      some (prevoutsHash (algorithms tables).hash256 context.tx hashType) := by
  unfold prevouts prevoutsHash
  split
  · rfl
  · exact hash256_eval enough tables _ (fits _ (ComponentDependencies.all_mem_inputs context (by simp [ComponentDependencies.allInputs, ContextBinding.prevoutBytes])))

theorem sequences_eval (enough : 32 ≤ bound) (tables : FullTables bound) (context : Context)
    (fits : ComponentFits (bound := bound) context) (hashType : UInt8) :
    evalWithAnswerFn (QueryImpl.ofFn (liftFull tables)) (sequences context hashType) =
      some (sequenceHash (algorithms tables).hash256 context.tx hashType) := by
  unfold sequences sequenceHash
  split
  · rfl
  · exact hash256_eval enough tables _ (fits _ (ComponentDependencies.all_mem_inputs context (by simp [ComponentDependencies.allInputs, ContextBinding.sequenceBytes])))

theorem outputs_eval (enough : 32 ≤ bound) (tables : FullTables bound) (context : Context)
    (fits : ComponentFits (bound := bound) context) (hashType : UInt8) :
    evalWithAnswerFn (QueryImpl.ofFn (liftFull tables)) (outputs context hashType) =
      some (outputsHash (algorithms tables).hash256 context hashType) := by
  unfold outputs outputsHash
  split
  · rfl
  · split
    · cases selected : context.tx.outputs[context.inputIndex.val]? with
      | none => rfl
      | some output =>
        exact hash256_eval enough tables _
          (fits _ (ComponentDependencies.selected_mem_inputs context output selected))
    · exact hash256_eval enough tables _ (fits _ (ComponentDependencies.all_mem_inputs context (by simp [ComponentDependencies.allInputs, ContextBinding.outputBytes])))

theorem preimage_eval (enough : 32 ≤ bound) (tables : FullTables bound) (context : Context)
    (fits : ComponentFits (bound := bound) context) (script : Bytes) (hashType : UInt8) :
    evalWithAnswerFn (QueryImpl.ofFn (liftFull tables)) (preimage context script hashType) =
      some (Sighash.preimage (algorithms tables).hash256 context script hashType) := by
  simp only [preimage, evalWithAnswerFn_bind, prevouts_eval enough tables context fits,
    sequences_eval enough tables context fits, outputs_eval enough tables context fits, evalWithAnswerFn_pure]
  rfl

theorem message_eval (enough : 32 ≤ bound) (tables : FullTables bound) (context : Context)
    (fits : ComponentFits (bound := bound) context) (script : Bytes)
    (scriptFits : 156 + compactWidth script.length + script.length ≤ bound) (hashType : UInt8) :
    evalWithAnswerFn (QueryImpl.ofFn (liftFull tables)) (message context script hashType) =
      some (digest (algorithms tables).hash256 context script hashType) := by
  simp only [message, evalWithAnswerFn_bind, preimage_eval enough tables context fits]
  exact hash256_eval enough tables _ (by simpa only [Sighash.preimage_length] using scriptFits)

theorem prevouts_budget (context : Context) (hashType : UInt8) :
    IsTotalQueryBound (prevouts (bound := bound) context hashType) 2 := by
  unfold prevouts
  split
  · trivial
  · exact hash256_budget _

theorem sequences_budget (context : Context) (hashType : UInt8) :
    IsTotalQueryBound (sequences (bound := bound) context hashType) 2 := by
  unfold sequences
  split
  · trivial
  · exact hash256_budget _

theorem outputs_budget (context : Context) (hashType : UInt8) :
    IsTotalQueryBound (outputs (bound := bound) context hashType) 2 := by
  unfold outputs
  split
  · trivial
  · split
    · cases context.tx.outputs[context.inputIndex.val]? with
      | none => trivial
      | some output => exact hash256_budget _
    · exact hash256_budget _

theorem preimage_budget (context : Context) (script : Bytes) (hashType : UInt8) :
    IsTotalQueryBound (preimage (bound := bound) context script hashType) 6 := by
  unfold preimage
  apply isTotalQueryBound_bind (prevouts_budget context hashType) (n₂ := 4)
  intro previous
  apply isTotalQueryBound_bind (sequences_budget context hashType) (n₂ := 2)
  intro sequence
  exact isTotalQueryBound_bind (outputs_budget (bound := bound) context hashType) (n₂ := 0)
    (fun _ => by trivial)

theorem message_budget (context : Context) (script : Bytes) (hashType : UInt8) :
    IsTotalQueryBound (message (bound := bound) context script hashType) 8 := by
  unfold message
  apply isTotalQueryBound_bind (preimage_budget context script hashType) (n₂ := 2)
  intro value
  cases value with
  | none => trivial
  | some input => exact hash256_budget input

def hashBytes (mode : Bool) (input : Bytes) : OracleComp (SharedBaseQueries.RawSpec bound) Bytes :=
  (fun result => (result.map List.ofFn).getD []) <$> scriptHash mode input

def verifyParsed (context : Context) (script : Bytes) (signature : Signature) (key : PublicKey) :
    OracleComp (SharedBaseQueries.RawSpec bound) Bool :=
  match Curve.decodePoint key with
  | none => pure false
  | some point => do
    match ← message context script signature.hashType with
    | none => pure false
    | some hashed => pure (Curve.verify point (unsigned (List.ofFn hashed)) signature.r signature.s)

def verify (context : Context) (script signature pub : Bytes) : OracleComp (SharedBaseQueries.RawSpec bound) Bool :=
  match parseSignature signature, parsePublicKey pub with
  | some decoded, some key =>
    if decoded.InRange then verifyParsed context script decoded key else pure false
  | _, _ => pure false

theorem hashBytes_eval (enough : 32 ≤ bound) (tables : FullTables bound) (mode : Bool) (input : Bytes)
    (fits : input.length ≤ bound) :
    evalWithAnswerFn (QueryImpl.ofFn (liftFull tables)) (hashBytes mode input) =
      List.ofFn ((algorithms tables).scriptHash mode input) := by
  simp only [hashBytes, evalWithAnswerFn_map, scriptHash_eval enough tables mode input fits,
    Option.map_some, Option.getD_some]

theorem verifyParsed_eval (enough : 32 ≤ bound) (tables : FullTables bound) (context : Context)
    (fits : ComponentFits (bound := bound) context) (script : Bytes)
    (scriptFits : 156 + compactWidth script.length + script.length ≤ bound)
    (signature : Signature) (key : PublicKey) :
    evalWithAnswerFn (QueryImpl.ofFn (liftFull tables)) (verifyParsed context script signature key) =
      ((algorithms tables).environment context).verify script signature key := by
  unfold verifyParsed ECDSA.Environment.verify OracleSoundness.Algorithms.environment Curve.environment
  dsimp only
  cases decoded : Curve.decodePoint key with
  | none => rfl
  | some point =>
    simp only [evalWithAnswerFn_bind, message_eval enough tables context fits script scriptFits,
      evalWithAnswerFn_pure]
    rfl

theorem verify_eval (enough : 32 ≤ bound) (tables : FullTables bound) (context : Context)
    (fits : ComponentFits (bound := bound) context) (script : Bytes)
    (scriptFits : 156 + compactWidth script.length + script.length ≤ bound) (signature pub : Bytes) :
    evalWithAnswerFn (QueryImpl.ofFn (liftFull tables)) (verify context script signature pub) =
      ((algorithms tables).environment context).backend.crypto.verify script signature pub := by
  change _ = ((algorithms tables).environment context).backend.verifyBytes script signature pub
  unfold verify Backend.verifyBytes
  cases parseSignature signature with
  | none => rfl
  | some parsed =>
    cases parsePublicKey pub with
    | none => rfl
    | some key =>
      dsimp only
      split
      · exact verifyParsed_eval enough tables context fits script scriptFits parsed key
      · rfl

theorem hashBytes_budget (mode : Bool) (input : Bytes) :
    IsTotalQueryBound (hashBytes (bound := bound) mode input) 2 :=
  (isQueryBound_map_iff _ _ _ _ _).mpr (scriptHash_budget mode input)

theorem verifyParsed_budget (context : Context) (script : Bytes) (signature : Signature) (key : PublicKey) :
    IsTotalQueryBound (verifyParsed (bound := bound) context script signature key) 8 := by
  unfold verifyParsed
  cases Curve.decodePoint key with
  | none => trivial
  | some point =>
    exact isTotalQueryBound_bind (message_budget context script signature.hashType) (n₂ := 0)
      (fun value => by cases value <;> trivial)

theorem verify_budget (context : Context) (script signature pub : Bytes) :
    IsTotalQueryBound (verify (bound := bound) context script signature pub) 8 := by
  unfold verify
  cases parseSignature signature with
  | none => trivial
  | some parsed =>
    cases parsePublicKey pub with
    | none => trivial
    | some key =>
      dsimp only
      split
      · exact verifyParsed_budget context script parsed key
      · trivial

end PQSBImprove.Security.OraclePrimitives
