/- Physical-oracle first-success scanning for the one-input production path.
Each candidate contains the full nine-word challenge. A shared-oracle scan
of actual transaction programs has exactly the literal rounds result. The
nonce-invariant prevout/output reads may be performed once, giving a
return-equivalent four-call prefix and twenty-call candidate program.

The two physical programs have different internal raw logs because repeated
component reads are omitted. No equality of those logs, random-table law,
or independence from a physical SHA oracle is inferred here. The acceptance
callback is pure; honest-root locality separately justifies fixing that
callback after the generated setup. -/
import PQSBImprove.Security.SourceComponentLocality

namespace PQSBImprove.Security.SourceScan
open OracleComp OracleSpec Introspection.Script TypedHashChain Selection Segwit
open Sighash CanonicalFields ContextBinding Generator SigningWordFibers
open SourceComponentLocality ByteDoubleHash CausalByteHistory

section Scan
variable {Domain Reply Nonce Payload : Type}

def scan (accept : Reply → Option Payload)
    (candidate : Nonce → OracleComp (Domain →ₒ Item) Reply) :
    List Nonce → OracleComp (Domain →ₒ Item) (Option (Nonce × Payload × Reply))
  | [] => pure none
  | nonce :: rest => do
    let reply ← candidate nonce
    match accept reply with
    | none => scan accept candidate rest
    | some payload => pure (some (nonce, payload, reply))

/-- Candidate evaluation can be refined pointwise without changing the
first successful nonce, payload, full challenge, or exhaustion result. -/
theorem scan_eval_congr (accept : Reply → Option Payload)
    (left right : Nonce → OracleComp (Domain →ₒ Item) Reply) (oracle : Domain → Item)
    (same : ∀ nonce, evalWithAnswerFn (QueryImpl.ofFn oracle) (left nonce) =
      evalWithAnswerFn (QueryImpl.ofFn oracle) (right nonce)) (schedule : List Nonce) :
    evalWithAnswerFn (QueryImpl.ofFn oracle) (scan accept left schedule) =
      evalWithAnswerFn (QueryImpl.ofFn oracle) (scan accept right schedule) := by
  induction schedule with
  | nil => rfl
  | cons nonce rest ih =>
    simp only [scan, evalWithAnswerFn_bind, same nonce]
    cases accept (evalWithAnswerFn (QueryImpl.ofFn oracle) (right nonce)) with
    | none => exact ih
    | some payload => rfl

theorem scan_bound (accept : Reply → Option Payload)
    (candidate : Nonce → OracleComp (Domain →ₒ Item) Reply) (cost : Nat)
    (bounded : ∀ nonce, IsTotalQueryBound (candidate nonce) cost) (schedule : List Nonce) :
    IsTotalQueryBound (scan accept candidate schedule) (cost * schedule.length) := by
  induction schedule with
  | nil => simp [scan, IsTotalQueryBound]
  | cons nonce rest ih =>
    rw [List.length_cons, Nat.mul_succ, Nat.add_comm]
    apply isTotalQueryBound_bind (bounded nonce)
    intro reply
    cases accept reply with
    | none => exact ih
    | some payload => simp [IsTotalQueryBound]

/-- The hash oracle used to obtain challenge words and the honest predicate
oracle are kept distinct in this generic identity. Their actual shared
instantiation is a specialization, not an independence assumption. -/
theorem scan_rounds {X V K P N S : Type} {components : Nat}
    (construction : Construction X V K P N S components Reply Payload)
    (predicateOracle : X → V) (key : K) (oracle : Domain → Item)
    (candidate : Nonce → OracleComp (Domain →ₒ Item) Reply) (schedule : List Nonce) :
    evalWithAnswerFn (QueryImpl.ofFn oracle) (scan (construction.search predicateOracle key) candidate schedule) =
      construction.rounds predicateOracle key
        (schedule.map fun nonce => (nonce, evalWithAnswerFn (QueryImpl.ofFn oracle) (candidate nonce))) := by
  induction schedule with
  | nil => rfl
  | cons nonce rest ih =>
    simp only [scan, evalWithAnswerFn_bind, List.map_cons, Construction.rounds]
    cases construction.search predicateOracle key (evalWithAnswerFn (QueryImpl.ofFn oracle) (candidate nonce)) with
    | none => exact ih
    | some payload => rfl

end Scan

variable {bound : Nat} (enough : 520 ≤ bound) (pool : Bytecode.CommitmentPool)
    (first : Nat) (pub : Bytes) (fits : blockBound pool first pub ≤ bound)
    (context : Context) (components : FullChallengeProgram.ComponentFits bound context)

def candidate (nonce : SourceByteBounds.Nonce) : OracleComp (SharedBaseQueries.RawSpec bound) WordBlock :=
  FullChallengeProgram.transaction enough pool first pub fits (context.withNonce nonce.1 nonce.2)
    (SourceByteBounds.componentFits_withNonce context components nonce)

theorem candidate_bound (nonce : SourceByteBounds.Nonce) :
    IsTotalQueryBound (candidate enough pool first pub fits context components nonce) 24 :=
  FullChallengeProgram.transaction_bound enough pool first pub fits _ _

/-- The original per-transaction challenge program recomputes all three
components using the same physical byte oracle. -/
theorem actual_rounds {K P N S Payload : Type} {count : Nat}
    (construction : Construction (ByteOracleDomains.FullInput bound) Item K P N S count WordBlock Payload)
    (oracle : ByteOracleDomains.FullInput bound → Item) (key : K) (schedule : List SourceByteBounds.Nonce) :
    evalWithAnswerFn (QueryImpl.ofFn oracle)
      (scan (construction.search oracle key) (candidate enough pool first pub fits context components) schedule) =
      construction.rounds oracle key
        (schedule.map fun nonce => (nonce, fun gate => DoubleHashCandidates.word
          (FullChallengeProgram.hash enough oracle (canonicalGatePreimages (FullChallengeProgram.hash enough oracle)
            (context.withNonce nonce.1 nonce.2) pool first pub gate)))) := by
  rw [scan_rounds]
  simp only [candidate, FullChallengeProgram.transaction_eval]

/-- Explicit fields after retaining the actual nonce-invariant preread. -/
def preparedFields (values : Middle × Middle) (nonce : SourceByteBounds.Nonce) (sequences : Middle) : Fields :=
  ⟨context.tx.version, values.1, sequences, context.input.previous, context.amount, nonce.1, values.2, nonce.2⟩

def afterPreread (values : Middle × Middle) (nonce : SourceByteBounds.Nonce) :
    OracleComp (SharedBaseQueries.RawSpec bound) WordBlock := do
  let sequences ← FullChallengeProgram.digest enough
    (ofBytes (littleEndian 4 nonce.1.toNat) (by simp only [littleEndian_length]; omega))
  FullChallengeProgram.canonical enough pool first pub fits (preparedFields context values nonce sequences)

theorem afterPreread_bound (values : Middle × Middle) (nonce : SourceByteBounds.Nonce) :
    IsTotalQueryBound (afterPreread enough pool first pub fits context values nonce) 20 :=
  isTotalQueryBound_bind (FullChallengeProgram.digest_bound enough _)
    (fun _ => FullChallengeProgram.canonical_bound enough pool first pub fits _)

/-- Single-input serialization identifies every original BIP143 field.
The possibly 32-byte outputs component remains the actual preread result. -/
theorem preparedFields_actual (input : Sighash.Input) (single : context.tx.inputs = [input])
    (hash : Hash256) (nonce : SourceByteBounds.Nonce) :
    preparedFields context (hash (prevoutBytes context.tx), hash (outputBytes context.tx)) nonce
      (hash (littleEndian 4 nonce.1.toNat)) = ofContext hash (context.withNonce nonce.1 nonce.2) := by
  change _ = Fields.mk context.tx.version (hash (prevoutBytes (context.withNonce nonce.1 nonce.2).tx))
    (hash (sequenceBytes (context.withNonce nonce.1 nonce.2).tx))
    (context.withNonce nonce.1 nonce.2).input.previous context.amount
    (context.withNonce nonce.1 nonce.2).input.sequence
    (hash (outputBytes (context.withNonce nonce.1 nonce.2).tx)) nonce.2
  rw [nonce_prevouts_eq context input single nonce, nonce_sequences context input single nonce,
    nonce_outputs, Context.withNonce_outpoint, Context.withNonce_sequence]
  rfl

theorem afterPreread_eval (input : Sighash.Input) (single : context.tx.inputs = [input])
    (oracle : ByteOracleDomains.FullInput bound → Item) (nonce : SourceByteBounds.Nonce) :
    evalWithAnswerFn (QueryImpl.ofFn oracle)
      (afterPreread enough pool first pub fits context
        (evalWithAnswerFn (QueryImpl.ofFn oracle) (preread enough context components)) nonce) =
      evalWithAnswerFn (QueryImpl.ofFn oracle) (candidate enough pool first pub fits context components nonce) := by
  rw [preread_eval]
  simp only [afterPreread, evalWithAnswerFn_bind, FullChallengeProgram.digest_eval_hash]
  change evalWithAnswerFn (QueryImpl.ofFn oracle) (FullChallengeProgram.canonical enough pool first pub fits
    (preparedFields context
      (FullChallengeProgram.hash enough oracle (prevoutBytes context.tx),
        FullChallengeProgram.hash enough oracle (outputBytes context.tx)) nonce
      (FullChallengeProgram.hash enough oracle (littleEndian 4 nonce.1.toNat)))) = _
  rw [preparedFields_actual context input single]
  simp only [FullChallengeProgram.canonical_eval, candidate, FullChallengeProgram.transaction_eval]
  rfl

def scanPrepared {Payload : Type} (accept : WordBlock → Option Payload)
    (schedule : List SourceByteBounds.Nonce) :
    OracleComp (SharedBaseQueries.RawSpec bound) (Option (SourceByteBounds.Nonce × Payload × WordBlock)) := do
  let values ← preread enough context components
  scan accept (afterPreread enough pool first pub fits context values) schedule

/-- The optimized physical scan retains the complete original result.
Internal raw logs differ: the four-call preread is performed even for an
empty schedule, and repeated components are no longer read at each attempt.
This theorem states return equality, not log equality. -/
theorem scanPrepared_eval {Payload : Type} (accept : WordBlock → Option Payload)
    (input : Sighash.Input) (single : context.tx.inputs = [input])
    (oracle : ByteOracleDomains.FullInput bound → Item) (schedule : List SourceByteBounds.Nonce) :
    evalWithAnswerFn (QueryImpl.ofFn oracle) (scanPrepared enough pool first pub fits context components accept schedule) =
      evalWithAnswerFn (QueryImpl.ofFn oracle)
        (scan accept (candidate enough pool first pub fits context components) schedule) := by
  rw [scanPrepared, evalWithAnswerFn_bind]
  exact scan_eval_congr accept _ _ oracle (afterPreread_eval enough pool first pub fits context components input single oracle) schedule

theorem scanPrepared_bound {Payload : Type} (accept : WordBlock → Option Payload)
    (schedule : List SourceByteBounds.Nonce) :
    IsTotalQueryBound (scanPrepared enough pool first pub fits context components accept schedule)
      (4 + 20 * schedule.length) :=
  isTotalQueryBound_bind (preread_bound enough context components)
    (fun values => scan_bound accept (afterPreread enough pool first pub fits context values) 20
      (afterPreread_bound enough pool first pub fits context values) schedule)

theorem scanPrepared_rounds {K P N S Payload : Type} {count : Nat}
    (construction : Construction (ByteOracleDomains.FullInput bound) Item K P N S count WordBlock Payload)
    (input : Sighash.Input) (single : context.tx.inputs = [input])
    (oracle : ByteOracleDomains.FullInput bound → Item) (key : K) (schedule : List SourceByteBounds.Nonce) :
    evalWithAnswerFn (QueryImpl.ofFn oracle)
      (scanPrepared enough pool first pub fits context components (construction.search oracle key) schedule) =
      construction.rounds oracle key
        (schedule.map fun nonce => (nonce, fun gate => DoubleHashCandidates.word
          (FullChallengeProgram.hash enough oracle (canonicalGatePreimages (FullChallengeProgram.hash enough oracle)
            (context.withNonce nonce.1 nonce.2) pool first pub gate)))) :=
  (scanPrepared_eval enough pool first pub fits context components (construction.search oracle key)
    input single oracle schedule).trans (actual_rounds enough pool first pub fits context components construction oracle key schedule)

/-- All nine actual completed digests are values of the canonical table at
the outside/preread label already derived from actual component receipts.
This asserts equality only at these queried cells, not at unqueried SHA inputs. -/
theorem recorded_words {Result : Type}
    (run : AllModeSelector.Run bound Result) (raw : QueryLog (byteSpec bound))
    (sameLog : run.result.1.2 = relabel (by omega : 32 ≤ bound) raw)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
    (answers : AdaptiveBlocks.Answers Fields)
    (factored : run.flat = PrefixCounting.flat bound pool first pub fits outside answers)
    (input : Sighash.Input) (single : context.tx.inputs = [input])
    (oracle : ByteOracleDomains.FullInput bound → Item)
    (consistent : ObservedContexts.Consistent (FullChallengeProgram.hash enough oracle)
      (ObservedCompletion.history (by omega : 32 ≤ bound) raw)) (nonce : SourceByteBounds.Nonce)
    (covered : ObservedContexts.CoversAll (ObservedCompletion.history (by omega : 32 ≤ bound) raw)
      (context.withNonce nonce.1 nonce.2))
    (gates : ∀ gate : Fin 9, ObservedContexts.Known (ObservedCompletion.history (by omega : 32 ≤ bound) raw)
      (canonicalGatePreimages (FullChallengeProgram.hash enough oracle) (context.withNonce nonce.1 nonce.2) pool first pub gate)) :
    (fun gate => DoubleHashCandidates.word (FullChallengeProgram.hash enough oracle
      (canonicalGatePreimages (FullChallengeProgram.hash enough oracle) (context.withNonce nonce.1 nonce.2) pool first pub gate))) =
      answers (SourceComponentLocality.label bound enough pool first pub fits outside context
        (evalWithAnswerFn (QueryImpl.ofFn oracle) (preread enough context components)) nonce) := by
  have fieldsEq := recorded_fields_preread enough run raw sameLog pool first pub fits outside answers factored
    context input single components oracle consistent nonce covered
  rw [← fieldsEq]
  funext gate
  let actual := CanonicalBlocks.input bound pool first pub fits
    (ofContext (FullChallengeProgram.hash enough oracle) (context.withNonce nonce.1 nonce.2), gate)
  obtain ⟨value, known⟩ := gates gate
  have exactValue := consistent _ known
  change FullChallengeProgram.hash enough oracle (bytes actual.val) = value at exactValue
  change DoubleHashCandidates.word (FullChallengeProgram.hash enough oracle (bytes actual.val)) = _
  rw [exactValue, ← run.outer_value (by omega) raw sameLog actual value known, factored]
  change DoubleHashCandidates.word (PrefixCounting.flat bound pool first pub fits outside answers
    (CanonicalBlocks.input bound pool first pub fits
      (ofContext (FullChallengeProgram.hash enough oracle) (context.withNonce nonce.1 nonce.2), gate))) = _
  rw [PrefixCounting.flat_at]
  exact CanonicalBlocks.responseEquiv.apply_symm_apply _

/-- The concrete physical candidate program has the same exact table
coordinate used by the enriched signing-prephase wrapper. -/
theorem recorded_candidate {Result : Type}
    (run : AllModeSelector.Run bound Result) (raw : QueryLog (byteSpec bound))
    (sameLog : run.result.1.2 = relabel (by omega : 32 ≤ bound) raw)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
    (answers : AdaptiveBlocks.Answers Fields)
    (factored : run.flat = PrefixCounting.flat bound pool first pub fits outside answers)
    (input : Sighash.Input) (single : context.tx.inputs = [input])
    (oracle : ByteOracleDomains.FullInput bound → Item)
    (consistent : ObservedContexts.Consistent (FullChallengeProgram.hash enough oracle)
      (ObservedCompletion.history (by omega : 32 ≤ bound) raw)) (nonce : SourceByteBounds.Nonce)
    (covered : ObservedContexts.CoversAll (ObservedCompletion.history (by omega : 32 ≤ bound) raw)
      (context.withNonce nonce.1 nonce.2))
    (gates : ∀ gate : Fin 9, ObservedContexts.Known (ObservedCompletion.history (by omega : 32 ≤ bound) raw)
      (canonicalGatePreimages (FullChallengeProgram.hash enough oracle) (context.withNonce nonce.1 nonce.2) pool first pub gate)) :
    evalWithAnswerFn (QueryImpl.ofFn oracle) (candidate enough pool first pub fits context components nonce) =
      answers (SourceComponentLocality.label bound enough pool first pub fits outside context
        (evalWithAnswerFn (QueryImpl.ofFn oracle) (preread enough context components)) nonce) := by
  rw [candidate, FullChallengeProgram.transaction_eval]
  exact recorded_words enough pool first pub fits context components run raw sameLog outside answers factored
    input single oracle consistent nonce covered gates

end PQSBImprove.Security.SourceScan
