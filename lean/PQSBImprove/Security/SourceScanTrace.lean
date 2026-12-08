/- Receipt refinement for the actual first-success scan. Only candidates
visited on the physical execution path supply digest receipts. Equality
with a canonical answer table therefore requires no hypothetical receipts
for the unvisited suffix. Full nonce, payload, challenge and exhaustion
are retained. These are deterministic same-run statements, not a random
table or independent signing law. -/
import PQSBImprove.Security.SourceScan
import PQSBImprove.Security.OracleScript

namespace PQSBImprove.Security.SourceScanTrace
open OracleComp OracleSpec Introspection.Script TypedHashChain Selection Segwit
open Sighash CanonicalFields ContextBinding Generator SigningWordFibers
open SourceScan SourceComponentLocality ByteDoubleHash CausalByteHistory ByteOracleDomains

section Visited
variable {Domain Reply Nonce Payload : Type}

/-- The candidate positions actually evaluated before the scan stops. -/
def visited (accept : Reply → Option Payload) (answer : Nonce → Reply) : List Nonce → List Nonce
  | [] => []
  | nonce :: rest => nonce :: match accept (answer nonce) with
    | none => visited accept answer rest
    | some _ => []

/-- Every visited candidate's actual log occurs in the same scan log. -/
theorem visited_log (accept : Reply → Option Payload)
    (candidate : Nonce → OracleComp (Domain →ₒ Item) Reply) (oracle : Domain → Item)
    (schedule : List Nonce) (nonce : Nonce)
    (member : nonce ∈ visited accept (fun n => evalWithAnswerFn (QueryImpl.ofFn oracle) (candidate n)) schedule) :
    tableQueryLog (candidate nonce) oracle ⊆ tableQueryLog (scan accept candidate schedule) oracle := by
  induction schedule with
  | nil => cases member
  | cons head rest ih =>
    rw [scan, tableQueryLog_bind]
    rcases List.mem_cons.mp member with same | later
    · subst nonce
      exact List.subset_append_left _ _
    · cases outcome : accept (evalWithAnswerFn (QueryImpl.ofFn oracle) (candidate head)) with
      | none =>
        simp only [outcome] at later
        intro entry present
        exact List.mem_append_right _ (ih later present)
      | some payload => simp only [outcome, List.not_mem_nil] at later

/-- Only values read along the actual visited prefix need agree. -/
theorem scan_rounds_visited {X V K P N S : Type} {components : Nat}
    (construction : Construction X V K P N S components Reply Payload)
    (predicateOracle : X → V) (key : K) (oracle : Domain → Item)
    (candidate : Nonce → OracleComp (Domain →ₒ Item) Reply) (table : Nonce → Reply)
    (schedule : List Nonce)
    (same : ∀ nonce ∈ visited (construction.search predicateOracle key)
      (fun n => evalWithAnswerFn (QueryImpl.ofFn oracle) (candidate n)) schedule,
      evalWithAnswerFn (QueryImpl.ofFn oracle) (candidate nonce) = table nonce) :
    evalWithAnswerFn (QueryImpl.ofFn oracle)
      (scan (construction.search predicateOracle key) candidate schedule) =
      construction.rounds predicateOracle key (schedule.map fun nonce => (nonce, table nonce)) := by
  induction schedule with
  | nil => rfl
  | cons nonce rest ih =>
    have head := same nonce List.mem_cons_self
    simp only [scan, evalWithAnswerFn_bind, List.map_cons, Construction.rounds, head]
    cases outcome : construction.search predicateOracle key (table nonce) with
    | some payload => rfl
    | none =>
      apply ih
      intro next member
      apply same next
      simp only [visited, head, outcome]
      exact List.mem_cons_of_mem _ member

end Visited

variable {bound : Nat} {A B : Type}

/-- The physical SHA log after retaining RIPEMD as one fixed table. -/
def rawLog (tables : FullTables bound) (client : OracleComp (SharedBaseQueries.RawSpec bound) A) :
    QueryLog (byteSpec bound) := tableQueryLog (OracleScript.compile tables.2 client) tables.1

theorem rawLog_expand (tables : FullTables bound) (client : OracleComp (SharedBaseQueries.RawSpec bound) A) :
    rawLog tables client = (tableQueryLog client (liftFull tables)).flatMap
      (fun entry => tableQueryLog (OracleScript.route tables.2 entry.1) tables.1) := by
  rw [rawLog, OracleScript.compile, tableQueryLog_simulateQ]
  simp only [OracleScript.route_eval]

theorem rawLog_mono (tables : FullTables bound)
    (left : OracleComp (SharedBaseQueries.RawSpec bound) A)
    (right : OracleComp (SharedBaseQueries.RawSpec bound) B)
    (included : tableQueryLog left (liftFull tables) ⊆ tableQueryLog right (liftFull tables)) :
    rawLog tables left ⊆ rawLog tables right := by
  rw [rawLog_expand, rawLog_expand]
  intro entry member
  obtain ⟨query, present, inside⟩ := List.mem_flatMap.mp member
  exact List.mem_flatMap.mpr ⟨query, included present, inside⟩

theorem rawLog_bind (tables : FullTables bound) (client : OracleComp (SharedBaseQueries.RawSpec bound) A)
    (next : A → OracleComp (SharedBaseQueries.RawSpec bound) B) :
    rawLog tables (client >>= next) = rawLog tables client ++
      rawLog tables (next (evalWithAnswerFn (QueryImpl.ofFn (liftFull tables)) client)) := by
  simp only [rawLog, OracleScript.compile, simulateQ_bind, tableQueryLog_bind]
  rw [show evalWithAnswerFn (QueryImpl.ofFn tables.1) (simulateQ (OracleScript.route tables.2) client) =
    evalWithAnswerFn (QueryImpl.ofFn (liftFull tables)) client from OracleScript.compile_eval tables.1 tables.2 client]

theorem rawLog_map (tables : FullTables bound) (client : OracleComp (SharedBaseQueries.RawSpec bound) A)
    (f : A → B) : rawLog tables (f <$> client) = rawLog tables client := by
  simp only [rawLog, OracleScript.compile, simulateQ_map, tableQueryLog, runLog_map]

theorem rawLog_family (tables : FullTables bound) {n : Nat}
    (family : Fin n → OracleComp (SharedBaseQueries.RawSpec bound) A) :
    rawLog tables (Fin.mOfFn n family) = (List.ofFn fun i => rawLog tables (family i)).flatten := by
  simp only [rawLog, OracleScript.compile, simulateQ_fin_mOfFn, tableQueryLog, runLog_fin_mOfFn]

/-- The two literal SHA accesses remain present even when their addresses coincide. -/
theorem digest_log (enough : 520 ≤ bound) (tables : FullTables bound) (input : Input bound) :
    rawLog tables (FullChallengeProgram.digest enough input) =
      [⟨input, tables.1 input⟩, ⟨encoded (by omega : 32 ≤ bound) (tables.1 input),
        tables.1 (encoded (by omega : 32 ≤ bound) (tables.1 input))⟩] := by
  rw [FullChallengeProgram.digest, rawLog_map, rawLog_expand, SharedBaseQueries.handler_log]
  simp only [SharedBaseQueries.queryLog, liftFull,
    List.flatMap_cons, List.flatMap_nil, OracleScript.route, tableQueryLog, runLog_map,
    runLog_query, List.cons_append, List.nil_append]
  rw [SharedBaseQueries.secondInput_sha]
  rfl

/-- Every actual digest contributes a completed receipt without adding a verifier query. -/
theorem digest_known (enough : 520 ≤ bound) (tables : FullTables bound) (input : Input bound) :
    ObservedContexts.Known (ObservedCompletion.history (by omega : 32 ≤ bound)
      (rawLog tables (FullChallengeProgram.digest enough input))) (bytes input) := by
  refine ⟨tables.1 (encoded (by omega : 32 ≤ bound) (tables.1 input)),
    (ObservedCompletion.history_member_iff _ _ _ _).mpr
    ⟨input, tables.1 input, rfl, ?_, ?_⟩⟩ <;> rw [digest_log] <;> simp

/-- Consistency follows from the same physical SHA execution. -/
theorem rawLog_consistent (enough : 520 ≤ bound) (tables : FullTables bound)
    (client : OracleComp (SharedBaseQueries.RawSpec bound) A) :
    ObservedContexts.Consistent (FullChallengeProgram.hash enough (liftFull tables))
      (ObservedCompletion.history (by omega : 32 ≤ bound) (rawLog tables client)) := by
  rintro ⟨input, value⟩ member
  obtain ⟨outer, middle, sameInput, first, second⟩ :=
    (ObservedCompletion.history_member_iff _ _ _ _).mp member
  have firstReply := ObservedCompletion.raw_receipts (OracleScript.compile tables.2 client) tables.1 _ first
  have secondReply := ObservedCompletion.raw_receipts (OracleScript.compile tables.2 client) tables.1 _ second
  rw [← sameInput, FullChallengeProgram.hash_full, firstReply]
  exact secondReply

theorem rawLog_pure (tables : FullTables bound) (result : A) :
    rawLog tables (pure result) = [] := rfl

/-- Coverage is monotone under actual raw-receipt inclusion. -/
theorem known_mono (enough : 32 ≤ bound) {before after : QueryLog (byteSpec bound)}
    (included : before ⊆ after) (input : Bytes) (known : ObservedContexts.Known
      (ObservedCompletion.history enough before) input) :
    ObservedContexts.Known (ObservedCompletion.history enough after) input := by
  obtain ⟨value, present⟩ := known
  exact ⟨value, ObservedCompletion.history_mono enough included present⟩

/-- The actual three-component program supplies all ALL-mode receipts. -/
theorem fields_covers (enough : 520 ≤ bound) (tables : FullTables bound)
    (context : Context) (components : FullChallengeProgram.ComponentFits bound context) :
    ObservedContexts.CoversAll (ObservedCompletion.history (by omega : 32 ≤ bound)
      (rawLog tables (FullChallengeProgram.fields enough context components))) context := by
  have logs : rawLog tables (FullChallengeProgram.fields enough context components) =
      rawLog tables (FullChallengeProgram.digest enough (ofBytes (prevoutBytes context.tx) components.prevouts)) ++
      (rawLog tables (FullChallengeProgram.digest enough (ofBytes (sequenceBytes context.tx) components.sequences)) ++
       rawLog tables (FullChallengeProgram.digest enough (ofBytes (outputBytes context.tx) components.outputs))) := by
    simp only [FullChallengeProgram.fields, rawLog_bind, rawLog_pure, List.append_nil]
    rfl
  intro input member
  simp only [ComponentDependencies.allInputs, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · apply known_mono (by omega) (after := rawLog tables (FullChallengeProgram.fields enough context components))
      (input := prevoutBytes context.tx) (known := digest_known enough tables (ofBytes _ components.prevouts))
    rw [logs]
    exact List.subset_append_left _ _
  · apply known_mono (by omega) (after := rawLog tables (FullChallengeProgram.fields enough context components))
      (input := sequenceBytes context.tx) (known := digest_known enough tables (ofBytes _ components.sequences))
    rw [logs]
    intro entry present
    exact List.mem_append_right _ (List.mem_append_left _ present)
  · apply known_mono (by omega) (after := rawLog tables (FullChallengeProgram.fields enough context components))
      (input := outputBytes context.tx) (known := digest_known enough tables (ofBytes _ components.outputs))
    rw [logs]
    intro entry present
    exact List.mem_append_right _ (List.mem_append_right _ present)

/-- Each of the nine completed hashes is taken from the actual ordered family. -/
theorem canonical_known (enough : 520 ≤ bound) (tables : FullTables bound)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound) (fields : Fields) (gate : Fin 9) :
    ObservedContexts.Known (ObservedCompletion.history (by omega : 32 ≤ bound)
      (rawLog tables (FullChallengeProgram.canonical enough pool first pub fits fields)))
      (block pool first pub fields gate) := by
  apply known_mono (by omega)
    (known := digest_known enough tables (CanonicalBlocks.input bound pool first pub fits (fields, gate)).val)
  intro entry member
  rw [FullChallengeProgram.canonical, rawLog_family]
  apply List.mem_flatten.mpr
  refine ⟨_, List.mem_ofFn.mpr ⟨gate, rfl⟩, ?_⟩
  simpa only [FullChallengeProgram.wordDigest, rawLog_map] using member

/-- Candidate receipts include both their components and every actual
canonical digest. No unexecuted candidate is included. -/
theorem transaction_receipts (enough : 520 ≤ bound) (tables : FullTables bound)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound) (context : Context)
    (components : FullChallengeProgram.ComponentFits bound context) :
    let history := ObservedCompletion.history (by omega : 32 ≤ bound)
      (rawLog tables (FullChallengeProgram.transaction enough pool first pub fits context components))
    ObservedContexts.CoversAll history context ∧
      ∀ gate : Fin 9, ObservedContexts.Known history
        (canonicalGatePreimages (FullChallengeProgram.hash enough (liftFull tables)) context pool first pub gate) := by
  dsimp only
  have logs : rawLog tables (FullChallengeProgram.transaction enough pool first pub fits context components) =
      rawLog tables (FullChallengeProgram.fields enough context components) ++
      rawLog tables (FullChallengeProgram.canonical enough pool first pub fits
        (ofContext (FullChallengeProgram.hash enough (liftFull tables)) context)) := by
    rw [FullChallengeProgram.transaction, rawLog_bind, FullChallengeProgram.fields_eval]
  constructor
  · intro input member
    apply known_mono (by omega) (known := fields_covers enough tables context components input member)
    rw [logs]
    exact List.subset_append_left _ _
  · intro gate
    apply known_mono (by omega) (known := canonical_known enough tables pool first pub fits
      (ofContext (FullChallengeProgram.hash enough (liftFull tables)) context) gate)
    rw [logs]
    exact List.subset_append_right _ _

/-- Every visited candidate has its complete component and gate receipts
in the same physical scan. The unvisited suffix is unconstrained. -/
theorem visited_receipts {Payload : Type} (enough : 520 ≤ bound) (tables : FullTables bound)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound) (context : Context)
    (components : FullChallengeProgram.ComponentFits bound context) (accept : WordBlock → Option Payload)
    (schedule : List SourceByteBounds.Nonce) (nonce : SourceByteBounds.Nonce)
    (member : nonce ∈ visited accept (fun n => evalWithAnswerFn (QueryImpl.ofFn (liftFull tables))
      (candidate enough pool first pub fits context components n)) schedule) :
    let history := ObservedCompletion.history (by omega : 32 ≤ bound)
      (rawLog tables (scan accept (candidate enough pool first pub fits context components) schedule))
    ObservedContexts.CoversAll history (context.withNonce nonce.1 nonce.2) ∧
      ∀ gate : Fin 9, ObservedContexts.Known history
        (canonicalGatePreimages (FullChallengeProgram.hash enough (liftFull tables))
          (context.withNonce nonce.1 nonce.2) pool first pub gate) := by
  dsimp only
  have included := rawLog_mono tables _ _ (visited_log accept
    (candidate enough pool first pub fits context components) (liftFull tables) schedule nonce member)
  have receipts := transaction_receipts enough tables pool first pub fits
    (context.withNonce nonce.1 nonce.2) (SourceByteBounds.componentFits_withNonce context components nonce)
  exact ⟨fun input member => known_mono (by omega) included input (receipts.1 input member),
    fun gate => known_mono (by omega) included _ (receipts.2 gate)⟩

/-- A physical scan embedded in an actual good shared-SHA execution has
exactly the table-based rounds result at its preread/outside labels. Both
history consistency and all visited candidate receipts are derived from
the execution; no coverage premise is imposed on unused schedule cells. -/
theorem scan_table {Payload Result : Type} (enough : 520 ≤ bound) (tables : FullTables bound)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound) (context : Context)
    (components : FullChallengeProgram.ComponentFits bound context)
    (input : Sighash.Input) (single : context.tx.inputs = [input])
    {K P N S : Type} {count : Nat}
    (construction : Construction (FullInput bound) Item K P N S count WordBlock Payload)
    (key : K) (schedule : List SourceByteBounds.Nonce)
    (ambient : OracleComp (SharedBaseQueries.RawSpec bound) A)
    (included : rawLog tables (scan (construction.search (liftFull tables) key)
      (candidate enough pool first pub fits context components) schedule) ⊆ rawLog tables ambient)
    (run : AllModeSelector.Run bound Result)
    (sameLog : run.result.1.2 = relabel (by omega : 32 ≤ bound) (rawLog tables ambient))
    (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
    (answers : AdaptiveBlocks.Answers Fields)
    (factored : run.flat = PrefixCounting.flat bound pool first pub fits outside answers) :
    evalWithAnswerFn (QueryImpl.ofFn (liftFull tables))
      (scan (construction.search (liftFull tables) key)
        (candidate enough pool first pub fits context components) schedule) =
      construction.rounds (liftFull tables) key (schedule.map fun nonce => (nonce,
        answers (SourceComponentLocality.label bound enough pool first pub fits outside context
          (evalWithAnswerFn (QueryImpl.ofFn (liftFull tables)) (preread enough context components)) nonce))) := by
  apply scan_rounds_visited
  intro nonce member
  have receipts := visited_receipts enough tables pool first pub fits context components
    (construction.search (liftFull tables) key) schedule nonce member
  exact recorded_candidate enough pool first pub fits context components run (rawLog tables ambient) sameLog
    outside answers factored input single (liftFull tables) (rawLog_consistent enough tables ambient) nonce
    (fun input present => known_mono (by omega) included input (receipts.1 input present))
    (fun gate => known_mono (by omega) included _ (receipts.2 gate))

/-- Moving a common prefix out of a loop preserves receipt inclusion,
although it changes order and multiplicity. The induction follows the
actual first-success path and preserves the same candidate replies. -/
theorem scan_log_subset {Reply Nonce Payload : Type} (tables : FullTables bound)
    (accept : Reply → Option Payload)
    (left right : Nonce → OracleComp (SharedBaseQueries.RawSpec bound) Reply)
    (initial : QueryLog (byteSpec bound))
    (same : ∀ nonce, evalWithAnswerFn (QueryImpl.ofFn (liftFull tables)) (left nonce) =
      evalWithAnswerFn (QueryImpl.ofFn (liftFull tables)) (right nonce))
    (each : ∀ nonce, rawLog tables (left nonce) ⊆ initial ++ rawLog tables (right nonce))
    (schedule : List Nonce) :
    rawLog tables (scan accept left schedule) ⊆ initial ++ rawLog tables (scan accept right schedule) := by
  induction schedule with
  | nil => simp only [scan, rawLog_pure, List.append_nil, List.nil_subset]
  | cons nonce rest ih =>
    simp only [scan, rawLog_bind, same nonce]
    cases outcome : accept (evalWithAnswerFn (QueryImpl.ofFn (liftFull tables)) (right nonce)) with
    | some payload =>
      simp only [rawLog_pure, List.append_nil]
      exact each nonce
    | none =>
      intro entry member
      rcases List.mem_append.mp member with head | tail
      · rcases List.mem_append.mp (each nonce head) with prefixMember | candidateMember
        · exact List.mem_append_left _ prefixMember
        · exact List.mem_append_right _ (List.mem_append_left _ candidateMember)
      · rcases List.mem_append.mp (ih tail) with prefixMember | laterMember
        · exact List.mem_append_left _ prefixMember
        · exact List.mem_append_right _ (List.mem_append_right _ laterMember)

-- Keep concrete program logs opaque while comparing their named decompositions.
attribute [local irreducible] rawLog FullChallengeProgram.canonical

/-- Every receipt of an unoptimized candidate is already supplied by the
one-time physical preread or that candidate's sequence/canonical program. -/
theorem candidate_prepared_subset (enough : 520 ≤ bound) (tables : FullTables bound)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound) (context : Context)
    (components : FullChallengeProgram.ComponentFits bound context)
    (input : Sighash.Input) (single : context.tx.inputs = [input]) (nonce : SourceByteBounds.Nonce) :
    rawLog tables (candidate enough pool first pub fits context components nonce) ⊆
      rawLog tables (preread enough context components) ++
      rawLog tables (afterPreread enough pool first pub fits context
        (evalWithAnswerFn (QueryImpl.ofFn (liftFull tables)) (preread enough context components)) nonce) := by
  have prepared : rawLog tables (afterPreread enough pool first pub fits context
      (evalWithAnswerFn (QueryImpl.ofFn (liftFull tables)) (preread enough context components)) nonce) =
      rawLog tables (FullChallengeProgram.digest enough
        (ofBytes (littleEndian 4 nonce.1.toNat) (by simp only [littleEndian_length]; omega))) ++
      rawLog tables (FullChallengeProgram.canonical enough pool first pub fits
        (ofContext (FullChallengeProgram.hash enough (liftFull tables)) (context.withNonce nonce.1 nonce.2))) := by
    rw [afterPreread, rawLog_bind, FullChallengeProgram.digest_eval_hash, preread_eval]
    change _ ++ rawLog tables (FullChallengeProgram.canonical enough pool first pub fits
      (preparedFields context _ nonce
        (FullChallengeProgram.hash enough (liftFull tables) (littleEndian 4 nonce.1.toNat)))) = _
    rw [preparedFields_actual context input single]
  rw [prepared]
  rw [candidate, FullChallengeProgram.transaction, rawLog_bind, FullChallengeProgram.fields_eval]
  simp only [FullChallengeProgram.fields, preread, rawLog_bind, rawLog_pure, List.append_nil]
  change (rawLog tables (FullChallengeProgram.digest enough (ofBytes
      (prevoutBytes (context.withNonce nonce.1 nonce.2).tx) _)) ++
    (rawLog tables (FullChallengeProgram.digest enough (ofBytes
      (sequenceBytes (context.withNonce nonce.1 nonce.2).tx) _)) ++
      rawLog tables (FullChallengeProgram.digest enough (ofBytes
        (outputBytes (context.withNonce nonce.1 nonce.2).tx) _)))) ++ _ ⊆ _
  simp only [nonce_prevouts_eq context input single nonce, nonce_sequences context input single nonce, nonce_outputs]
  intro entry member
  simp only [List.mem_append] at member ⊢
  tauto

/-- The optimized program's log contains every receipt needed by the
unoptimized scan, despite different multiplicities and ordering. -/
theorem prepared_receipts (enough : 520 ≤ bound) (tables : FullTables bound)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound) (context : Context)
    (components : FullChallengeProgram.ComponentFits bound context)
    (input : Sighash.Input) (single : context.tx.inputs = [input])
    {Payload : Type} (accept : WordBlock → Option Payload) (schedule : List SourceByteBounds.Nonce) :
    rawLog tables (scan accept (candidate enough pool first pub fits context components) schedule) ⊆
      rawLog tables (scanPrepared enough pool first pub fits context components accept schedule) := by
  rw [scanPrepared, rawLog_bind]
  exact scan_log_subset tables accept _ _ _
    (fun nonce => (afterPreread_eval enough pool first pub fits context components input single (liftFull tables) nonce).symm)
    (candidate_prepared_subset enough tables pool first pub fits context components input single) schedule

/-- The actual optimized scan can itself be the source of all required
receipts. Its full return equals the literal table rounds in the same
ambient run, including exhaustion. -/
theorem prepared_table {Payload Result : Type} (enough : 520 ≤ bound) (tables : FullTables bound)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound) (context : Context)
    (components : FullChallengeProgram.ComponentFits bound context)
    (input : Sighash.Input) (single : context.tx.inputs = [input])
    {K P N S : Type} {count : Nat}
    (construction : Construction (FullInput bound) Item K P N S count WordBlock Payload)
    (key : K) (schedule : List SourceByteBounds.Nonce)
    (ambient : OracleComp (SharedBaseQueries.RawSpec bound) A)
    (included : rawLog tables (scanPrepared enough pool first pub fits context components
      (construction.search (liftFull tables) key) schedule) ⊆ rawLog tables ambient)
    (run : AllModeSelector.Run bound Result)
    (sameLog : run.result.1.2 = relabel (by omega : 32 ≤ bound) (rawLog tables ambient))
    (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
    (answers : AdaptiveBlocks.Answers Fields)
    (factored : run.flat = PrefixCounting.flat bound pool first pub fits outside answers) :
    evalWithAnswerFn (QueryImpl.ofFn (liftFull tables))
      (scanPrepared enough pool first pub fits context components (construction.search (liftFull tables) key) schedule) =
      construction.rounds (liftFull tables) key (schedule.map fun nonce => (nonce,
        answers (SourceComponentLocality.label bound enough pool first pub fits outside context
          (evalWithAnswerFn (QueryImpl.ofFn (liftFull tables)) (preread enough context components)) nonce))) := by
  rw [scanPrepared_eval enough pool first pub fits context components _ input single]
  apply scan_table enough tables pool first pub fits context components input single construction key schedule
    ambient (fun _ member => included (prepared_receipts enough tables pool first pub fits context components
      input single _ schedule member)) run sameLog outside answers factored

end PQSBImprove.Security.SourceScanTrace
