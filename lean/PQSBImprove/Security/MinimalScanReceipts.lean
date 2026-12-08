/- The retained proof scan contains actual ordered source receipts: both
sequence-component accesses and only the first access of each canonical
double hash. Its values depend on alpha, the outside table and the actual
preread, never on a rejected canonical word. This is an ordered sublog
refinement, not equality with the complete physical scan or a new sampling
law. Full physical labels remain necessary for failure reconstruction. -/
import PQSBImprove.Security.MinimalScan

namespace PQSBImprove.Security.MinimalScanReceipts
set_option maxHeartbeats 800000
open List
open OracleComp OracleSpec Selection Sighash Sighash.CanonicalFields TypedHashChain
open ByteDoubleHash ByteOracleDomains CausalByteHistory SourceScan SourceScanTrace
open SourceScanOrder SourceComponentLocality

variable {bound : Nat} {A Result : Type}

noncomputable def candidate (enough : 520 ≤ bound) (pool : Bytecode.CommitmentPool)
    (first : Nat) (pub : Bytes) (fits : blockBound pool first pub ≤ bound)
    (alpha : Outside32 bound → Middle)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
    (context : Context) (values : Middle × Middle) (nonce : SourceByteBounds.Nonce) : QueryLog (splitSpec bound) :=
  [⟨.inl (sequenceInput enough nonce.1), alpha (sequenceInput enough nonce.1)⟩,
    ⟨.inr (alpha (sequenceInput enough nonce.1)), sequenceDigest bound enough pool first pub fits outside nonce.1⟩] ++
    List.ofFn (fun gate : Fin 9 =>
      let input := CanonicalBlocks.input bound pool first pub fits
        (label bound enough pool first pub fits outside context values nonce, gate)
      ⟨.inl input, alpha input⟩)

theorem candidate_labels (enough : 520 ≤ bound) (pool : Bytecode.CommitmentPool)
    (first : Nat) (pub : Bytes) (fits : blockBound pool first pub ≤ bound)
    (alpha : Outside32 bound → Middle)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
    (context : Context) (values : Middle × Middle) (nonce : SourceByteBounds.Nonce) :
    (candidate enough pool first pub fits alpha outside context values nonce).map Sigma.fst =
      MinimalScan.candidate enough pool first pub fits alpha outside context values nonce := by
  simp only [candidate, MinimalScan.candidate, List.map_append, List.map_cons, List.map_nil, List.map_ofFn, Function.comp_def]

theorem candidate_length (enough : 520 ≤ bound) (pool : Bytecode.CommitmentPool)
    (first : Nat) (pub : Bytes) (fits : blockBound pool first pub ≤ bound)
    (alpha : Outside32 bound → Middle)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
    (context : Context) (values : Middle × Middle) (nonce : SourceByteBounds.Nonce) :
    (candidate enough pool first pub fits alpha outside context values nonce).length = 11 := by
  simp only [candidate, List.length_append, List.length_cons, List.length_nil, List.length_ofFn]

theorem digest_relabel (enough : 520 ≤ bound) (tables : FullTables bound) (input : Outside32 bound) :
    relabel (by omega : 32 ≤ bound) (rawLog tables (FullChallengeProgram.digest enough input.val)) =
      [⟨Sum.inl input, tables.1 input.val⟩,
       ⟨Sum.inr (tables.1 input.val), tables.1 (encoded (by omega) (tables.1 input.val))⟩] := by
  simp only [SourceScanTrace.digest_log, relabel, rename, List.map_cons, List.map_nil]
  congr 1
  · exact congrArg (fun query => (⟨query, tables.1 input.val⟩ : Sigma (splitSpec bound)))
      (ByteDoubleHash.queryEquiv_outside bound (by omega) input)
  · congr 1
    exact congrArg (fun query => (⟨query, tables.1 (encoded (by omega) (tables.1 input.val))⟩ : Sigma (splitSpec bound)))
      (ByteDoubleHash.queryEquiv_encoded bound (by omega) (tables.1 input.val))

/-- Erasure retains the same values in their actual chronological order.
The ambient good run supplies alpha and the outside sequence digest. -/
theorem afterPreread_sublist (enough : 520 ≤ bound) (tables : FullTables bound)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound) (context : Context)
    (values : Middle × Middle) (nonce : SourceByteBounds.Nonce)
    (ambient : OracleComp (SharedBaseQueries.RawSpec bound) A)
    (included : rawLog tables (afterPreread enough pool first pub fits context values nonce) ⊆ rawLog tables ambient)
    (run : AllModeSelector.Run bound Result)
    (sameLog : run.result.1.2 = relabel (by omega : 32 ≤ bound) (rawLog tables ambient))
    (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
    (answers : AdaptiveBlocks.Answers Fields)
    (factored : run.flat = PrefixCounting.flat bound pool first pub fits outside answers) :
    candidate enough pool first pub fits run.alpha outside context values nonce <+
      relabel (by omega : 32 ≤ bound) (rawLog tables (afterPreread enough pool first pub fits context values nonce)) := by
  let sequence := sequenceInput enough nonce.1
  let digest := FullChallengeProgram.digest enough sequence.val
  let actual := preparedFields context values nonce
    (FullChallengeProgram.hash enough (liftFull tables) (littleEndian 4 nonce.1.toNat))
  have logs : rawLog tables (afterPreread enough pool first pub fits context values nonce) =
      rawLog tables digest ++ rawLog tables (FullChallengeProgram.canonical enough pool first pub fits actual) := by
    rw [afterPreread, rawLog_bind, FullChallengeProgram.digest_eval_hash]
    rfl
  have sequenceIncluded : rawLog tables digest ⊆ rawLog tables ambient := by
    intro entry member
    apply included
    rw [logs]
    exact List.mem_append_left _ member
  have sequenceKnown := known_mono (by omega) sequenceIncluded _ (digest_known enough tables sequence.val)
  have sequenceEq := recorded_sequence enough run (rawLog tables ambient) sameLog pool first pub fits
    outside answers factored (FullChallengeProgram.hash enough (liftFull tables))
    (rawLog_consistent enough tables ambient) nonce.1 sequenceKnown
  have fieldsEq : actual = label bound enough pool first pub fits outside context values nonce := by
    dsimp only [actual, preparedFields, label]
    rw [sequenceEq]
  have gateIncluded (gate : Fin 9) : rawLog tables (FullChallengeProgram.digest enough
      (CanonicalBlocks.input bound pool first pub fits (actual, gate)).val) ⊆ rawLog tables ambient := by
    intro entry member
    apply included
    rw [logs]
    apply List.mem_append_right
    rw [FullChallengeProgram.canonical, rawLog_family]
    apply List.mem_flatten.mpr
    refine ⟨_, List.mem_ofFn.mpr ⟨gate, rfl⟩, ?_⟩
    simpa only [FullChallengeProgram.wordDigest, rawLog_map] using member
  have firstSequence : tables.1 sequence.val = run.alpha sequence := by
    apply outer_source enough tables ambient run sameLog sequence
    apply sequenceIncluded
    rw [SourceScanTrace.digest_log]
    exact List.mem_cons_self
  have secondSequence : tables.1 (encoded (by omega : 32 ≤ bound) (tables.1 sequence.val)) =
      sequenceDigest bound enough pool first pub fits outside nonce.1 := by
    rw [← FullChallengeProgram.hash_full]
    exact sequenceEq
  have firstGate (gate : Fin 9) :
      tables.1 (CanonicalBlocks.input bound pool first pub fits (actual, gate)).val =
        run.alpha (CanonicalBlocks.input bound pool first pub fits (actual, gate)) := by
    apply outer_source enough tables ambient run sameLog
    apply gateIncluded gate
    rw [SourceScanTrace.digest_log]
    exact List.mem_cons_self
  rw [logs]
  simp only [relabel, rename, List.map_append]
  change candidate enough pool first pub fits run.alpha outside context values nonce <+
    relabel (by omega) (rawLog tables digest) ++
      relabel (by omega) (rawLog tables (FullChallengeProgram.canonical enough pool first pub fits actual))
  rw [digest_relabel, secondSequence, firstSequence]
  unfold candidate
  rw [← fieldsEq]
  apply List.Sublist.append (List.Sublist.refl _)
  simp only [FullChallengeProgram.canonical, rawLog_family, FullChallengeProgram.wordDigest, rawLog_map,
    relabel, rename, List.map_flatten, List.map_ofFn, Function.comp_def]
  have each (gate : Fin 9) :
      [⟨Sum.inl (CanonicalBlocks.input bound pool first pub fits (actual, gate)),
        run.alpha (CanonicalBlocks.input bound pool first pub fits (actual, gate))⟩] <+
      relabel (by omega : 32 ≤ bound) (rawLog tables (FullChallengeProgram.digest enough
        (CanonicalBlocks.input bound pool first pub fits (actual, gate)).val)) := by
    rw [digest_relabel, firstGate gate]
    exact List.Sublist.cons_cons _ (List.nil_sublist _)
  have flat := List.Sublist.flatMap_right (List.ofFn (id : Fin 9 → Fin 9)) (fun gate _ => each gate)
  have singles := List.flatMap_singleton' (List.ofFn (fun gate : Fin 9 =>
    (⟨Sum.inl (CanonicalBlocks.input bound pool first pub fits (actual, gate)),
      run.alpha (CanonicalBlocks.input bound pool first pub fits (actual, gate))⟩ : Sigma (splitSpec bound))))
  simp only [List.flatMap, List.map_ofFn, Function.comp_def, id_eq] at flat singles
  rw [singles] at flat
  exact flat

/-- Complete raw receipts, rather than only labels, concatenate in the
order of the candidates that were actually visited. -/
theorem scan_receipts {Reply Nonce Payload : Type} (enough : 520 ≤ bound) (tables : FullTables bound)
    (accept : Reply → Option Payload) (attempt : Nonce → OracleComp (SharedBaseQueries.RawSpec bound) Reply)
    (schedule : List Nonce) :
    relabel (by omega : 32 ≤ bound) (rawLog tables (scan accept attempt schedule)) =
      (visited accept (fun nonce => evalWithAnswerFn (QueryImpl.ofFn (liftFull tables)) (attempt nonce)) schedule).flatMap
        (fun nonce => relabel (by omega : 32 ≤ bound) (rawLog tables (attempt nonce))) := by
  induction schedule with
  | nil => rfl
  | cons nonce rest ih =>
    simp only [scan, rawLog_bind, visited, relabel, rename, List.map_append, List.flatMap_cons]
    cases accept (evalWithAnswerFn (QueryImpl.ofFn (liftFull tables)) (attempt nonce)) with
    | none => exact congrArg (_ ++ ·) ih
    | some payload => rfl

/-- Receipt consumption keeps the successful attempt and every rejected
predecessor; exhaustion keeps all attempts. No challenge values are read. -/
def consumed {count : Nat} {Payload Value : Type} (attempts : Fin count → QueryLog (splitSpec bound)) :
    SigningPostGame.Outcome count Payload Value → QueryLog (splitSpec bound)
  | none => (List.ofFn attempts).flatten
  | some (index, _, _) => ((List.ofFn attempts).take (index.val + 1)).flatten

theorem consumed_labels {count : Nat} {Payload Value : Type}
    (attempts : Fin count → QueryLog (splitSpec bound)) (release : SigningPostGame.Outcome count Payload Value) :
    (consumed attempts release).map Sigma.fst =
      SourcePostRouting.consumed (fun index => (attempts index).map Sigma.fst) release := by
  cases release with
  | none => simp only [consumed, SourcePostRouting.consumed, List.map_flatten, List.map_ofFn, Function.comp_def]
  | some result => simp only [consumed, SourcePostRouting.consumed, List.map_flatten, List.map_take, List.map_ofFn, Function.comp_def]

/-- Concatenation retains the ordered-sublist relation across the complete
actual visited path, including repeated nonce values. -/
theorem visited_sublist {Nonce Payload : Type} (enough : 520 ≤ bound) (tables : FullTables bound)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound) (context : Context) (values : Middle × Middle)
    (accept : Generator.SigningWordFibers.WordBlock → Option Payload)
    (nonces : Nonce → SourceByteBounds.Nonce) (schedule : List Nonce)
    (ambient : OracleComp (SharedBaseQueries.RawSpec bound) A)
    (included : rawLog tables (scan accept
      (fun n => afterPreread enough pool first pub fits context values (nonces n)) schedule) ⊆ rawLog tables ambient)
    (run : AllModeSelector.Run bound Result)
    (sameLog : run.result.1.2 = relabel (by omega : 32 ≤ bound) (rawLog tables ambient))
    (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
    (answers : AdaptiveBlocks.Answers Fields)
    (factored : run.flat = PrefixCounting.flat bound pool first pub fits outside answers) :
    (visited accept (fun n => evalWithAnswerFn (QueryImpl.ofFn (liftFull tables))
      (afterPreread enough pool first pub fits context values (nonces n))) schedule).flatMap
      (fun n => candidate enough pool first pub fits run.alpha outside context values (nonces n)) <+
    relabel (by omega : 32 ≤ bound) (rawLog tables (scan accept
      (fun n => afterPreread enough pool first pub fits context values (nonces n)) schedule)) := by
  rw [scan_receipts enough]
  apply List.Sublist.flatMap_right
  intro n member
  apply afterPreread_sublist enough tables pool first pub fits context values (nonces n) ambient
    (fun entry present => included (rawLog_mono tables _ _ (visited_log accept _ (liftFull tables)
      schedule n member) present)) run sameLog outside answers factored

/-- The released index or exhaustion determines the retained receipt list.
The conclusion uses only the same actual scan's visited receipts. -/
theorem indexed_sublist {Payload : Type} {count : Nat} (enough : 520 ≤ bound) (tables : FullTables bound)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound) (context : Context) (values : Middle × Middle)
    (accept : Generator.SigningWordFibers.WordBlock → Option Payload) (nonces : Fin count → SourceByteBounds.Nonce)
    (ambient : OracleComp (SharedBaseQueries.RawSpec bound) A)
    (included : rawLog tables (scan accept
      (fun n => afterPreread enough pool first pub fits context values (nonces n)) (List.ofFn id)) ⊆ rawLog tables ambient)
    (run : AllModeSelector.Run bound Result)
    (sameLog : run.result.1.2 = relabel (by omega : 32 ≤ bound) (rawLog tables ambient))
    (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
    (answers : AdaptiveBlocks.Answers Fields)
    (factored : run.flat = PrefixCounting.flat bound pool first pub fits outside answers) :
    consumed (fun n => candidate enough pool first pub fits run.alpha outside context values (nonces n))
      (evalWithAnswerFn (QueryImpl.ofFn (liftFull tables)) (scan accept
        (fun n => afterPreread enough pool first pub fits context values (nonces n)) (List.ofFn id))) <+
    relabel (by omega : 32 ≤ bound) (rawLog tables (scan accept
      (fun n => afterPreread enough pool first pub fits context values (nonces n)) (List.ofFn id))) := by
  have retained := visited_sublist enough tables pool first pub fits context values accept nonces
    (List.ofFn id) ambient included run sameLog outside answers factored
  cases outcome : evalWithAnswerFn (QueryImpl.ofFn (liftFull tables)) (scan accept
      (fun n => afterPreread enough pool first pub fits context values (nonces n)) (List.ofFn id)) with
  | none =>
    rw [visited_none accept _ _ _ outcome] at retained
    simpa only [consumed, List.flatMap, List.map_ofFn, Function.comp_id] using retained
  | some result =>
    obtain ⟨index, payload, reply⟩ := result
    rw [visited_some accept _ _ _ index payload reply outcome] at retained
    rw [show (List.ofFn (id : Fin count → Fin count)).idxOf index = index.val from
      index_ofFn id Function.injective_id index] at retained
    simpa only [consumed, List.flatMap, List.map_take, List.map_ofFn, Function.comp_id] using retained

end PQSBImprove.Security.MinimalScanReceipts
