/- The actual nonce-invariant preread and retained sequence receipts cover
all three BIP143 ALL components of a visited source context. The prephase is
replayed structurally under its actual receipt interpretation; no equality
between hidden oracle evaluations is assumed. Context equality is a later
same-history collision argument, not equality of scriptSig or ledger state. -/
import PQSBImprove.Security.SourceVisibleCollision
import PQSBImprove.Security.GeneratedSourceExecution

namespace PQSBImprove.Security.ReleasedContextHistory
open OracleComp OracleSpec LazyDoubleHash DeferredPrivateTables PostRouting
open Selection Segwit Sighash Sighash.CanonicalFields TypedHashChain ByteDoubleHash ByteOracleDomains
open CausalByteHistory CausalErasure SourceScanTrace SourceComponentLocality

section Replay
variable {Outer Value Result : Type} [DecidableEq Outer] [DecidableEq Value]

/-- One consistent interpretation of the actually observed receipts follows
the same adaptive branch and retains the full chronological log. -/
theorem routed_replay (alpha : Outer → Value) (beta : Value → Value) (flat : Outer → Value)
    (client : OracleComp (spec Outer Value) Result) (routing : State Outer Value)
    (source : Outer ⊕ Value → Value)
    (consistent : ∀ entry ∈ (RoutingPrefix.observe alpha beta flat client routing).1.2,
      source entry.1 = entry.2) :
    (evalWithAnswerFn (QueryImpl.ofFn source) client, tableQueryLog client source) =
      (RoutingPrefix.observe alpha beta flat client routing).1 := by
  induction client using OracleComp.inductionOn generalizing routing with
  | pure result => rfl
  | query_bind input next ih =>
    rw [RoutingPrefix.observe_query] at consistent ⊢
    let value := response alpha beta flat routing input
    have head : source input = value := consistent ⟨input, value⟩ List.mem_cons_self
    have tail := ih value (advance alpha routing input) (fun entry member => consistent entry (List.mem_cons_of_mem _ member))
    simp only [evalWithAnswerFn_bind, tableQueryLog_query_bind]
    change (evalWithAnswerFn (QueryImpl.ofFn source) (next (source input)),
      ⟨input, source input⟩ :: tableQueryLog (next (source input)) source) = _
    rw [head]
    exact congrArg (fun result => (result.1, ⟨input, value⟩ :: result.2)) tail

end Replay

variable {bound : Nat} {A : Type}

theorem sha_bytes (tables : FullTables bound) (input : Input bound) :
    (OraclePrimitives.algorithms tables).sha256 (bytes input) = tables.1 input := by
  simp only [OraclePrimitives.algorithms, dite_eq_left (bytes_bound input)]
  exact congrArg tables.1 (bytes_injective bound (show bytes (ofBytes (bytes input) (bytes_bound input)) = bytes input from rfl))

theorem digest_bytes (enough : 32 ≤ bound) (tables : FullTables bound) (input : Input bound) :
    (OraclePrimitives.algorithms tables).hash256 (bytes input) = tables.1 (encoded enough (tables.1 input)) := by
  change (OraclePrimitives.algorithms tables).sha256 (List.ofFn ((OraclePrimitives.algorithms tables).sha256 (bytes input))) = _
  rw [sha_bytes]
  exact sha_bytes tables (encoded enough (tables.1 input))

/-- The bounded mathematical BIP143 interpretation and the actual charged
primitive interpretation agree at every actual component input. -/
theorem hash_agrees (enough : 520 ≤ bound) (tables : FullTables bound) (input : Input bound) :
    FullChallengeProgram.hash enough (liftFull tables) (bytes input) =
      (OraclePrimitives.algorithms tables).hash256 (bytes input) := by
  rw [FullChallengeProgram.hash_full, digest_bytes (by omega)]

/-- Raw receipt consistency implies digest-history consistency, including
components whose first input has exactly 32 bytes. -/
theorem history_consistent (enough : 32 ≤ bound) (tables : FullTables bound)
    (raw : QueryLog (byteSpec bound)) (consistent : ∀ entry ∈ raw, tables.1 entry.1 = entry.2) :
    ObservedContexts.Consistent (OraclePrimitives.algorithms tables).hash256 (ObservedCompletion.history enough raw) := by
  rintro ⟨input, value⟩ member
  obtain ⟨outer, middle, inputEq, first, second⟩ := (ObservedCompletion.history_member_iff enough raw input value).mp member
  change (OraclePrimitives.algorithms tables).hash256 input = value
  rw [← inputEq, digest_bytes enough, consistent _ first]
  exact consistent _ second

/-- Recover the actual typed return and SHA log of a routed prephase from
one interpretation of its actual raw receipts. -/
theorem typed_replay (enough : 520 ≤ bound) (tables : FullTables bound)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (client : OracleComp (SharedBaseQueries.RawSpec bound) A) (routing : State (Outside32 bound) Middle)
    (consistent : ∀ entry ∈ unlabel (by omega : 32 ≤ bound)
      (RoutingPrefix.observe alpha beta flat (SourceExecution.compileTyped enough tables.2 client) routing).1.2,
      tables.1 entry.1 = entry.2) :
    (evalWithAnswerFn (QueryImpl.ofFn (liftFull tables)) client,
      relabel (by omega : 32 ≤ bound) (rawLog tables client)) =
      (RoutingPrefix.observe alpha beta flat (SourceExecution.compileTyped enough tables.2 client) routing).1 := by
  have same := routed_replay alpha beta flat (SourceExecution.compileTyped enough tables.2 client) routing
    (splitTable bound (by omega) tables.1) (by
      intro entry member
      exact consistent _ (List.mem_map.mpr ⟨entry, member, rfl⟩))
  rw [SourceExecution.compileTyped_log] at same
  have value : evalWithAnswerFn (QueryImpl.ofFn (splitTable bound (by omega) tables.1))
      (SourceExecution.compileTyped enough tables.2 client) = evalWithAnswerFn (QueryImpl.ofFn (liftFull tables)) client := by
    rw [SourceExecution.compileTyped, ByteDoubleHash.compile_eval, OracleScript.compile_eval]
  rw [value] at same
  exact same

/-- The actual four-call preread contributes both nonce-invariant digests. -/
theorem preread_members (enough : 520 ≤ bound) (tables : FullTables bound) (context : Context)
    (components : FullChallengeProgram.ComponentFits bound context) :
    ObservedContexts.Known (ObservedCompletion.history (by omega : 32 ≤ bound)
      (rawLog tables (preread enough context components))) (ContextBinding.prevoutBytes context.tx) ∧
    ObservedContexts.Known (ObservedCompletion.history (by omega : 32 ≤ bound)
      (rawLog tables (preread enough context components))) (ContextBinding.outputBytes context.tx) := by
  have logs : rawLog tables (preread enough context components) =
      rawLog tables (FullChallengeProgram.digest enough (ofBytes _ components.prevouts)) ++
      rawLog tables (FullChallengeProgram.digest enough (ofBytes _ components.outputs)) := by
    simp only [preread, rawLog_bind, rawLog_pure, List.append_nil]
    rfl
  constructor
  · apply known_mono (by omega) (input := ContextBinding.prevoutBytes context.tx)
      (known := digest_known enough tables (ofBytes _ components.prevouts))
    rw [logs]
    exact List.subset_append_left _ _
  · apply known_mono (by omega) (input := ContextBinding.outputBytes context.tx)
      (known := digest_known enough tables (ofBytes _ components.outputs))
    rw [logs]
    exact List.subset_append_right _ _

/-- The typed log is retained in the actual pre-return. The returned
component values and their receipts follow from that same execution. -/
theorem enriched_preread (enough : 520 ≤ bound) (tables : FullTables bound)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (contexts : A → Context) (components : ∀ value, FullChallengeProgram.ComponentFits bound (contexts value))
    (pre : OracleComp (SharedBaseQueries.RawSpec bound) A) (routing : State (Outside32 bound) Middle)
    (consistent : ∀ entry ∈ unlabel (by omega : 32 ≤ bound)
      (RoutingPrefix.observe alpha beta flat
        (SourceExecution.compileTyped enough tables.2 (SourceSigningPrephase.enrich enough contexts components pre).withQueryLog) routing).1.2,
      tables.1 entry.1 = entry.2) :
    let before := RoutingPrefix.observe alpha beta flat
      (SourceExecution.compileTyped enough tables.2 (SourceSigningPrephase.enrich enough contexts components pre).withQueryLog) routing
    let context := contexts before.1.1.1.1
    let values := before.1.1.1.2
    let raw := unlabel (by omega : 32 ≤ bound) before.1.2
    (OraclePrimitives.algorithms tables).hash256 (ContextBinding.prevoutBytes context.tx) = values.1 ∧
    (OraclePrimitives.algorithms tables).hash256 (ContextBinding.outputBytes context.tx) = values.2 ∧
    ObservedContexts.Known (ObservedCompletion.history (by omega : 32 ≤ bound) raw) (ContextBinding.prevoutBytes context.tx) ∧
    ObservedContexts.Known (ObservedCompletion.history (by omega : 32 ≤ bound) raw) (ContextBinding.outputBytes context.tx) := by
  let enriched := SourceSigningPrephase.enrich enough contexts components pre
  have same := typed_replay enough tables alpha beta flat enriched.withQueryLog routing consistent
  have returned := congrArg (fun result => result.1.1) same
  have logged := congrArg Prod.snd same
  simp only [evalWithAnswerFn_withQueryLog, enriched, SourceSigningPrephase.enrich_eval] at returned
  let original := evalWithAnswerFn (QueryImpl.ofFn (liftFull tables)) pre
  have rawEq := congrArg (unlabel (by omega : 32 ≤ bound)) logged
  rw [unlabel_relabel] at rawEq
  have rawLogged : rawLog tables enriched.withQueryLog = rawLog tables enriched := by
    simp only [rawLog_expand, tableQueryLog, runLog_withQueryLog]
  rw [rawLogged] at rawEq
  have prereadIncluded : rawLog tables (preread enough (contexts original) (components original)) ⊆ rawLog tables enriched := by
    simp only [enriched, SourceSigningPrephase.enrich, rawLog_bind, rawLog_pure, List.append_nil]
    exact List.subset_append_right _ _
  have covered := preread_members enough tables (contexts original) (components original)
  have previous := known_mono (by omega) prereadIncluded _ covered.1
  have outputs := known_mono (by omega) prereadIncluded _ covered.2
  dsimp only
  rw [← returned, ← rawEq]
  refine ⟨?_, ?_, previous, outputs⟩
  · exact (hash_agrees enough tables (ofBytes _ (components original).prevouts)).symm
  · exact (hash_agrees enough tables (ofBytes _ (components original).outputs)).symm

section Visible
variable {Nonce : Type} [DecidableEq Nonce]
    (enough : 520 ≤ bound) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound) (alpha : Outside32 bound → Middle)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
    (context : Context) (values : Middle × Middle)
    (nonces : Nonce → SourceByteBounds.Nonce) (attempted : List Nonce)
    (selected : Option Nonce) (words : FixedQueries.AllWords)

/-- The two sequence receipts are retained even for a rejected attempt.
The selected index therefore does not create a hidden-reply premise. -/
theorem sequence_receipts (index : Nonce) (visited : index ∈ attempted) :
    let input := SourceScanOrder.sequenceInput enough (nonces index).1
    let log := SourceRetainedHistory.visibleScan enough pool first pub fits alpha outside context values nonces attempted selected words
    (⟨Sum.inl input, alpha input⟩ : Sigma (splitSpec bound)) ∈ log ∧
    (⟨Sum.inr (alpha input), sequenceDigest bound enough pool first pub fits outside (nonces index).1⟩ : Sigma (splitSpec bound)) ∈ log := by
  dsimp only
  have retained (entry : Sigma (splitSpec bound))
      (member : (true, entry) ∈ MinimalScanAnnotations.candidate enough pool first pub fits alpha outside context values
        (nonces index) (fun gate => CanonicalBlocks.responseEquiv.symm (words gate))) :
      entry ∈ SourceRetainedHistory.visibleScan enough pool first pub fits alpha outside context values nonces attempted selected words := by
    apply (kept_member _ entry).mpr
    apply List.mem_flatMap.mpr
    refine ⟨index, visited, ?_⟩
    unfold ReleasedScanAnnotations.reveal
    split
    · exact List.mem_map.mpr ⟨entry, List.mem_map.mpr ⟨(true, entry), member, rfl⟩, rfl⟩
    · exact member
  constructor <;> apply retained <;> simp only [MinimalScanAnnotations.candidate, List.mem_append, List.mem_cons, true_or, or_true]

/-- A completed digest-history entry with the actual retained sequence
value, rather than merely an existential or unqueried value. -/
theorem sequence_known (index : Nonce) (visited : index ∈ attempted) :
    (littleEndian 4 (nonces index).1.toNat, sequenceDigest bound enough pool first pub fits outside (nonces index).1) ∈
      ObservedCompletion.history (by omega : 32 ≤ bound) (unlabel (by omega : 32 ≤ bound)
        (SourceRetainedHistory.visibleScan enough pool first pub fits alpha outside context values nonces attempted selected words)) := by
  have receipts := sequence_receipts enough pool first pub fits alpha outside context values nonces attempted selected words index visited
  let input := SourceScanOrder.sequenceInput enough (nonces index).1
  refine (ObservedCompletion.history_member_iff _ _ _ _).mpr ⟨input.val, alpha input, rfl, ?_, ?_⟩
  · apply unlabel_member (by omega : 32 ≤ bound)
    rw [queryEquiv_outside]
    exact receipts.1
  · apply unlabel_member (by omega : 32 ≤ bound)
    rw [queryEquiv_encoded]
    exact receipts.2

/-- Actual preread receipts plus retained sequence receipts cover the
nonce-updated context's ALL components. No canonical reply is needed. -/
theorem covers (preLog postLog : QueryLog (splitSpec bound))
    (input : Sighash.Input) (single : context.tx.inputs = [input])
    (previous : ObservedContexts.Known (ObservedCompletion.history (by omega : 32 ≤ bound)
      (unlabel (by omega : 32 ≤ bound) preLog)) (ContextBinding.prevoutBytes context.tx))
    (outputs : ObservedContexts.Known (ObservedCompletion.history (by omega : 32 ≤ bound)
      (unlabel (by omega : 32 ≤ bound) preLog)) (ContextBinding.outputBytes context.tx))
    (index : Nonce) (visited : index ∈ attempted) :
    ObservedContexts.CoversAll (ObservedCompletion.history (by omega : 32 ≤ bound)
      (unlabel (by omega : 32 ≤ bound) (preLog ++
        SourceRetainedHistory.visibleScan enough pool first pub fits alpha outside context values nonces attempted selected words ++ postLog)))
      (context.withNonce (nonces index).1 (nonces index).2) := by
  have preIncluded : preLog ⊆ preLog ++ SourceRetainedHistory.visibleScan enough pool first pub fits alpha outside context values nonces attempted selected words ++ postLog :=
    fun entry member => List.mem_append_left _ (List.mem_append_left _ member)
  have scanIncluded : SourceRetainedHistory.visibleScan enough pool first pub fits alpha outside context values nonces attempted selected words ⊆
      preLog ++ SourceRetainedHistory.visibleScan enough pool first pub fits alpha outside context values nonces attempted selected words ++ postLog :=
    fun entry member => List.mem_append_left _ (List.mem_append_right _ member)
  intro bytes member
  simp only [ComponentDependencies.allInputs, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · rw [nonce_prevouts_eq context input single]
    exact known_mono (by omega) (SourceVisibleCollision.unlabel_subset (by omega) preIncluded) _ previous
  · rw [nonce_sequences context input single]
    exact known_mono (by omega) (SourceVisibleCollision.unlabel_subset (by omega) scanIncluded) _
      ⟨_, sequence_known enough pool first pub fits alpha outside context values nonces attempted selected words index visited⟩
  · rw [nonce_outputs]
    exact known_mono (by omega) (SourceVisibleCollision.unlabel_subset (by omega) preIncluded) _ outputs

end Visible

abbrev PreValue (bound : Nat) (A : Type) := (A × (Middle × Middle)) × QueryLog (SharedBaseQueries.RawSpec bound)

/-- Both ALL coverage and the actual label identity are extracted from the
same enriched prephase and retained visible sequence pair. Source consistency
is a receipt interpretation; the recovered-cache specialization follows below. -/
theorem observed_context {Nonce : Type} [DecidableEq Nonce]
    (enough : 520 ≤ bound) (tables : FullTables bound)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (fits : blockBound pool first pub ≤ bound)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
    (contexts : A → Context) (components : ∀ value, FullChallengeProgram.ComponentFits bound (contexts value))
    (pre : OracleComp (SharedBaseQueries.RawSpec bound) A) (routing : State (Outside32 bound) Middle)
    (nonces : PreValue bound A → Nonce → SourceByteBounds.Nonce) (attempted : PreValue bound A → List Nonce)
    (selected : PreValue bound A → Option Nonce) (words : PreValue bound A → FixedQueries.AllWords)
    (postLog : QueryLog (splitSpec bound)) :
    let before := RoutingPrefix.observe alpha beta flat
      (SourceExecution.compileTyped enough tables.2 (SourceSigningPrephase.enrich enough contexts components pre).withQueryLog) routing
    let context := contexts before.1.1.1.1
    let raw := unlabel (by omega : 32 ≤ bound)
      (SourceVisiblePrediction.visibleHistory enough pool first pub fits outside alpha
        (fun value => contexts value.1.1) (fun value => value.1.2) nonces attempted selected words before postLog)
    (∀ entry ∈ raw, tables.1 entry.1 = entry.2) →
    ∀ (input : Sighash.Input), context.tx.inputs = [input] →
    ∀ index ∈ attempted before.1.1,
      ObservedContexts.CoversAll (ObservedCompletion.history (by omega : 32 ≤ bound) raw)
        (context.withNonce (nonces before.1.1 index).1 (nonces before.1.1 index).2) ∧
      ofContext (OraclePrimitives.algorithms tables).hash256
        (context.withNonce (nonces before.1.1 index).1 (nonces before.1.1 index).2) =
        label bound enough pool first pub fits outside context before.1.1.1.2 (nonces before.1.1 index) := by
  dsimp only
  intro consistent input single index visited
  let before := RoutingPrefix.observe alpha beta flat
    (SourceExecution.compileTyped enough tables.2 (SourceSigningPrephase.enrich enough contexts components pre).withQueryLog) routing
  let context := contexts before.1.1.1.1
  let log := SourceVisiblePrediction.visibleHistory enough pool first pub fits outside alpha
    (fun value => contexts value.1.1) (fun value => value.1.2) nonces attempted selected words before postLog
  have preIncluded : before.1.2 ⊆ log := fun entry member => List.mem_append_left _ (List.mem_append_left _ member)
  have preConsistent : ∀ entry ∈ unlabel (by omega : 32 ≤ bound) before.1.2, tables.1 entry.1 = entry.2 :=
    fun entry member => consistent entry ((SourceVisibleCollision.unlabel_subset (by omega) preIncluded) member)
  obtain ⟨previous, outputs, previousKnown, outputsKnown⟩ := enriched_preread enough tables alpha beta flat contexts components pre routing preConsistent
  have covered := covers enough pool first pub fits alpha outside context before.1.1.1.2
    (nonces before.1.1) (attempted before.1.1) (selected before.1.1) (words before.1.1) before.1.2 postLog
    input single previousKnown outputsKnown index visited
  refine ⟨covered, fields_eq_label bound enough pool first pub fits outside context input single _ _ previous outputs _ ?_⟩
  have recorded := sequence_known enough pool first pub fits alpha outside context before.1.1.1.2
    (nonces before.1.1) (attempted before.1.1) (selected before.1.1) (words before.1.1) index visited
  have scanIncluded : SourceRetainedHistory.visibleScan enough pool first pub fits alpha outside context before.1.1.1.2
      (nonces before.1.1) (attempted before.1.1) (selected before.1.1) (words before.1.1) ⊆ log :=
    fun entry member => List.mem_append_left _ (List.mem_append_right _ member)
  exact history_consistent (by omega) tables (unlabel (by omega) log) consistent _
    (ObservedCompletion.history_mono (by omega) (SourceVisibleCollision.unlabel_subset (by omega) scanIncluded) recorded)

section Recovered
open SourceVisiblePrediction
variable {Before After Nonce : Type} [DecidableEq Nonce]
    (enough : 520 ≤ bound) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle)
    (contexts : Before → Context) (values : Before → Middle × Middle)
    (nonces : Before → Nonce → SourceByteBounds.Nonce) (attempted : Before → List Nonce)
    (selected : Before → Option Nonce) (words : Before → FixedQueries.AllWords)
    (pre : OracleComp (splitSpec bound) Before) (post : Before → OracleComp (splitSpec bound) After)

/-- Every retained visible receipt is interpreted by this actual restored
post's final cache. The prephase and scan source need not be globally equal
to the patched post table; only their genuinely retained receipts persist. -/
theorem recovered_visible (answers : AdaptiveBlocks.Answers Fields)
    (unchanged : RoutingPrefix.observe alpha beta
      (current enough pool first pub fits outside alpha beta contexts values nonces selected words pre answers)
      pre (state (empty _ _)) = prior pool first pub fits outside alpha beta pre answers)
    (invariant : (RestoredPostCache.restore alpha beta
      (current enough pool first pub fits outside alpha beta contexts values nonces selected words pre answers)
      (boundary enough pool first pub fits outside alpha beta contexts values nonces attempted pre answers)).Invariant)
    (good : (PrefixCounting.observation alpha beta
      (current enough pool first pub fits outside alpha beta contexts values nonces selected words pre answers)
      (post (prior pool first pub fits outside alpha beta pre answers).1.1)
      (RestoredPostCache.restore alpha beta
        (current enough pool first pub fits outside alpha beta contexts values nonces selected words pre answers)
        (boundary enough pool first pub fits outside alpha beta contexts values nonces attempted pre answers))).2.failed = false) :
    let source := CompletionExecution.byteSource (by omega : 32 ≤ bound)
      (PrefixCounting.observation alpha beta
        (current enough pool first pub fits outside alpha beta contexts values nonces selected words pre answers)
        (post (prior pool first pub fits outside alpha beta pre answers).1.1)
        (RestoredPostCache.restore alpha beta
          (current enough pool first pub fits outside alpha beta contexts values nonces selected words pre answers)
          (boundary enough pool first pub fits outside alpha beta contexts values nonces attempted pre answers))).2
    ∀ entry ∈ unlabel (by omega : 32 ≤ bound)
      (visibleLog enough pool first pub fits outside alpha beta contexts values nonces attempted selected words pre post answers),
      source entry.1 = entry.2 := by
  let before := prior pool first pub fits outside alpha beta pre answers
  let flat := current enough pool first pub fits outside alpha beta contexts values nonces selected words pre answers
  let marks := SourceRetainedHistory.sourceMarks enough pool first pub fits alpha outside
    (contexts before.1.1) (values before.1.1) (nonces before.1.1) (attempted before.1.1) (selected before.1.1)
  let allMarks := ErasedPostRead.visible (before.1.2.map Sigma.fst) ++ marks
  have keeps : RetainedScanPrefix.KeepsOuter allMarks := by
    intro mark member outer equal
    rcases List.mem_append.mp member with earlier | later
    · obtain ⟨query, _, rfl⟩ := List.mem_map.mp earlier
      rfl
    · exact SourceRetainedHistory.source_keeps enough pool first pub fits alpha outside
        (contexts before.1.1) (values before.1.1) (nonces before.1.1) (attempted before.1.1) (selected before.1.1) mark later outer equal
  have located : boundary enough pool first pub fits outside alpha beta contexts values nonces attempted pre answers =
      RoutingSafety.replay alpha (RoutingSafety.capture (empty _ _)) (allMarks.map Prod.snd) := by
    have labelsEq := SourceRetainedHistory.source_labels enough pool first pub fits alpha outside
      (contexts before.1.1) (values before.1.1) (nonces before.1.1) (attempted before.1.1) (selected before.1.1)
    change _ = RoutingSafety.replay alpha _ ((ErasedPostRead.visible (before.1.2.map Sigma.fst) ++ marks).map Prod.snd)
    rw [List.map_append]
    simp only [ErasedPostRead.visible, List.map_map, Function.comp_def]
    rw [labelsEq]
    rfl
  have source := RetainedSelectorRun.retained_source alpha beta flat allMarks keeps
    (boundary enough pool first pub fits outside alpha beta contexts values nonces attempted pre answers) located
    (post before.1.1) invariant Sighash.zeroHash good
  dsimp only
  intro entry member
  rw [← SourceVisibleCollision.retained_log enough pool first pub fits outside alpha beta contexts values nonces attempted selected words pre post answers unchanged good] at member
  obtain ⟨original, present, rfl⟩ := List.mem_map.mp member
  have stored := source original present
  simpa only [CompletionExecution.byteSource, Function.comp_apply, Equiv.apply_symm_apply] using stored

end Recovered

/-- The production builder case obtains its bounds and single-input
property from the actual context. The recovered source comes from this same
restored post; all preread/sequence receipt interpretations are discharged. -/
theorem recovered_builder {After Nonce : Type} [DecidableEq Nonce]
    (enough : 520 ≤ bound) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (terminal : Input bound → Terminal)
    (contexts : A → Context) (builders : ∀ value, GeneratedSourceExecution.Builder (contexts value))
    (pre : OracleComp (SharedBaseQueries.RawSpec bound) A)
    (nonces : PreValue bound A → Nonce → SourceByteBounds.Nonce) (attempted : PreValue bound A → List Nonce)
    (selected : PreValue bound A → Option Nonce) (words : PreValue bound A → FixedQueries.AllWords)
    (post : PreValue bound A → OracleComp (splitSpec bound) After) (answers : AdaptiveBlocks.Answers Fields) :
    let components := fun value => GeneratedSourceExecution.componentFits enough (contexts value) (builders value)
    let split := SourceExecution.compileTyped enough terminal (SourceSigningPrephase.enrich enough contexts components pre).withQueryLog
    let contextOf := fun value : PreValue bound A => contexts value.1.1
    let valuesOf := fun value : PreValue bound A => value.1.2
    let before := SourceVisiblePrediction.prior pool first pub fits outside alpha beta split answers
    let flat := SourceVisiblePrediction.current enough pool first pub fits outside alpha beta contextOf valuesOf nonces selected words split answers
    let shadow := SourceVisiblePrediction.boundary enough pool first pub fits outside alpha beta contextOf valuesOf nonces attempted split answers
    let result := PrefixCounting.observation alpha beta flat (post before.1.1) (RestoredPostCache.restore alpha beta flat shadow)
    let tables : FullTables bound := (CompletionExecution.byteSource (by omega : 32 ≤ bound) result.2, terminal)
    let raw := unlabel (by omega : 32 ≤ bound) (SourceVisiblePrediction.visibleLog enough pool first pub fits outside alpha beta
      contextOf valuesOf nonces attempted selected words split post answers)
    RoutingPrefix.observe alpha beta flat split (state (empty _ _)) = before →
    (RestoredPostCache.restore alpha beta flat shadow).Invariant → result.2.failed = false →
    ∀ index ∈ attempted before.1.1,
      ObservedContexts.CoversAll (ObservedCompletion.history (by omega : 32 ≤ bound) raw)
        ((contextOf before.1.1).withNonce (nonces before.1.1 index).1 (nonces before.1.1 index).2) ∧
      ofContext (OraclePrimitives.algorithms tables).hash256
        ((contextOf before.1.1).withNonce (nonces before.1.1 index).1 (nonces before.1.1 index).2) =
        label bound enough pool first pub fits outside (contextOf before.1.1) (valuesOf before.1.1) (nonces before.1.1 index) := by
  dsimp only
  intro unchanged invariant good index visited
  let components := fun value => GeneratedSourceExecution.componentFits enough (contexts value) (builders value)
  let split := SourceExecution.compileTyped enough terminal (SourceSigningPrephase.enrich enough contexts components pre).withQueryLog
  let contextOf := fun value : PreValue bound A => contexts value.1.1
  let valuesOf := fun value : PreValue bound A => value.1.2
  let before := SourceVisiblePrediction.prior pool first pub fits outside alpha beta split answers
  let flat := SourceVisiblePrediction.current enough pool first pub fits outside alpha beta contextOf valuesOf nonces selected words split answers
  let shadow := SourceVisiblePrediction.boundary enough pool first pub fits outside alpha beta contextOf valuesOf nonces attempted split answers
  let result := PrefixCounting.observation alpha beta flat (post before.1.1) (RestoredPostCache.restore alpha beta flat shadow)
  let tables : FullTables bound := (CompletionExecution.byteSource (by omega : 32 ≤ bound) result.2, terminal)
  have consistent := recovered_visible enough pool first pub fits outside alpha beta contextOf valuesOf nonces attempted selected words split post answers
    unchanged invariant good
  exact observed_context enough tables pool first pub fits alpha beta
    (PrefixCounting.flat bound pool first pub fits outside answers) outside contexts components pre (state (empty _ _))
    nonces attempted selected words
    (SourceVisiblePrediction.later enough pool first pub fits outside alpha beta contextOf valuesOf nonces attempted selected words split post answers).1.2
    consistent (builders before.1.1.1.1).input (builders before.1.1.1.1).single index visited

/-- Nonce updates retain the builder's actual short output script, so
CompactSize serialization of the released context has no extra premise. -/
theorem builder_serializable (context : Context) (builder : GeneratedSourceExecution.Builder context)
    (nonce : SourceByteBounds.Nonce) : (context.withNonce nonce.1 nonce.2).tx.Serializable := by
  intro output member
  change output ∈ context.tx.outputs at member
  rw [builder.oneOutput] at member
  have equal := List.mem_singleton.mp member
  subst output
  have bounded := builder.scriptBound
  omega

end PQSBImprove.Security.ReleasedContextHistory
