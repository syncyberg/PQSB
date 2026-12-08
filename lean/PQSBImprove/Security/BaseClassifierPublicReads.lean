/- Root-query provenance through the actual public pre/request/post trees.
The proof follows the executed continuation and preserves the honest request
transcript. No hidden scan replies construct the public tree. -/
import PQSBImprove.Security.BaseClassifierDecoderReads
import PQSBImprove.Security.BaseClassifierRequests

noncomputable section
namespace PQSBImprove.Security.BaseClassifierPublicReads
open OracleComp OracleSpec Introspection.Malleable
open Selection Segwit Sighash CanonicalFields TypedHashChain ByteOracleDomains
open WitnessBaseReduction SourceScanTrace BaseClassifierReads BaseClassifierDecoderReads

variable {bound : Nat} {A Before : Type} {count : Nat}

def FinalReads (enough : 520 ≤ bound) (secrets : ProbComp (Fin 113 → Item))
    (tables : FullTables bound) (key : ByteChainSecurity.Key) (tree : BaseTree bound) : Prop :=
  ∀ prior selections values updated,
    run (fullScheme bound enough (PatchedWitnessDecoder.base secrets)) (liftFull tables) key tree prior =
      some (selections, values, updated) →
    ∀ position root, values position = .inl root →
      receipt enough tables root ∈ rawLog tables (HonestRequestProgram.adversary enough key tree prior)

theorem append_log (enough : 520 ≤ bound) (tables : FullTables bound) (key : ByteChainSecurity.Key)
    (client : OracleComp (SharedBaseQueries.RawSpec bound) A) (next : A → BaseTree bound) (prior : Transcript) :
    rawLog tables (HonestRequestProgram.adversary enough key (SharedChallengeReduction.append client next) prior) =
      rawLog tables client ++ rawLog tables (HonestRequestProgram.adversary enough key
        (next (evalWithAnswerFn (QueryImpl.ofFn (liftFull tables)) client)) prior) := by
  change rawLog tables (HonestRequestProgram.base _ _ _ prior) = _
  rw [HonestRequestProgram.base_append, rawLog_bind]
  rfl

theorem append_reads (enough : 520 ≤ bound) (secrets : ProbComp (Fin 113 → Item))
    (tables : FullTables bound) (key : ByteChainSecurity.Key)
    (client : OracleComp (SharedBaseQueries.RawSpec bound) A) (next : A → BaseTree bound)
    (children : ∀ value, FinalReads enough secrets tables key (next value)) :
    FinalReads enough secrets tables key (SharedChallengeReduction.append client next) := by
  intro prior selections values updated returned position root same
  rw [SharedChallengeReduction.run_append] at returned
  rw [append_log]
  exact List.mem_append_right _ (children _ prior selections values updated returned position root same)

theorem finish_reads (enough : 520 ≤ bound) (secrets : ProbComp (Fin 113 → Item))
    (tables : FullTables bound) (key : ByteChainSecurity.Key) (client : PublicOfferedWitness.PairProgram bound)
    (read : ∀ position root,
      (evalWithAnswerFn (QueryImpl.ofFn (liftFull tables)) client).2 position = .inl root →
      receipt enough tables root ∈ rawLog tables client) :
    FinalReads enough secrets tables key (PublicOfferedWitness.finish client) := by
  intro prior selections values updated returned position root same
  rw [PublicOfferedWitness.finish_run] at returned
  have equal := Option.some.inj returned
  have valuesEq := congrArg (fun output => output.2.1) equal
  change (evalWithAnswerFn (QueryImpl.ofFn (liftFull tables)) client).2 = values at valuesEq
  rw [← valuesEq] at same
  rw [PublicOfferedWitness.finish, append_log]
  exact List.mem_append_left _ (read position root same)

theorem toBase_reads (enough : 520 ≤ bound) (secrets : ProbComp (Fin 113 → Item))
    (tables : FullTables bound) (key : ByteChainSecurity.Key)
    (offered : RequestTree bound A) (next : A → BaseTree bound)
    (children : ∀ value, FinalReads enough secrets tables key (next value)) :
    FinalReads enough secrets tables key (offered.toBase next) := by
  intro prior selections values updated returned position root same
  rw [Introspection.Script.SimTree.run_toBase] at returned
  cases ran : offered.run (fullScheme bound enough (PatchedWitnessDecoder.base secrets)) (liftFull tables) key prior with
  | none => simp only [ran, Option.bind_none] at returned; cases returned
  | some pair =>
    rcases pair with ⟨value, answered⟩
    simp only [ran, Option.bind_some] at returned
    have composed : HonestRequestProgram.adversary enough key (offered.toBase next) prior =
        (do let result ← HonestRequestProgram.offered enough key offered prior
            match result with
            | none => pure none
            | some (output, transcript) => HonestRequestProgram.adversary enough key (next output) transcript) := by
      refine (HonestRequestProgram.base_toBase ChainAdapter.allowed
        (HonestRequestProgram.service enough key.1) offered next prior).trans ?_
      congr 1
      funext result
      rcases result with _ | ⟨output, transcript⟩ <;> rfl
    rw [composed, rawLog_bind, HonestRequestProgram.offered_eval enough secrets, ran]
    exact List.mem_append_right _ (children value answered selections values updated returned position root same)

theorem idle_reads (enough : 520 ≤ bound) (tables : FullTables bound) (client : Program bound)
    (position : Fin 11) (root : Item)
    (same : (evalWithAnswerFn (QueryImpl.ofFn (liftFull tables)) (PublicOfferedWitness.idle client)).2 position = .inl root) :
    receipt enough tables root ∈ rawLog tables (PublicOfferedWitness.idle client) := by
  rw [PublicOfferedWitness.idle_eval enough] at same
  simp only [PublicOfferedWitness.idle, rawLog_bind, rawLog_pure, List.append_nil]
  exact List.mem_append_right _ (decoder_root enough tables _ _ position root same)

theorem released_reads (enough : 520 ≤ bound) (tables : FullTables bound)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (fits : blockBound pool first pub ≤ bound)
    (context : Context) (components : TypedHashChain.Middle × TypedHashChain.Middle)
    (nonce : SourceByteBounds.Nonce) (words : Generator.SigningWordFibers.WordBlock) (client : Program bound)
    (position : Fin 11) (root : Item)
    (same : (evalWithAnswerFn (QueryImpl.ofFn (liftFull tables))
      (PublicOfferedWitness.released enough pool first pub fits context components nonce words client)).2 position = .inl root) :
    receipt enough tables root ∈ rawLog tables
      (PublicOfferedWitness.released enough pool first pub fits context components nonce words client) := by
  simp only [PublicOfferedWitness.released, evalWithAnswerFn_bind, PatchedWitnessDecoder.program_eval] at same
  simp only [PublicOfferedWitness.released, rawLog_bind]
  apply List.mem_append_right
  apply List.mem_append_right
  exact patched_root enough _ tables _ position root same

/-- Every output of the actual source-offer public tree retains its root
receipt, through either idle decoding or the public patched decoder. -/
theorem public_tree (enough : 520 ≤ bound) (secrets : ProbComp (Fin 113 → Item))
    (tables : FullTables bound) (key : ByteChainSecurity.Key)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (fits : blockBound pool first pub ≤ bound)
    (contexts : Before → Context) (components : ∀ before, FullChallengeProgram.ComponentFits bound (contexts before))
    (pre : OracleComp (SharedBaseQueries.RawSpec bound) Before) (schedule : Fin count → SourceByteBounds.Nonce)
    (post : PublicOfferedWitness.Prior bound Before → PublicOfferedWitness.Release count → Program bound)
    (choice : PublicOfferedWitness.Choice bound count) :
    FinalReads enough secrets tables key
      (PublicOfferedWitness.tree enough pool first pub fits contexts components pre schedule post choice) := by
  unfold PublicOfferedWitness.tree
  apply append_reads
  intro before
  cases choice with
  | none => exact finish_reads enough secrets tables key _ (idle_reads enough tables _)
  | some pair =>
    rcases pair with ⟨index, offered⟩
    apply toBase_reads
    intro result
    apply finish_reads
    exact released_reads enough tables pool first pub fits (contexts before.1.1) before.1.2
      (schedule index) result.2 (post before (some (index, result.1, result.2)))

/-- The proof-only discarded prefix adds receipts without changing which
real decoder supplies the final root output. -/
theorem dummy_tree (enough : 520 ≤ bound) (secrets : ProbComp (Fin 113 → Item))
    (tables : FullTables bound) (key : ByteChainSecurity.Key)
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (fits : blockBound pool first pub ≤ bound)
    (contexts : Before → Context) (components : ∀ before, FullChallengeProgram.ComponentFits bound (contexts before))
    (pre : OracleComp (SharedBaseQueries.RawSpec bound) Before) (schedule : Fin count → SourceByteBounds.Nonce)
    (post : PublicOfferedWitness.Prior bound Before → PublicOfferedWitness.Release count → Program bound)
    (choice : PublicOfferedWitness.Choice bound count) :
    FinalReads enough secrets tables key
      (DummyOfferedWitness.tree enough pool first pub fits contexts components pre schedule post choice) := by
  unfold DummyOfferedWitness.tree
  apply append_reads
  intro before
  cases choice with
  | none => exact finish_reads enough secrets tables key _ (idle_reads enough tables _)
  | some pair =>
    rcases pair with ⟨index, offered⟩
    apply toBase_reads
    intro result
    apply append_reads
    intro ignored
    apply finish_reads
    exact released_reads enough tables pool first pub fits (contexts before.1.1) before.1.2
      (schedule index) result.2 (post before (some (index, result.1, result.2)))

end PQSBImprove.Security.BaseClassifierPublicReads
