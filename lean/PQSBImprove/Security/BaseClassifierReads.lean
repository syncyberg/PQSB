/- Every physical SHA read of the final base classifier is either a final
root-valued opening or a root-valued prior reply. Terminal checks use the
fixed RIPEMD table. This is an exact read-provenance statement, before the
actual loader and public decoder are used to discharge cache presence. -/
import PQSBImprove.Security.BaseClassifier

noncomputable section
namespace PQSBImprove.Security.BaseClassifierReads
open OracleComp OracleSpec Introspection.Malleable
open TypedHashChain ByteOracleDomains WitnessBaseReduction BaseClassifier
open SourceScanTrace ByteDoubleHash

variable {bound : Nat}

def receipt (enough : 520 ≤ bound) (tables : FullTables bound) (root : Item) : Sigma (byteSpec bound) :=
  ⟨widen enough root, tables.1 (widen enough root)⟩

theorem terminal_log (enough : 520 ≤ bound) (tables : FullTables bound) (input : UpstreamInput) :
    rawLog tables (BaseClassifier.terminal enough input) =
      match input with
      | .inl root => [receipt enough tables root]
      | .inr _ => [] := by
  cases input with
  | inl root =>
    simp only [BaseClassifier.terminal, rawLog_bind, PublicPatchPreparation.sha_log]
    rfl
  | inr pair => rfl

theorem opening_reads (enough : 520 ≤ bound) (tables : FullTables bound)
    (publicKey : Fin 113 → Item) (entry : Selections) (value : Values)
    (observed : Sigma (byteSpec bound)) (present : observed ∈ rawLog tables (opening enough publicKey entry value)) :
    ∃ root, value = .inl root ∧ observed = receipt enough tables root := by
  cases interpreted : HashChain.Val.toIn entry.2 value with
  | none => simp only [opening, interpreted, rawLog_pure, List.not_mem_nil] at present
  | some input =>
    simp only [opening, interpreted, rawLog_map, terminal_log] at present
    cases input with
    | inr pair => exact False.elim (List.not_mem_nil present)
    | inl root =>
      refine ⟨root, ?_, List.mem_singleton.mp present⟩
      exact (HashChain.Val.toIn_eq_some_iff.mp interpreted).2.symm

theorem walk_reads (enough : 520 ≤ bound) (tables : FullTables bound)
    (input : UpstreamInput) (level : Fin 2) (forward : input.level ≤ level)
    (observed : Sigma (byteSpec bound)) (present : observed ∈ rawLog tables (walk enough input level forward)) :
    ∃ root, input = .inl root ∧ observed = receipt enough tables root := by
  unfold walk at present
  split at present
  · simp only [rawLog_pure, List.not_mem_nil] at present
  · cases input with
    | inl root =>
      simp only [rawLog_map, PublicPatchPreparation.sha_log] at present
      exact ⟨root, rfl, List.mem_singleton.mp present⟩
    | inr pair => simp only [rawLog_pure, List.not_mem_nil] at present

theorem row_reads (enough : 520 ≤ bound) (tables : FullTables bound)
    (prior : Option (Selections × Values)) (level : Fin 2) (value : Values)
    (observed : Sigma (byteSpec bound)) (present : observed ∈ rawLog tables (row enough prior level value)) :
    ∃ entry root, prior = some (entry, .inl root) ∧ observed = receipt enough tables root := by
  cases prior with
  | none => simp only [row, rawLog_pure, List.not_mem_nil] at present
  | some pair =>
    rcases pair with ⟨entry, source⟩
    cases sourceAt : HashChain.Val.toIn entry.2 source with
    | none => simp only [row, sourceAt, rawLog_pure, List.not_mem_nil] at present
    | some fromInput =>
      cases targetAt : HashChain.Val.toIn level value with
      | none => simp only [row, sourceAt, targetAt, rawLog_pure, List.not_mem_nil] at present
      | some toInput =>
        simp only [row, sourceAt, targetAt] at present
        by_cases forward : fromInput.level ≤ level
        · simp only [forward, dite_true, rawLog_map] at present
          obtain ⟨root, same, observedEq⟩ := walk_reads enough tables fromInput level forward observed present
          subst fromInput
          have sourceEq := (HashChain.Val.toIn_eq_some_iff.mp sourceAt).2.symm
          exact ⟨entry, root, congrArg (fun value => some (entry, value)) sourceEq, observedEq⟩
        · simp only [forward, dite_false, rawLog_pure, List.not_mem_nil] at present

theorem family_reads {A : Type} (tables : FullTables bound) {count : Nat}
    (family : Fin count → OracleComp (SharedBaseQueries.RawSpec bound) A)
    (observed : Sigma (byteSpec bound)) (present : observed ∈ rawLog tables (Fin.mOfFn count family)) :
    ∃ position, observed ∈ rawLog tables (family position) := by
  rw [rawLog_family] at present
  obtain ⟨part, selected, inside⟩ := List.mem_flatten.mp present
  obtain ⟨position, rfl⟩ := List.mem_ofFn.mp selected
  exact ⟨position, inside⟩

theorem derivable_reads (enough : 520 ≤ bound) (tables : FullTables bound)
    (prior : Transcript) (level : Fin 2) (value : Values)
    (observed : Sigma (byteSpec bound)) (present : observed ∈ rawLog tables (derivable enough prior level value)) :
    ∃ position entry root, prior position = some (entry, .inl root) ∧ observed = receipt enough tables root := by
  simp only [derivable, rawLog_bind, rawLog_pure, List.append_nil] at present
  obtain ⟨position, inside⟩ := family_reads tables _ observed present
  obtain ⟨entry, root, priorEq, observedEq⟩ := row_reads enough tables (prior position) level value observed inside
  exact ⟨position, entry, root, priorEq, observedEq⟩

/-- A superset of classifier roots, including malformed depth/value
combinations that the classifier rejects without reading. -/
def Needed (outcome : HonestRequestGame.Outcome) (root : Item) : Prop :=
  ∃ selections values prior, outcome = some (selections, values, prior) ∧
    ((∃ position, values position = .inl root) ∨
      ∃ position entry, prior position = some (entry, .inl root))

theorem program_reads (enough : 520 ≤ bound) (tables : FullTables bound)
    (result : HonestRequestGame.Result) (observed : Sigma (byteSpec bound))
    (present : observed ∈ rawLog tables (BaseClassifier.program enough result)) :
    ∃ root, Needed result.2 root ∧ observed = receipt enough tables root := by
  rcases result with ⟨key, outcome⟩
  cases outcome with
  | none => simp only [BaseClassifier.program, rawLog_pure, List.not_mem_nil] at present
  | some output =>
    rcases output with ⟨selections, values, prior⟩
    simp only [BaseClassifier.program, rawLog_bind, rawLog_pure, List.append_nil] at present
    rcases List.mem_append.mp present with checked | derived
    · obtain ⟨position, inside⟩ := family_reads tables _ observed checked
      obtain ⟨root, valueEq, observedEq⟩ := opening_reads enough tables key.2
        (selections position) (values position) observed inside
      exact ⟨root, ⟨selections, values, prior, rfl, Or.inl ⟨position, valueEq⟩⟩, observedEq⟩
    · obtain ⟨position, inside⟩ := family_reads tables _ observed derived
      obtain ⟨asked, entry, root, priorEq, observedEq⟩ :=
        derivable_reads enough tables prior (selections position).2 (values position) observed inside
      exact ⟨root, ⟨selections, values, prior, rfl, Or.inr ⟨asked, entry, priorEq⟩⟩, observedEq⟩

/-- Cached roots suffice for exact suffix execution and complete cache
preservation, including its failure bit. This is a deterministic statement
about actual reads, not a fresh-query or probability assumption. -/
theorem cached (enough : 520 ≤ bound) (tables : FullTables bound)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (cache : LazyDoubleHash.Cache (Outside32 bound) Middle) (coherent : cache.Coherent)
    (result : HonestRequestGame.Result)
    (known : ∀ root, Needed result.2 root →
      cache.raw (ByteDoubleHash.queryEquiv bound (by omega : 32 ≤ bound) (widen enough root)) =
        some (tables.1 (widen enough root))) :
    (simulateQ (DeferredPrivateTables.answer alpha beta flat)
      (SourceExecution.compileTyped enough tables.2 (BaseClassifier.program enough result))).run cache =
      (evalWithAnswerFn (QueryImpl.ofFn (liftFull tables)) (BaseClassifier.program enough result), cache) := by
  have replayed := PublicPatchPreparation.cached_program alpha beta flat cache coherent
    (ByteDoubleHash.splitTable bound (by omega : 32 ≤ bound) tables.1)
    (SourceExecution.compileTyped enough tables.2 (BaseClassifier.program enough result))
  refine (replayed ?_).trans ?_
  · intro observed present
    rw [SourceExecution.compileTyped_log] at present
    obtain ⟨original, originalPresent, same⟩ := List.mem_map.mp present
    obtain ⟨root, needed, receiptEq⟩ := program_reads enough tables result original originalPresent
    subst original
    subst observed
    exact known root needed
  · congr 1
    rw [SourceExecution.compileTyped, ByteDoubleHash.compile_eval, OracleScript.compile_eval]

end PQSBImprove.Security.BaseClassifierReads
