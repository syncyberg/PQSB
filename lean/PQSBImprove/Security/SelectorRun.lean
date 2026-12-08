/- Construct selector execution data from the exact factored-table result.
The external query log and boundary cache are derived from that same result,
using its actual earliest canonical raw cut. No prefix execution, owner
exclusion or table-consistency premise must be separately supplied. -/
import PQSBImprove.Security.AlternativeSelector
import PQSBImprove.Security.CanonicalBoundary

namespace PQSBImprove.Security.SelectorRun
open OracleComp OracleSpec TypedHashChain ByteDoubleHash
open LazyDoubleHash LazyDoubleHashFlat ExternalPrefix

variable {bound : Nat} {Result : Type}

/-- The external log is a proof witness for the exact original result.
Both raw segments and the boundary cache come from its supported execution. -/
structure Evidence (flat : Outside32 bound → Middle)
    (client : OracleComp (splitSpec bound) Result)
    (result : (Result × QueryLog (splitSpec bound)) × Cache (Outside32 bound) Middle)
    (targets : Fin 9 → Outside32 bound) (before : QueryLog (splitSpec bound)) where
  log : QueryLog (externalSpec (Outside32 bound) Middle)
  boundary : Cache (Outside32 bound) Middle
  left : QueryLog (externalSpec (Outside32 bound) Middle)
  right : QueryLog (externalSpec (Outside32 bound) Middle)
  execution : (result, log) ∈ support (simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn flat))
    (program client.withQueryLog).withQueryLog)
  split : log = left ++ right
  head : Steps (empty (Outside32 bound) Middle) before left boundary
  tail : Steps boundary (result.1.2.drop before.length) right result.2
  owners : NoOwners targets boundary
  reads : NoReads targets left

noncomputable def evidence (alpha : Outside32 bound → Middle) (beta : Middle → Middle)
    (flat : Outside32 bound → Middle) (client : OracleComp (splitSpec bound) Result)
    (result : (Result × QueryLog (splitSpec bound)) × Cache (Outside32 bound) Middle)
    (returned : result = (simulateQ (DeferredPrivateTables.answer alpha beta flat) client.withQueryLog).run
      (empty (Outside32 bound) Middle)) (targets : Fin 9 → Outside32 bound)
    (gate : Fin 9) (value : Middle) (before after : QueryLog (splitSpec bound))
    (split : result.1.2 = before ++ ⟨Sum.inl (targets gate), value⟩ :: after)
    (free : FirstCanonicalBlock.Free targets before) : Evidence flat client result targets before := by
  have supported := (InnerSelector.table_facts alpha beta flat client).1
  rw [← returned] at supported
  exact Classical.choice (by
    obtain ⟨log, boundary, left, right, execution, splitLog, head, tail, owners, reads⟩ :=
      CanonicalBoundary.recorded_prefix flat client result supported targets gate value before after split free
    exact ⟨⟨log, boundary, left, right, execution, splitLog, head, tail, owners, reads⟩⟩)

/-- All semantic fields supplied by the caller describe the actual table
result and its first protected raw occurrence. The constructor derives the
internal prefix/suffix execution and retains every original result field. -/
noncomputable def ofSplit (alpha : Outside32 bound → Middle) (beta : Middle → Middle)
    (flat : Outside32 bound → Middle) (client : OracleComp (splitSpec bound) Result)
    (result : (Result × QueryLog (splitSpec bound)) × Cache (Outside32 bound) Middle)
    (returned : result = (simulateQ (DeferredPrivateTables.answer alpha beta flat) client.withQueryLog).run
      (empty (Outside32 bound) Middle)) (good : result.2.failed = false)
    (targets : Fin 9 → Outside32 bound) (gate : Fin 9) (value : Middle)
    (before after : QueryLog (splitSpec bound))
    (split : result.1.2 = before ++ ⟨Sum.inl (targets gate), value⟩ :: after)
    (free : FirstCanonicalBlock.Free targets before) : AllModeSelector.Run bound Result :=
  let cut := evidence alpha beta flat client result returned targets gate value before after split free
  { alpha := alpha
    beta := beta
    flat := flat
    client := client
    result := result
    returned := returned
    good := good
    before := before
    after := ⟨Sum.inl (targets gate), value⟩ :: after
    boundary := cut.boundary
    left := cut.left
    right := cut.right
    head := cut.head
    tail := by simpa only [split, List.drop_left] using cut.tail
    sameRun := split }

theorem ofSplit_fields (alpha : Outside32 bound → Middle) (beta : Middle → Middle)
    (flat : Outside32 bound → Middle) (client : OracleComp (splitSpec bound) Result)
    (result : (Result × QueryLog (splitSpec bound)) × Cache (Outside32 bound) Middle)
    (returned : result = (simulateQ (DeferredPrivateTables.answer alpha beta flat) client.withQueryLog).run
      (empty (Outside32 bound) Middle)) (good : result.2.failed = false)
    (targets : Fin 9 → Outside32 bound) (gate : Fin 9) (value : Middle)
    (before after : QueryLog (splitSpec bound))
    (split : result.1.2 = before ++ ⟨Sum.inl (targets gate), value⟩ :: after)
    (free : FirstCanonicalBlock.Free targets before) :
    let run := ofSplit alpha beta flat client result returned good targets gate value before after split free
    run.alpha = alpha ∧ run.beta = beta ∧ run.flat = flat ∧ run.client = client ∧
      run.result = result ∧ run.before = before ∧ run.after = ⟨Sum.inl (targets gate), value⟩ :: after :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The derived cache is precisely the deterministic raw-prefix replay.
Its owner exclusion and the corresponding external no-read property are
derived from the actual cut, not encoded as constructor prerequisites. -/
theorem ofSplit_boundary (alpha : Outside32 bound → Middle) (beta : Middle → Middle)
    (flat : Outside32 bound → Middle) (client : OracleComp (splitSpec bound) Result)
    (result : (Result × QueryLog (splitSpec bound)) × Cache (Outside32 bound) Middle)
    (returned : result = (simulateQ (DeferredPrivateTables.answer alpha beta flat) client.withQueryLog).run
      (empty (Outside32 bound) Middle)) (good : result.2.failed = false)
    (targets : Fin 9 → Outside32 bound) (gate : Fin 9) (value : Middle)
    (before after : QueryLog (splitSpec bound))
    (split : result.1.2 = before ++ ⟨Sum.inl (targets gate), value⟩ :: after)
    (free : FirstCanonicalBlock.Free targets before) :
    let run := ofSplit alpha beta flat client result returned good targets gate value before after split free
    run.boundary = PrefixCache.replay (empty (Outside32 bound) Middle) before ∧
      NoOwners targets run.boundary ∧ NoReads targets run.left := by
  refine ⟨PrefixCache.boundary_replay _ _ _ (ofSplit _ _ _ _ _ _ _ _ _ _ _ _ _ _).head, ?_, ?_⟩
  · exact (evidence alpha beta flat client result returned targets gate value before after split free).owners
  · exact (evidence alpha beta flat client result returned targets gate value before after split free).reads

/-- Presence of any actual canonical coordinate supplies the complete
earliest cut and a selector run whose before field is the canonical cut
function of the original full raw log. -/
theorem of_present (alpha : Outside32 bound → Middle) (beta : Middle → Middle)
    (flat : Outside32 bound → Middle) (client : OracleComp (splitSpec bound) Result)
    (result : (Result × QueryLog (splitSpec bound)) × Cache (Outside32 bound) Middle)
    (returned : result = (simulateQ (DeferredPrivateTables.answer alpha beta flat) client.withQueryLog).run
      (empty (Outside32 bound) Middle)) (good : result.2.failed = false)
    (targets : Fin 9 → Outside32 bound)
    (present : ∃ gate value, (⟨Sum.inl (targets gate), value⟩ : Sigma (splitSpec bound)) ∈ result.1.2) :
    ∃ run : AllModeSelector.Run bound Result,
      run.alpha = alpha ∧ run.beta = beta ∧ run.flat = flat ∧ run.client = client ∧ run.result = result ∧
      run.before = CanonicalBoundary.cut targets result.1.2 ∧ FirstCanonicalBlock.Free targets run.before := by
  obtain ⟨gate, value, before, after, split, free⟩ := FirstCanonicalBlock.first_nine targets result.1.2 present
  refine ⟨ofSplit alpha beta flat client result returned good targets gate value before after split free,
    rfl, rfl, rfl, rfl, rfl, ?_, free⟩
  exact (CanonicalBoundary.cut_eq targets result.1.2 gate value before after split free).symm

end PQSBImprove.Security.SelectorRun
