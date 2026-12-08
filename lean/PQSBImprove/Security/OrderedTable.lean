/- Deterministic scans of distinct actual query cells in a finite uniform
response table. The table and input embedding are fixed before sampling;
initial caches, adaptive families and shared component hashing are separate
obligations. Full first-success observations, not only success, are retained. -/
import PQSBImprove.Security.FirstSuccess
import PQSBImprove.Security.TransactionBlocks

namespace PQSBImprove.Security.OrderedTable
open OracleComp OracleSpec VCVio.Algorithms.FirstSuccess
open scoped ENNReal

/-- Different executable enumerators of one finite type induce the same
uniform law. This avoids identifying their implementations by reduction. -/
theorem sampler_law {Value : Type} (left right : SampleableType Value) (event : Value → Prop) :
    Pr{let value ← @uniformSample Value left}[event value] =
      Pr{let value ← @uniformSample Value right}[event value] := by
  let : MeasurableSpace Value := ⊤
  apply (EvalDistEq.of_evalDist_eq ?_).prEvent_eq event
  rw [@SampleableType.evalDist_uniformSample Value left,
    @SampleableType.evalDist_uniformSample Value right]

abbrev Outside {Index Domain : Type} (embed : Index → Domain) :=
  { input : Domain // input ∉ Set.range embed }

noncomputable def labels {Index Domain : Type} (embed : Index → Domain)
    (injective : Function.Injective embed) : Index ⊕ Outside embed ≃ Domain := by
  classical
  exact ((Equiv.ofInjective embed injective).sumCongr (Equiv.refl (Outside embed))).trans
    (Equiv.Set.sumCompl (Set.range embed))

noncomputable def splitTable {Index Domain Value : Type} (embed : Index → Domain)
    (injective : Function.Injective embed) :
    (Domain → Value) ≃ (Index → Value) × (Outside embed → Value) :=
  (Equiv.arrowCongr (labels embed injective).symm (Equiv.refl Value)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

@[simp] theorem splitTable_inside {Index Domain Value : Type} (embed : Index → Domain)
    (injective : Function.Injective embed) (table : Domain → Value) (index : Index) :
    (splitTable embed injective table).1 index = table (embed index) := rfl

/-- Restricting a uniform table to any fixed injective input map gives a
uniform table on those original labels. Outside answers are marginalized,
not fixed by an unproved independence premise. -/
theorem restriction_law {Index Domain Value : Type} [Fintype Index] [Fintype Domain]
    [SampleableType Value] (embed : Index → Domain) (injective : Function.Injective embed)
    (event : (Index → Value) → Prop) :
    Pr{let table ← $ᵗ (Domain → Value)}[event (fun index => table (embed index))] =
      Pr{let inside ← $ᵗ (Index → Value)}[event inside] := by
  classical
  have transport := SampleableType.prEvent_uniformSample_equiv
    (splitTable (Value := Value) embed injective) (fun pair => event pair.1)
  rw [SampleableType.prEvent_uniformSample_prod] at transport
  have discard : Pr{let inside ← $ᵗ (Index → Value); let _ ← $ᵗ (Outside embed → Value)}[event inside] =
      Pr{let inside ← $ᵗ (Index → Value)}[event inside] := by
    simp only [map_eq_bind_pure_comp, Function.comp_def]
    apply OracleComp.prEvent_bind_congr_of_support
    intro inside _
    simpa only [map_eq_bind_pure_comp, Function.comp_def] using
      (OracleComp.prEvent_bind_const ($ᵗ (Outside embed → Value)) (pure (event inside)))
  exact transport.trans discard

/-- A deterministic fixed-order scan of distinct cells has the complete
independent indexed-search law: returned payload, attempt and consumed draws. -/
theorem scan_law {Domain Draw Result : Type} [Fintype Domain] [SampleableType Draw]
    {count : Nat} (embed : Fin count → Domain) (injective : Function.Injective embed)
    (accept : Draw → Option Result)
    (event : VCVio.Algorithms.FirstSuccess.Result Draw Result → Prop) :
    Pr{let table ← $ᵗ (Domain → Draw)}[event (indexed (m := Id) accept count (fun index => table (embed index)))] =
      Pr{let result ← indexed accept count (fun _ => $ᵗ Draw)}[event result] :=
  (restriction_law (Value := Draw) embed injective (fun draws => event (indexed (m := Id) accept count draws))).trans
    ((sampler_law (Value := Fin count → Draw) instSampleableTypePiFintype instSampleableTypeFinFunc
      (fun draws : Fin count → Draw => event (indexed (m := Id) accept count draws))).trans
        (FirstSuccess.uniform_table_indexed accept count event))

/-- Grouping independent byte-response cells into blocks preserves the
actual coordinate map. The embedding is on block/coordinate pairs. -/
theorem block_restriction_law {Domain Value : Type} [Fintype Domain] [SampleableType Value]
    {count width : Nat} (embed : Fin count × Fin width → Domain)
    (injective : Function.Injective embed) (event : (Fin count → Fin width → Value) → Prop) :
    Pr{let table ← $ᵗ (Domain → Value)}[event (fun index coordinate => table (embed (index, coordinate)))] =
      Pr{let blocks ← $ᵗ (Fin count → Fin width → Value)}[event blocks] := by
  rw [restriction_law embed injective (fun values => event (fun index coordinate => values (index, coordinate)))]
  exact @SampleableType.prEvent_uniformSample_comp_of_bijective
    (Fin count × Fin width → Value) (Fin count → Fin width → Value)
    instSampleableTypePiFintype _ _
    (Equiv.curry (Fin count) (Fin width) Value).bijective event

open Selection Sighash TransactionBlocks Curve.DigestSampling

/-- The actual ALL query for a bounded prefix of the production nonce order. -/
def nonceInput (hash : Hash256) (base : Context) (pool : Bytecode.CommitmentPool)
    (first : Nat) (pub : Bytes) {count : Nat} (bounded : count ≤ NonceSchedule.count)
    (coordinate : Fin count × Fin 9) : FullInput (nonceFamily hash base pool first pub) :=
  fullInput (nonceFamily hash base pool first pub) (Fin.castLE bounded coordinate.1) coordinate.2 1

theorem nonceInput_injective (hash : Hash256) (base : Context) (pool : Bytecode.CommitmentPool)
    (first : Nat) (pub : Bytes) {count : Nat} (bounded : count ≤ NonceSchedule.count) :
    Function.Injective (nonceInput hash base pool first pub bounded) := by
  intro left right same
  have bytes := congrArg Subtype.val same
  have separated := NonceSchedule.query_injective (fun _ => hash) base pool first pub
    (a₁ := (Fin.castLE bounded left.1, (left.2, (1 : UInt8))))
    (a₂ := (Fin.castLE bounded right.1, (right.2, (1 : UInt8)))) bytes
  apply Prod.ext
  · apply Fin.ext
    exact congrArg (fun value => value.1.val) separated
  · exact congrArg (fun value => value.2.1) separated

/-- Bounded production nonce enumeration yields independent nine-word rows
in the fresh top-level digest-table experiment. Hash/component dependence,
raw shared SHA access and prequeries are not discharged by this theorem. -/
theorem nonce_scan_law (hash : Hash256) (base : Context) (pool : Bytecode.CommitmentPool)
    (first : Nat) (pub : Bytes) {count : Nat} (bounded : count ≤ NonceSchedule.count)
    {Result : Type} (accept : (Fin 9 → Word) → Option Result)
    (event : VCVio.Algorithms.FirstSuccess.Result (Fin 9 → Word) Result → Prop) :
    Pr{let table ← $ᵗ (FullInput (nonceFamily hash base pool first pub) → Word)}[
      event (indexed (m := Id) accept count
        (fun index coordinate => table (nonceInput hash base pool first pub bounded (index, coordinate))))] =
      Pr{let result ← indexed accept count (fun _ => $ᵗ (Fin 9 → Word))}[event result] :=
  (block_restriction_law (nonceInput hash base pool first pub bounded)
    (nonceInput_injective hash base pool first pub bounded)
    (fun blocks => event (indexed (m := Id) accept count blocks))).trans
      (FirstSuccess.uniform_table_indexed accept count event)

end PQSBImprove.Security.OrderedTable
