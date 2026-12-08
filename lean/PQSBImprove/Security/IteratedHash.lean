/- Fixed-family SHA256d-shaped ideal-oracle composition.
The first layer consumes actual distinct BIP143 byte inputs; the second
consumes their 32-byte intermediate digests. These input domains are disjoint,
so restricting one uniform byte oracle gives independent layer tables.

For each fixed injective first layer, the composed output table is exactly
uniform. The first-layer collision event is retained with its birthday bound.
No conditioning on a probability-zero event is silently performed. This does
not close adaptive family selection, shared component-hash queries, arbitrary
raw SHA queries, concrete SHA256 security, or quantum-oracle composition. -/
import PQSBImprove.Security.TransactionBlocks
import PQSBImprove.Security.HeterogeneousBounds
import PQSBImprove.Generator.ReferenceKeys
import VCVio.EvalDist.Monad.UniformTable

namespace PQSBImprove.Security.IteratedHash
open Selection Sighash OracleComp OracleSpec TypedHashChain
open scoped ENNReal

def encode (value : Middle) : Bytes := List.ofFn value

@[simp] theorem encode_length (value : Middle) : (encode value).length = 32 := by simp [encode]

theorem encode_injective : Function.Injective encode := fun _ _ equal => List.ofFn_inj.mp equal

/-- This is the exact executable double-SHA definition, not a claim that the
concrete algorithm's output distribution is uniform. -/
theorem concrete_double (input : Bytes) :
    Hash.sha256 (encode (Hash.sha256 input)) = Hash.hash256 input := by
  rw [encode, Hash.sha256_bytes]
  rfl

theorem preimage_min_length (hash : Hash256) (context : Context) (script : Bytes) (hashType : UInt8) :
    157 ≤ (preimage hash context script hashType).length := by
  rw [preimage_length]
  have positive : 1 ≤ compactWidth script.length := by
    unfold compactWidth
    split <;> (try split) <;> (try split) <;> omega
  omega

theorem actual_preimage_ne_middle (hash : Hash256) (context : Context)
    (script : Bytes) (hashType : UInt8) (middle : Middle) :
    preimage hash context script hashType ≠ encode middle := by
  intro same
  have bound := preimage_min_length hash context script hashType
  rw [same, encode_length] at bound
  omega

/-- The source-generated 60-byte reference opening domain is separate from
both the BIP143 first layer and the 32-byte second layer. -/
theorem preimage_ne_reference (hash : Hash256) (context : Context) (script : Bytes) (hashType : UInt8)
    (cell : Generator.KeyMaterial.Cell) (offset : Generator.KeyMaterial.Offset) :
    preimage hash context script hashType ≠ (Generator.ReferenceKeys.opening cell offset).bytes := by
  intro same
  have bound := preimage_min_length hash context script hashType
  rw [same] at bound
  change 157 ≤ (Generator.ReferenceKeys.signature cell offset).bytes.length at bound
  rw [Generator.ReferenceKeys.signature_bytes_length] at bound
  omega

theorem middle_ne_reference (middle : Middle) (cell : Generator.KeyMaterial.Cell)
    (offset : Generator.KeyMaterial.Offset) :
    encode middle ≠ (Generator.ReferenceKeys.opening cell offset).bytes := by
  intro same
  have lengths := congrArg List.length same
  change (encode middle).length = (Generator.ReferenceKeys.signature cell offset).bytes.length at lengths
  rw [encode_length, Generator.ReferenceKeys.signature_bytes_length] at lengths
  omega

section UniformComposition
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C] [SampleableType C]
variable [SampleableType (A → C)] [SampleableType (B → C)]

/-- A fixed injective first table selects distinct cells of the second
uniform table, hence exactly a uniform output table on the first domain. -/
theorem uniform_composition (first : A → B) (injective : Function.Injective first) :
    (fun second : B → C => second ∘ first) <$> ($ᵗ (B → C)) =ᵈ ($ᵗ (A → C)) := by
  let : MeasurableSpace C := ⊤
  exact EvalDistEq.of_evalDist_eq
    (evalDist_map_table_comp_injective ($ᵗ (A → C)) ($ᵗ (B → C))
      SampleableType.evalDist_uniformSample SampleableType.evalDist_uniformSample injective)

theorem composition_event (first : A → B) (injective : Function.Injective first)
    (accepted : (A → C) → Prop) :
    Pr{let second ← $ᵗ (B → C)}[accepted (second ∘ first)] =
      Pr{let output ← $ᵗ (A → C)}[accepted output] := by
  simpa only [prEvent_map] using (uniform_composition first injective).prEvent_eq accepted

variable [SampleableType (A → B)]

theorem composition_bad_bound (accepted : (A → C) → Prop) :
    Pr{let first ← $ᵗ (A → B); let second ← $ᵗ (B → C)}[accepted (second ∘ first)] ≤
      Pr{let first ← $ᵗ (A → B)}[¬ Function.Injective first] +
        Pr{let output ← $ᵗ (A → C)}[accepted output] := by
  have bound := prEvent_bind_le_prEvent_add ($ᵗ (A → B))
    (fun first => (fun second : B → C => second ∘ first) <$> ($ᵗ (B → C)))
    (fun first => ¬ Function.Injective first) accepted
    (ε := Pr{let output ← $ᵗ (A → C)}[accepted output])
    (fun first good => by
      rw [prEvent_map]
      exact (composition_event first (not_not.mp good) accepted).le)
  simpa only [prEvent_norm] using bound

end UniformComposition

section TwoLayers
variable {A : Type} [Fintype A] [DecidableEq A]

omit [DecidableEq A] in
/-- Joint mass on the injective-first-layer event factors exactly. This
statement remains meaningful even if that event has probability zero. -/
theorem injective_joint_law (accepted : (A → Middle) → Prop) :
    Pr{let first ← $ᵗ (A → Middle); let second ← $ᵗ (Middle → Middle)}[
      Function.Injective first ∧ accepted (second ∘ first)] =
      Pr{let first ← $ᵗ (A → Middle)}[Function.Injective first] *
        Pr{let output ← $ᵗ (A → Middle)}[accepted output] := by
  have transport := prEvent_bind_congr_of_forall ($ᵗ (A → Middle))
    (fun _ => ($ᵗ (Middle → Middle))) (fun _ => ($ᵗ (A → Middle)))
    (fun first second => Function.Injective first ∧ accepted (second ∘ first))
    (fun first output => Function.Injective first ∧ accepted output)
    (fun first => by
      by_cases injective : Function.Injective first
      · simp only [injective, true_and]
        exact composition_event (A := A) (B := Middle) (C := Middle) first injective accepted
      · simp only [injective, false_and, prEvent_false])
  rw [transport]
  simpa only [and_comm, mul_comm] using
    prEvent_bind_and_eq_mul ($ᵗ (A → Middle)) (fun _ => ($ᵗ (A → Middle)))
      accepted Function.Injective (fun _ => rfl)

/-- Birthday bound on distinct actual first-layer inputs. The domain type
is the byte image in the application, not a list with duplicated labels. -/
theorem first_layer_collision :
    Pr{let first ← $ᵗ (A → Middle)}[¬ Function.Injective first] ≤
      ((Fintype.card A).choose 2 : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  classical
  let enumeration := (Fintype.equivFin A).symm
  have same (first : A → Middle) :
      Function.Injective (fun index => first (enumeration index)) ↔ Function.Injective first := by
    constructor
    · intro injective left right equal
      apply (Fintype.equivFin A).injective
      apply injective
      simpa only [enumeration, Equiv.symm_apply_apply] using equal
    · intro injective
      exact injective.comp enumeration.injective
  have bound := HeterogeneousBounds.table_family_collision (B := Middle)
    enumeration enumeration.injective
  simpa only [same, middle_card, Nat.cast_pow, Nat.cast_ofNat] using bound

/-- Every event of the composed table transfers to the flat uniform table,
with the first-layer collision probability retained as an additive term. -/
theorem composition_bound (accepted : (A → Middle) → Prop) :
    Pr{let first ← $ᵗ (A → Middle); let second ← $ᵗ (Middle → Middle)}[
      accepted (second ∘ first)] ≤
      ((Fintype.card A).choose 2 : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ +
        Pr{let output ← $ᵗ (A → Middle)}[accepted output] := by
  exact (composition_bad_bound (A := A) (B := Middle) (C := Middle) accepted).trans
    (add_le_add (first_layer_collision (A := A)) le_rfl)

end TwoLayers

open TransactionBlocks in
theorem full_input_min_length {Index : Type} (family : Family Index) (input : FullInput family) :
    157 ≤ input.val.length := by
  obtain ⟨⟨index, gate, hashType⟩, same⟩ := input.property
  rw [← same]
  exact preimage_min_length family.hash (family.contexts index)
    (actualGateContext family.pool family.first family.pub gate) hashType

open TransactionBlocks in
abbrev LayerInput {Index : Type} (family : Family Index) := FullInput family ⊕ Middle

open TransactionBlocks in
def inputBytes {Index : Type} (family : Family Index) : LayerInput family → Bytes
  | .inl input => input.val
  | .inr middle => encode middle

open TransactionBlocks in
theorem inputBytes_injective {Index : Type} (family : Family Index) :
    Function.Injective (inputBytes family) := by
  intro left right same
  cases left with
  | inl input =>
    cases right with
    | inl other => exact congrArg Sum.inl (Subtype.ext same)
    | inr middle =>
      have bound := full_input_min_length family input
      change input.val = encode middle at same
      rw [same, encode_length] at bound
      omega
  | inr middle =>
    cases right with
    | inl input =>
      have bound := full_input_min_length family input
      change encode middle = input.val at same
      rw [← same, encode_length] at bound
      omega
    | inr other => exact congrArg Sum.inr (encode_injective same)

open TransactionBlocks in
abbrev ByteInput {Index : Type} (family : Family Index) := Set.range (inputBytes family)

open TransactionBlocks in
noncomputable def inputEquiv {Index : Type} (family : Family Index) : LayerInput family ≃ ByteInput family :=
  Equiv.ofInjective (inputBytes family) (inputBytes_injective family)

open TransactionBlocks in
noncomputable instance byteInputFintype {Index : Type} [Fintype Index] (family : Family Index) :
    Fintype (ByteInput family) := Fintype.ofEquiv _ (inputEquiv family)

open TransactionBlocks in
noncomputable def layersEquiv {Index : Type} (family : Family Index) :
    (ByteInput family → Middle) ≃ ((FullInput family → Middle) × (Middle → Middle)) :=
  (Equiv.arrowCongr (inputEquiv family).symm (Equiv.refl Middle)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

open TransactionBlocks in
def concreteOracle {Index : Type} (family : Family Index) (input : ByteInput family) : Middle :=
  Hash.sha256 input.val

open TransactionBlocks in
theorem concrete_layers {Index : Type} (family : Family Index) (input : FullInput family) :
    (layersEquiv family (concreteOracle family)).2
      ((layersEquiv family (concreteOracle family)).1 input) = Hash.hash256 input.val :=
  concrete_double input.val

section ActualDomains
open TransactionBlocks
variable {Index : Type} [Fintype Index] (family : Family Index)

/-- Independence is derived by a bijection of disjoint actual byte domains
inside a single finite uniform SHA-shaped table. It is not a new oracle
independence axiom or a property of concrete SHA256. -/
theorem layers_law (accepted : (FullInput family → Middle) × (Middle → Middle) → Prop) :
    Pr{let oracle ← $ᵗ (ByteInput family → Middle)}[accepted (layersEquiv family oracle)] =
      Pr{let first ← $ᵗ (FullInput family → Middle);
         let second ← $ᵗ (Middle → Middle)}[accepted (first, second)] := by
  rw [SampleableType.prEvent_uniformSample_equiv (layersEquiv family) accepted]
  exact (SampleableType.prEvent_uniformSample_pair_of_bijective
    (g := fun first second => (first, second))
    (show Function.Bijective (fun pair : (FullInput family → Middle) × (Middle → Middle) => pair)
      from Function.bijective_id) accepted).symm

/-- Exact composed-output law on the no-first-layer-collision event for the
actual fixed byte family. Repeated BIP143 labels remain the same table cell. -/
theorem actual_injective_joint_law (accepted : (FullInput family → Middle) → Prop) :
    Pr{let oracle ← $ᵗ (ByteInput family → Middle)}[
      Function.Injective (layersEquiv family oracle).1 ∧
        accepted ((layersEquiv family oracle).2 ∘ (layersEquiv family oracle).1)] =
      Pr{let first ← $ᵗ (FullInput family → Middle)}[Function.Injective first] *
        Pr{let output ← $ᵗ (FullInput family → Middle)}[accepted output] := by
  rw [layers_law family (fun pair => Function.Injective pair.1 ∧ accepted (pair.2 ∘ pair.1))]
  exact injective_joint_law accepted

theorem actual_first_layer_collision :
    Pr{let oracle ← $ᵗ (ByteInput family → Middle)}[
      ¬ Function.Injective (layersEquiv family oracle).1] ≤
      ((Fintype.card (FullInput family)).choose 2 : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  rw [SampleableType.prEvent_uniformSample_equiv (layersEquiv family)
    (fun pair => ¬ Function.Injective pair.1)]
  rw [SampleableType.prEvent_uniformSample_fst (β := Middle → Middle)
    (fun first : FullInput family → Middle => ¬ Function.Injective first)]
  exact first_layer_collision

theorem actual_composition_bound (accepted : (FullInput family → Middle) → Prop) :
    Pr{let oracle ← $ᵗ (ByteInput family → Middle)}[
      accepted ((layersEquiv family oracle).2 ∘ (layersEquiv family oracle).1)] ≤
      ((Fintype.card (FullInput family)).choose 2 : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ +
        Pr{let output ← $ᵗ (FullInput family → Middle)}[accepted output] := by
  rw [layers_law family (fun pair => accepted (pair.2 ∘ pair.1))]
  exact composition_bound accepted

end ActualDomains
end PQSBImprove.Security.IteratedHash
