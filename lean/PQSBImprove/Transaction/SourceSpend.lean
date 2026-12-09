/- Accepted spending bytes from the literal source object's serializer.
The successful source attempt builds its own witness and attaches it to
the same input. Signed version/output packing and unsigned input/locktime
domains are retained; no serialization, parsing or verification success
is assumed. Foreign struct/hex/runtime and authentic ledger integration
remain outside this mathematical source refinement. -/
import PQSBImprove.Transaction.SourceHonestSerialization
import PQSBImprove.Transaction.Generated
import PQSBImprove.Generator.SearchWitness

namespace PQSBImprove.Transaction.SourceSpend
open Selection Encoding Curve Segwit Generator KeyMaterial UniqueSigning

/-- Actual builder success fixes the45-element wire; actual native
checks supply every item bound, including the final script. -/
theorem wire_bounds (references : Fin 113 → ReferenceOpening) (openings : Fin 8 → Fin 113)
    (frames : Fin 8 → Frame) (ordinary script : Bytes) (oldLeft : Option Nat)
    (wire : List Bytes) (crypto : Segwit.Crypto)
    (built : (WitnessAssembly.build references openings frames ordinary script oldLeft).data = some wire)
    (accepted : verifyNative Hash.sha256 crypto [] (p2wsh Hash.sha256 script) wire = true) :
    wire ≠ [] ∧ wire.length ≤ 45 ∧ ∀ item ∈ wire, item.length ≤ 10000 := by
  obtain ⟨plan, _, _, _, _, _, same⟩ := WitnessAssembly.build_success
    references openings frames ordinary script oldLeft wire built
  have count : wire.length = 45 := by rw [same, WitnessAssembly.wire_length]
  obtain ⟨actual, stack, wireEq, checked, _⟩ := (verifyNative_iff _ _ _ _ _).mp accepted
  have nonempty : wire ≠ [] := by
    intro empty
    rw [empty] at count
    cases count
  refine ⟨nonempty, count.le, ?_⟩
  intro item member
  rw [wireEq] at member
  rcases List.mem_append.mp member with stackItem | finalItem
  · have bounded := checked.2.2.2 item (List.mem_reverse.mp stackItem)
    omega
  · have same := List.mem_singleton.mp finalItem
    subst item
    exact checked.2.2.1

variable (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    (version : Int) (input : SourceSerialization.Input) (output : SourceSerialization.Output) (locktime : Int)
    (coins : UtxoSet) (coin : Coin)

local notation "pool" => referencePool Hash.scriptHash (ReferenceKeys.references cells offsets)
local notation "ctx" => HonestSerialization.context (SourceSerialization.word32 version)
  input.toRaw.toSighash output.toRaw (SourceSerialization.word32 locktime) coin.output.value

/-- The exact successful builder wire is attached to the original source
input. The result retains the actual serialized bytes and both raw checks. -/
def Produced (first : Nat) (pub ordinary : Bytes) (oldLeft : Option Nat)
    (candidates : List Candidate) : Prop :=
  ∃ (assignment : Fin 8 → Candidate) (frames : Fin 8 → Frame) (wire : List Bytes) (raw : Bytes),
    candidates = List.ofFn assignment ∧
    (WitnessAssembly.build (ReferenceKeys.references cells offsets) (fun index => (assignment index).2)
      frames ordinary (fullBytes pool first pub) oldLeft).data = some wire ∧
    SourceSerialization.serialize true
      (SourceHonestSerialization.single version {input with witness := wire} output locktime) = some raw ∧
    verifyConcrete pool first pub raw 0 coins = true ∧ verifyGenerated pool first pub raw 0 coins = true

attribute [local irreducible] Produced SearchWitness.Produced SourceIntegerSign.bytes

/-- Composition from already established source search/witness evidence;
the public checked theorem below derives this evidence from the actual call. -/
theorem from_witness {first : Nat} (supported : first ∈ [55, 56, 57, 58])
    (pub ordinary : Bytes) (oldLeft : Option Nat) (candidates : List Candidate)
    (produced : SearchWitness.Produced cells offsets Hash.hash256 ctx first pub ordinary oldLeft candidates)
    (versionFits : SourceSerialization.Signed 4 version) (locktimeFits : SourceSerialization.Unsigned 4 locktime)
    (inputFits : input.Fits) (outputFits : output.Fits) (emptySig : input.scriptSig = [])
    (outputBound : output.script.length ≤ 42) (found : lookup input.toRaw.previous coins = some coin)
    (locking : coin.output.script = p2wsh Hash.sha256 (fullBytes pool first pub)) :
    Produced cells offsets version input output locktime coins first pub ordinary oldLeft candidates := by
  unfold SearchWitness.Produced at produced
  obtain ⟨assignment, frames, wire, layout, _, built, pubLength, native⟩ := produced
  obtain ⟨nonempty, count, items⟩ := wire_bounds (ReferenceKeys.references cells offsets)
    (fun index => (assignment index).2) frames ordinary (fullBytes pool first pub) oldLeft wire _ built native
  have serialized := SourceHonestSerialization.serialize_eq version {input with witness := wire} output locktime
    versionFits locktimeFits inputFits outputFits (SourceHonestSerialization.witness_fits wire count items)
    emptySig nonempty
  let raw := (HonestSerialization.transaction (SourceSerialization.word32 version) input.toRaw.toSighash
    output.toRaw (SourceSerialization.word32 locktime) wire).bytes
  have equality := SourceHonestSerialization.verify_eq Hash.sha256 Hash.scriptHash Hash.hash256
    pool first pub version {input with witness := wire} output locktime versionFits locktimeFits
    inputFits outputFits emptySig nonempty count items outputBound coins coin found locking serialized
  have concrete : verifyConcrete pool first pub raw 0 coins = true := equality.trans native
  have generated : verifyGenerated pool first pub raw 0 coins = true := by
    rw [verifyGenerated_eq_concrete pool supported pub (by omega)]
    exact concrete
  unfold Produced
  exact ⟨assignment, frames, wire, raw, layout, built, serialized, concrete, generated⟩

/-- A successful actual attempt and finite ordinary integer signing call
produce source-serialized bytes accepted against the same found UTXO. -/
theorem checked {first : Nat} (supported : first ∈ [55, 56, 57, 58])
    (candidates : List Candidate) (oldLeft : Option Nat)
    {fuel secret : Nat} {ordinary pub : Bytes} (range : 0 < secret ∧ secret < scalarOrder)
    (signed : SourceIntegerSign.bytes fuel secret
      (unsigned (Sighash.digestBytes Hash.hash256 ctx (Sighash.actualGateContext pool first pub 8) 1)) 1 =
      some (ordinary, pub))
    (returned : NonceSearch.checkedAttempt cells offsets (gateLimit first)
      (SearchWitness.block Hash.hash256 ctx pool first pub) = some candidates)
    (versionFits : SourceSerialization.Signed 4 version) (locktimeFits : SourceSerialization.Unsigned 4 locktime)
    (inputFits : input.Fits) (outputFits : output.Fits) (emptySig : input.scriptSig = [])
    (outputBound : output.script.length ≤ 42) (found : lookup input.toRaw.previous coins = some coin)
    (locking : coin.output.script = p2wsh Hash.sha256 (fullBytes pool first pub)) :
    Produced cells offsets version input output locktime coins first pub ordinary oldLeft candidates := by
  exact from_witness cells offsets version input output locktime coins coin supported pub ordinary oldLeft candidates
    (SearchWitness.complete cells offsets Hash.hash256 ctx supported candidates oldLeft range signed returned)
    versionFits locktimeFits inputFits outputFits emptySig outputBound found locking

end PQSBImprove.Transaction.SourceSpend
