/- Actual successful nonce search produces an accepted raw spending
transaction. The same selected input, returned nonce fields and found coin
determine both signing and parsing contexts. No candidate checks, frames,
tag plan, parser success or verifier acceptance are supplied by the caller.
Finite ordinary signing success remains explicit. This is reference local
spend acceptance, not termination, foreign execution or ledger validity. -/
import PQSBImprove.Transaction.HonestSpend
import PQSBImprove.Generator.MutableSearchWitness

namespace PQSBImprove.Transaction.SearchSpend
open Selection Encoding Curve Segwit Generator KeyMaterial UniqueSigning

variable (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    (version : UInt32) (input : Sighash.Input) (output : Sighash.Output) (locktime : UInt32)
    (coins : UtxoSet) (coin : Coin)

local notation "pool" => referencePool Hash.scriptHash (ReferenceKeys.references cells offsets)
local notation "ctx" => HonestSerialization.context version input output locktime coin.output.value

/-- The returned assignment and actual builder output are retained with
both local reference verifier results. No independently chosen wire is used. -/
def Produced (first : Nat) (pub ordinary : Bytes) (oldLeft : Option Nat)
    (candidates : List Candidate) : Prop :=
  ∃ (assignment : Fin 8 → Candidate) (frames : Fin 8 → Frame) (wire : List Bytes),
    candidates = List.ofFn assignment ∧
    (WitnessAssembly.build (ReferenceKeys.references cells offsets) (fun index => (assignment index).2)
      frames ordinary (fullBytes pool first pub) oldLeft).data = some wire ∧
    verifyConcrete pool first pub (HonestSerialization.transaction version input output locktime wire).bytes 0 coins = true ∧
    verifyGenerated pool first pub (HonestSerialization.transaction version input output locktime wire).bytes 0 coins = true

attribute [local irreducible] Produced SourceIntegerSign.bytes

theorem checked {first : Nat} (supported : first ∈ [55, 56, 57, 58])
    (candidates : List Candidate) (oldLeft : Option Nat)
    {fuel secret : Nat} {ordinary pub : Bytes}
    (range : 0 < secret ∧ secret < scalarOrder)
    (signed : SourceIntegerSign.bytes fuel secret
      (unsigned (Sighash.digestBytes Hash.hash256 ctx (Sighash.actualGateContext pool first pub 8) 1)) 1 =
      some (ordinary, pub))
    (returned : NonceSearch.checkedAttempt cells offsets (gateLimit first)
      (SearchWitness.block Hash.hash256 ctx pool first pub) = some candidates)
    (outputBound : output.script.length ≤ 42) (found : lookup input.previous coins = some coin)
    (locking : coin.output.script = p2wsh Hash.sha256 (fullBytes pool first pub)) :
    Produced cells offsets version input output locktime coins first pub ordinary oldLeft candidates := by
  obtain ⟨assignment, layout, passed, present, plan, planned, capped⟩ :=
    SearchWitness.checked cells offsets (gateLimit first) (gateLimit_le supported) _ candidates returned
  obtain ⟨frames, frameCalls⟩ := SearchWitness.frames_present cells offsets _ assignment present
  obtain ⟨wire, built⟩ := SearchWitness.build_present (ReferenceKeys.references cells offsets)
    assignment frames ordinary (fullBytes pool first pub) oldLeft plan planned capped
  have verified := HonestSpend.built cells offsets version input output locktime coins coin supported
    assignment frames oldLeft range signed passed frameCalls built outputBound found locking
  unfold Produced
  exact ⟨assignment, frames, wire, layout, built, verified⟩

theorem prefiltered {first : Nat} (supported : first ∈ [55, 56, 57, 58])
    (strict : Fin 8) (candidates : List Candidate) (oldLeft : Option Nat)
    {fuel secret : Nat} {ordinary pub : Bytes}
    (range : 0 < secret ∧ secret < scalarOrder)
    (signed : SourceIntegerSign.bytes fuel secret
      (unsigned (Sighash.digestBytes Hash.hash256 ctx (Sighash.actualGateContext pool first pub 8) 1)) 1 =
      some (ordinary, pub))
    (returned : NonceSearch.preFilteredAttempt cells offsets (gateLimit first) strict
      (SearchWitness.block Hash.hash256 ctx pool first pub) = some candidates)
    (outputBound : output.script.length ≤ 42) (found : lookup input.previous coins = some coin)
    (locking : coin.output.script = p2wsh Hash.sha256 (fullBytes pool first pub)) :
    Produced cells offsets version input output locktime coins first pub ordinary oldLeft candidates := by
  apply checked cells offsets version input output locktime coins coin supported candidates oldLeft
    range signed _ outputBound found locking
  rw [NonceSearch.preFilteredAttempt_eq cells offsets (gateLimit first) strict (gateLimit_le supported strict)] at returned
  exact returned

/-- Updating the actual single selected input gives exactly the context
that the serializer and UTXO resolver will reconstruct. -/
theorem nonce_context (amount : UInt64) (attempt : Sighash.NonceSchedule.Attempt) :
    Sighash.NonceSchedule.context (HonestSerialization.context version input output locktime amount) attempt =
      HonestSerialization.context version {input with sequence := Sighash.NonceSchedule.sequence attempt}
        output (Sighash.NonceSchedule.locktime attempt) amount := rfl

/-- The full mutable search success, including the consumed prefix, now
determines raw bytes accepted against the actual found P2WSH coin. -/
theorem mutable {first : Nat} (supported : first ∈ [55, 56, 57, 58])
    (pub : Bytes) (strict : Fin 8) (limit : Option Nat) (candidates : List Candidate)
    (number : Nat) (consumed : List Sighash.NonceSchedule.Attempt) (oldLeft : Option Nat)
    (searched : (MutableSearchWitness.search cells offsets Hash.hash256 ctx first pub strict limit).1 =
      .success candidates number consumed)
    {fuel secret : Nat} {ordinary : Bytes} (range : 0 < secret ∧ secret < scalarOrder)
    (signed : SourceIntegerSign.bytes fuel secret
      (unsigned (Sighash.digestBytes Hash.hash256
        (MutableSearchWitness.finalContext cells offsets Hash.hash256 ctx first pub strict limit)
        (Sighash.actualGateContext pool first pub 8) 1)) 1 = some (ordinary, pub))
    (outputBound : output.script.length ≤ 42) (found : lookup input.previous coins = some coin)
    (locking : coin.output.script = p2wsh Hash.sha256 (fullBytes pool first pub)) :
    ∃ attempt ∈ consumed,
      MutableSearchWitness.finalContext cells offsets Hash.hash256 ctx first pub strict limit =
        HonestSerialization.context version {input with sequence := Sighash.NonceSchedule.sequence attempt}
          output (Sighash.NonceSchedule.locktime attempt) coin.output.value ∧
      Produced cells offsets version {input with sequence := Sighash.NonceSchedule.sequence attempt}
        output (Sighash.NonceSchedule.locktime attempt) coins first pub ordinary oldLeft candidates := by
  obtain ⟨attempt, member, contextEq, selected⟩ := MutableSearchWitness.selected cells offsets Hash.hash256
    ctx first pub strict limit candidates number consumed searched
  rw [nonce_context version input output locktime coin.output.value attempt] at contextEq
  rw [contextEq] at signed selected
  refine ⟨attempt, member, contextEq, ?_⟩
  exact prefiltered cells offsets version {input with sequence := Sighash.NonceSchedule.sequence attempt}
    output (Sighash.NonceSchedule.locktime attempt) coins coin supported strict candidates oldLeft
    range signed selected outputBound found locking

end PQSBImprove.Transaction.SearchSpend
