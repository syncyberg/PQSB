/- Bind every complete-script gate to the same selected pool commitment. -/
module
public import PQSBImprove.Segwit.Soundness
public import PQSBImprove.Selection.OpeningBinding

@[expose] public section
namespace PQSBImprove.Segwit
open Selection

theorem frame_opening_at {frames : List Frame} {index : Nat} {frame : Frame}
    (present : frames[index]? = some frame) (tail : Stack) :
    (frames.flatMap Frame.stack ++ tail)[4 * index + 1]? = some frame.opening := by
  induction frames generalizing index with
  | nil => simp at present
  | cons head frames ih =>
    cases index with
    | zero =>
      have eq : head = frame := by simpa using present
      subst head
      rfl
    | succ index =>
      have pos : 4 * (index + 1) + 1 = (4 * index + 1) + 4 := by omega
      rw [pos]
      exact ih (by simpa using present)

theorem frame_stack_length (frames : List Frame) :
    (frames.flatMap Frame.stack).length = 4 * frames.length := by
  induction frames with
  | nil => rfl
  | cons frame frames ih => simp [Frame.stack, ih, Nat.mul_add]

/-- The same opening occurs in the original witness, the later gate, and the
selected commitment's hash equation. No collision assumption is needed. -/
def OpeningsBound (hash : Bool → Bytes → Bytes) (witness : Stack)
    (frames : List Frame) (es : Fin 8 → Bytes) : Prop :=
  ∀ i : Fin 8, ∃ frame, frames[i.val]? = some frame ∧
    witness[5 * i.val + 2]? = some frame.opening ∧ hash true frame.opening = es i

def TagsBound (hash : Bool → Bytes → Bytes) (witness : Stack) (ts : Fin 3 → Bytes) : Prop :=
  ∀ i : Fin 3, ∃ tag, witness[42 - i.val]? = some tag ∧ hash false tag = ts i

theorem bind_frames {hash : Bool → Bytes → Bytes} {witness : Stack} {frames : List Frame}
    {signature : Bytes} {es : Fin 8 → Bytes} {ts : Fin 3 → Bytes}
    (count : frames.length = 8)
    (trace : WitnessRun hash (selectionWitnessActions es ts) witness (frames.flatMap Frame.stack ++ [signature])) :
    OpeningsBound hash witness frames es ∧ TagsBound hash witness ts ∧ witness.length = 44 := by
  refine ⟨?_, trace.tag_binding, ?_⟩
  · intro i
    have bound : i.val < frames.length := by rw [count]; exact i.isLt
    let frame := frames[i.val]'bound
    have present : frames[i.val]? = some frame := List.getElem?_eq_getElem bound
    have finalRead := frame_opening_at present [signature]
    obtain ⟨opening, read, checked⟩ := trace.opening_binding i
    have openingEq : opening = frame.opening := Option.some.inj (read.symm.trans finalRead)
    have origin := trace.reindex (4 * i.val + 1)
    rw [opening_survives] at origin
    exact ⟨frame, present, origin.symm.trans finalRead, openingEq ▸ checked⟩
  · have length := trace.length
    have erased : ((selectionWitnessActions es ts).map WitnessAction.erased).sum = 11 := by
      simp [selectionWitnessActions, WitnessAction.erased]
    rw [erased, List.length_append, frame_stack_length, count] at length
    simpa using length.symm

/-- Full accepted-script execution now binds all eight gate openings and all
three tag inputs to the actual selected commitments. DER, BIP143, and ECV remain
separate cryptographic/transaction correspondence obligations. -/
theorem full_script_bound (crypto : Crypto)
    (hashSize : ∀ mode bytes, Digest (crypto.hash mode bytes))
    (keyLength : ∀ context signature pub, crypto.verify context signature pub = true → KeyLength pub)
    (pool : Bytecode.CommitmentPool) {first : Nat} (supported : first ∈ [55, 56, 57, 58])
    (pub : Bytes) (pubSize : pub.length ≤ 75) (witness : Stack)
    (accepted : accepts crypto (fullBytes pool first pub) witness = true) :
    ∃ beforeGates frames signature w es ts rest selectedStack raws,
      frames.length = 8 ∧ witness.length = 44 ∧
      beforeGates = frames.flatMap Frame.stack ++ [signature] ∧
      GatesChecks crypto (encode (finalCode pub)) (limits first) (fullBytes pool first pub) frames ∧
      crypto.verify (finalContext (limits first) (fullBytes pool first pub) (encode (finalCode pub)))
        signature pub = true ∧
      Eval ScriptNum.codec crypto.hash
        (Bytecode.signatureSemantics (crypto.atContext (fullBytes pool first pub)) (keyLength _))
        (programCode selectionProgram) (Bytecode.poolBytes pool ++ witness) selectedStack ∧
      Execution ScriptNum.decode crypto.hash selectionProgram (Bytecode.poolBytes pool ++ witness)
        selectedStack raws (selectedOrder es ts) ∧
      FirstGate (Bytecode.signatureSemantics (crypto.atContext (fullBytes pool first pub)) (keyLength _))
        first (selectedStack.drop 102) beforeGates ∧
      PQSB.tagPoolRunDepth (Bytecode.poolBytes pool) w = some (es, ts, rest) ∧
      WitnessRun crypto.hash (selectionWitnessActions es ts) witness beforeGates ∧
      OpeningsBound crypto.hash witness frames es ∧ TagsBound crypto.hash witness ts := by
  obtain ⟨beforeGates, frames, signature, w, es, ts, rest, selectedStack, raws,
    count, stackEq, checks, ordinary, selection, execution, gate, model⟩ :=
    full_script_sound crypto hashSize keyLength pool supported pub pubSize witness accepted
  have trace := accepted_witness_projection execution gate (Bytecode.poolBytes_length pool)
    (Bytecode.poolBytes_digest pool) hashSize
  obtain ⟨openings, tags, witnessLength⟩ := bind_frames count (stackEq ▸ trace)
  exact ⟨beforeGates, frames, signature, w, es, ts, rest, selectedStack, raws,
    count, witnessLength, stackEq, checks, ordinary, selection, execution, gate, model, trace, openings, tags⟩

end PQSBImprove.Segwit
